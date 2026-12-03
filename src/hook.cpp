#include <stdinclude.hpp>
#include <unordered_set>
#include <ranges>
#include <set>
#include <mutex>
#include <array>
#include <atomic>
#include <cctype>
#include <cmath>
#include <cstring>
#include <memory>
#include <random>
#include <tuple>
#include <sstream>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <Psapi.h>
#include <intsafe.h>
#include "scgui/scGUIData.hpp"
#include <scgui/scGUIMain.hpp>
#include <mhotkey.hpp>
#include <cpprest/http_client.h>
#include <cpprest/filestream.h>
#include <boost/beast/core/detail/base64.hpp>
#include <rapidjson/document.h>
#include <rapidjson/writer.h>
#include <rapidjson/filewritestream.h>

#include "tools/unsafe.hpp"

//using namespace std;

std::function<void()> g_on_hook_ready;
std::function<void()> g_on_close;
std::function<void()> on_hotKey_0;
bool needPrintStack = false;

extern bool DrawMvCameraFrame(int index, HWND window, const void* data, unsigned pitch,
	int width, int height, bool& displayed, std::string& error);
extern void ResetMvCameraWindow(int index);
extern void StopMvCameraWindows();

namespace {
	std::atomic_bool mvCenterCloseupsAnyCostume{false};
	std::atomic_bool mvKeepFocusFraming{false};
	std::atomic_bool mvKeepFixedFraming{false};
	std::atomic<unsigned> mvFocusResetRevision{0};
	struct FocusFramingState {
		float roll, horizontal, vertical;
	};
	FocusFramingState mvFocusFraming{};
	std::mutex mvFocusFramingMutex;
	struct FixedFraming {
		float yaw, pitch, roll, horizontal, vertical, zoom;
	};
	FixedFraming mvFixedFraming{};
	constexpr int mvSplitPanelCount = 5;
	enum MvSplitLayout { SplitAuto, SplitTwo, SplitThree, SplitFour, SplitFive,
		SplitRightStack, SplitBottomPair, SplitPictureInPicture, SplitFocusPortrait, SplitLayoutCount };
	struct SplitLayoutInfo {
		const char* name;
		int count;
		std::array<int, mvSplitPanelCount> actors;
		int selected;
	};
	// Equal layouts follow ILiveUnitExtensions.LeftToRight.
	constexpr SplitLayoutInfo splitLayouts[]{
		{"Match formation", 0, {}, 0},
		{"2 vertical panes", 2, {0, 1}, 0},
		{"3 vertical panes", 3, {2, 0, 1}, 1},
		{"4 vertical panes", 4, {2, 0, 1, 3}, 1},
		{"5 vertical panes", 5, {4, 2, 0, 1, 3}, 2},
		{"Large left + stacked right", 3, {}, 0},
		{"Large top + two below", 3, {}, 0},
		{"Main view + upper-left inset", 2, {}, 0},
		{"Normal camera + vertical focus window", 1, {0}, 0}
	};
	static_assert(std::size(splitLayouts) == SplitLayoutCount);
	struct SplitLayoutState {
		FixedFraming framing[mvSplitPanelCount]{};
		std::array<int, mvSplitPanelCount> actors{};
		int selected = 0;
	};
	auto mvSplitStates = [] {
		std::array<SplitLayoutState, SplitLayoutCount> states{};
		for (int i = 0; i < SplitLayoutCount; ++i) {
			states[i].actors = splitLayouts[i].actors;
			states[i].selected = splitLayouts[i].selected;
		}
		states[SplitPictureInPicture].framing[1].zoom = 1.0f;
		return states;
	}();
	std::mutex mvFixedFramingMutex;
	std::atomic_bool mvSplitEnabled{false};
	std::atomic_bool mvNormalFocusWindowEnabled{false};
	std::atomic<int> mvNormalFocusActor{0};
	std::atomic_bool mvNormalPreviewSnapshot{false};
	std::atomic<int> mvSavedPreviewA{-1}, mvSavedPreviewB{-1};
	std::atomic<int> mvSplitLayout{SplitAuto};
	std::atomic<int> mvSplitActorCount{0};
	std::atomic<int> mvPreviewPanes[2]{-1, -1};

	int ResolveSplitLayout() {
		const int layout = mvSplitLayout.load(std::memory_order_relaxed);
		const int actors = mvSplitActorCount.load(std::memory_order_relaxed);
		if (layout != SplitAuto) return layout;
		if (actors == 1) return SplitRightStack;
		return actors >= 2 && actors <= 4 ? SplitTwo + actors - 2 : SplitFive;
	}

	bool IsMvSplitPanel(int panel) { return panel >= 0 && panel < mvSplitPanelCount; }

	FixedFraming& FixedFramingForPanel(int panel, int layout) {
		return IsMvSplitPanel(panel) ? mvSplitStates[layout].framing[panel] : mvFixedFraming;
	}

	float BoundFraming(float value, float maximum) {
		return std::isfinite(value) ? std::clamp(value, -maximum, maximum) : 0.0f;
	}
}

void GetMvFocusFraming(float& roll, float& horizontal, float& vertical) {
	std::lock_guard lock(mvFocusFramingMutex);
	roll = mvFocusFraming.roll;
	horizontal = mvFocusFraming.horizontal;
	vertical = mvFocusFraming.vertical;
}

void SetMvFocusFraming(float roll, float horizontal, float vertical) {
	std::lock_guard lock(mvFocusFramingMutex);
	mvFocusFraming = {BoundFraming(roll, 180.0f), BoundFraming(horizontal, 3.0f), BoundFraming(vertical, 3.0f)};
}

void NudgeMvFocusFraming(float horizontal, float vertical) {
	std::lock_guard lock(mvFocusFramingMutex);
	mvFocusFraming.horizontal = BoundFraming(mvFocusFraming.horizontal + horizontal, 3.0f);
	mvFocusFraming.vertical = BoundFraming(mvFocusFraming.vertical + vertical, 3.0f);
}

bool GetMvKeepFraming(bool fixed) {
	return (fixed ? mvKeepFixedFraming : mvKeepFocusFraming).load(std::memory_order_relaxed);
}

void SetMvKeepFraming(bool fixed, bool keep) {
	(fixed ? mvKeepFixedFraming : mvKeepFocusFraming).store(keep, std::memory_order_relaxed);
}

bool GetMvSplitEnabled() { return mvSplitEnabled.load(std::memory_order_relaxed); }
void SetMvSplitEnabled(bool enabled) { mvSplitEnabled.store(enabled, std::memory_order_relaxed); }
int GetMvSplitLayout() { return mvSplitLayout.load(std::memory_order_relaxed); }
void SetMvSplitLayout(int layout) { mvSplitLayout.store(std::clamp(layout, 0, int(SplitFocusPortrait) - 1), std::memory_order_relaxed); }
int GetMvSplitLayoutChoiceCount() { return SplitFocusPortrait; }
const char* GetMvSplitLayoutName(int layout) { return splitLayouts[layout].name; }
int GetMvSplitVisibleCount() { return splitLayouts[ResolveSplitLayout()].count; }
bool IsMvSplitMixedLayout() { return ResolveSplitLayout() >= SplitRightStack && ResolveSplitLayout() < SplitFocusPortrait; }
int GetMvSplitPanelForLayout(int layout) {
	std::lock_guard lock(mvFixedFramingMutex);
	return mvSplitStates[layout].selected;
}
int GetMvSplitPanel() { return GetMvSplitPanelForLayout(ResolveSplitLayout()); }
void SetMvSplitPanel(int panel) {
	const int layout = ResolveSplitLayout();
	std::lock_guard lock(mvFixedFramingMutex);
	mvSplitStates[layout].selected = std::clamp(panel, 0, splitLayouts[layout].count - 1);
}
int GetMvSplitActorCount() { return mvSplitActorCount.load(std::memory_order_relaxed); }
int GetMvSplitPanelNumberForLayout(int panel, int layout) {
	return layout <= SplitFive ? splitLayouts[layout].actors[panel] + 1 : panel + 1;
}
int GetMvSplitPanelNumber(int panel) { return GetMvSplitPanelNumberForLayout(panel, ResolveSplitLayout()); }

int GetMvSplitActorForLayout(int panel, int layout) {
	if (!IsMvSplitPanel(panel)) return 0;
	std::lock_guard lock(mvFixedFramingMutex);
	return mvSplitStates[layout].actors[panel];
}
int GetMvSplitActor(int panel) { return GetMvSplitActorForLayout(panel, ResolveSplitLayout()); }

void SetMvSplitActorForLayout(int panel, int actor, int layout) {
	if (!IsMvSplitPanel(panel) || actor < 0 || actor >= GetMvSplitActorCount()) return;
	std::lock_guard lock(mvFixedFramingMutex);
	mvSplitStates[layout].actors[panel] = actor;
}
void SetMvSplitActor(int panel, int actor) { SetMvSplitActorForLayout(panel, actor, ResolveSplitLayout()); }

int GetMvSplitPreviewPane(int preview) { return mvPreviewPanes[preview].load(std::memory_order_relaxed); }
void SetMvSplitPreviewPane(int preview, int pane) { mvPreviewPanes[preview].store(pane, std::memory_order_relaxed); }
void GetMvNormalFocusFraming(float& yaw, float& pitch, float& roll, float& horizontal, float& vertical, float& zoom) {
	std::lock_guard lock(mvFixedFramingMutex);
	const auto& framing = mvSplitStates[SplitFocusPortrait].framing[0];
	yaw = framing.yaw; pitch = framing.pitch; roll = framing.roll;
	horizontal = framing.horizontal; vertical = framing.vertical; zoom = framing.zoom;
}
void SetMvNormalFocusFraming(float yaw, float pitch, float roll, float horizontal, float vertical, float zoom) {
	std::lock_guard lock(mvFixedFramingMutex);
	mvSplitStates[SplitFocusPortrait].framing[0] = {BoundFraming(yaw, 180.0f), BoundFraming(pitch, 180.0f),
		BoundFraming(roll, 180.0f), BoundFraming(horizontal, 3.0f), BoundFraming(vertical, 3.0f), BoundFraming(zoom, 3.0f)};
}
void NudgeMvNormalFocusFraming(float yaw, float pitch, float roll, float horizontal, float vertical, float zoom) {
	std::lock_guard lock(mvFixedFramingMutex);
	auto& framing = mvSplitStates[SplitFocusPortrait].framing[0];
	framing.yaw = BoundFraming(std::remainder(framing.yaw + yaw, 360.0f), 180.0f);
	framing.pitch = BoundFraming(std::remainder(framing.pitch + pitch, 360.0f), 180.0f);
	framing.roll = BoundFraming(std::remainder(framing.roll + roll, 360.0f), 180.0f);
	framing.horizontal = BoundFraming(framing.horizontal + horizontal, 3.0f);
	framing.vertical = BoundFraming(framing.vertical + vertical, 3.0f);
	framing.zoom = BoundFraming(framing.zoom + zoom, 3.0f);
}
void ResetMvNormalFocusFraming() { SetMvNormalFocusFraming(0, 0, 0, 0, 0, 0); }
bool GetMvNormalFocusWindow() { return mvNormalFocusWindowEnabled.load(std::memory_order_relaxed); }
void SetMvNormalFocusWindow(bool enabled) {
	const bool previous = mvNormalFocusWindowEnabled.exchange(enabled, std::memory_order_relaxed);
	if (enabled && !previous) {
		mvSavedPreviewA.store(GetMvSplitPreviewPane(0), std::memory_order_relaxed);
		mvSavedPreviewB.store(GetMvSplitPreviewPane(1), std::memory_order_relaxed);
		mvNormalPreviewSnapshot.store(true, std::memory_order_relaxed);
		SetMvSplitPreviewPane(0, 0);
		SetMvSplitPreviewPane(1, -1);
	} else if (!enabled && previous && mvNormalPreviewSnapshot.exchange(false, std::memory_order_relaxed)) {
		SetMvSplitPreviewPane(0, mvSavedPreviewA.load(std::memory_order_relaxed));
		SetMvSplitPreviewPane(1, mvSavedPreviewB.load(std::memory_order_relaxed));
	}
}
int GetMvNormalFocusActor() { return mvNormalFocusActor.load(std::memory_order_relaxed); }
void SetMvNormalFocusActor(int actor) { mvNormalFocusActor.store(std::clamp(actor, 0, 15), std::memory_order_relaxed); }

void GetMvFixedFramingForLayout(float& yaw, float& pitch, float& roll, float& horizontal, float& vertical, float& zoom, int panel, int layout) {
	std::lock_guard lock(mvFixedFramingMutex);
	const auto& framing = FixedFramingForPanel(panel, layout);
	yaw = framing.yaw;
	pitch = framing.pitch;
	roll = framing.roll;
	horizontal = framing.horizontal;
	vertical = framing.vertical;
	zoom = framing.zoom;
}
void GetMvFixedFraming(float& yaw, float& pitch, float& roll, float& horizontal, float& vertical, float& zoom, int panel = -1) {
	GetMvFixedFramingForLayout(yaw, pitch, roll, horizontal, vertical, zoom, panel, ResolveSplitLayout());
}

void SetMvFixedFraming(float yaw, float pitch, float roll, float horizontal, float vertical, float zoom, int panel = -1) {
	std::lock_guard lock(mvFixedFramingMutex);
	FixedFramingForPanel(panel, ResolveSplitLayout()) = {BoundFraming(yaw, 180.0f), BoundFraming(pitch, IsMvSplitPanel(panel) ? 180.0f : 90.0f),
		BoundFraming(roll, 180.0f),
		BoundFraming(horizontal, 3.0f), BoundFraming(vertical, 3.0f), BoundFraming(zoom, 3.0f)};
}

void NudgeMvFixedFraming(float yaw, float pitch, float roll, float horizontal, float vertical, float zoom, int panel = -1) {
	std::lock_guard lock(mvFixedFramingMutex);
	auto& framing = FixedFramingForPanel(panel, ResolveSplitLayout());
	framing.yaw = BoundFraming(std::remainder(framing.yaw + yaw, 360.0f), 180.0f);
	framing.pitch = IsMvSplitPanel(panel) ? BoundFraming(std::remainder(framing.pitch + pitch, 360.0f), 180.0f) :
		BoundFraming(framing.pitch + pitch, 90.0f);
	framing.roll = BoundFraming(std::remainder(framing.roll + roll, 360.0f), 180.0f);
	framing.horizontal = BoundFraming(framing.horizontal + horizontal, 3.0f);
	framing.vertical = BoundFraming(framing.vertical + vertical, 3.0f);
	framing.zoom = BoundFraming(framing.zoom + zoom, 3.0f);
}

void ResetMvSplitFraming() {
	std::lock_guard lock(mvFixedFramingMutex);
	for (int i = 0; i < SplitLayoutCount; ++i) {
		mvSplitStates[i] = {};
		mvSplitStates[i].actors = splitLayouts[i].actors;
		mvSplitStates[i].selected = splitLayouts[i].selected;
	}
	mvSplitStates[SplitPictureInPicture].framing[1].zoom = 1.0f;
}

void ResetMvFixedPanel(int panel) {
	SetMvFixedFraming(0, 0, 0, 0, 0, ResolveSplitLayout() == SplitPictureInPicture && panel == 1 ? 1.0f : 0.0f, panel);
}

void ResetMvFraming(bool fixed) {
	if (fixed) SetMvFixedFraming(0, 0, 0, 0, 0, 0);
	else {
		SetMvFocusFraming(0, 0, 0);
		mvFocusResetRevision.fetch_add(1, std::memory_order_relaxed);
	}
}

bool MvCenterCloseupsAnyCostume() {
	return mvCenterCloseupsAnyCostume.load(std::memory_order_relaxed);
}

void SetMvCenterCloseupsAnyCostume(bool enabled) {
	mvCenterCloseupsAnyCostume.store(enabled, std::memory_order_relaxed);
}
std::vector<std::pair<std::pair<int, int>, int>> replaceDressResIds{};
std::map<std::string, CharaParam_t> charaParam{};
CharaParam_t baseParam(0.0f, 0.0f, 0.0f, 0.0f, 0.0f);
std::vector<std::function<bool()>> mainThreadTasks{};  // 返回 true，执行后移除列表；返�?false，执行后不移�?

std::map<int, CharaSwayStringParam_t> charaSwayStringOffset{};
std::map<int, std::string> swayTypes{
	{0x0, "Test"},
	{0x1, "HairPointed"},
	{0x2, "HairSmooth"},
	{0x3, "HairBundle"},
	{0x4, "HairFront"},
	{0x5, "ClothPointed"},
	{0x6, "ClothSmooth"},
	{0x7, "BreastPointed"},
	{0x8, "BreastSmooth"},
	{0x9, "AccessoryBundle"},
	{0xa, "AccessoryPendulum"},
	{0xb, "ClothBundle"},
	{0xc, "HairLong"},
	{0xd, "Max"},
};

std::map<int, UnitIdol> savedCostumes{};
std::map<int, UnitIdol> autoAppliedCostumes{};
UnitIdol lastSavedCostume;
UnitIdol overridenMvUnitIdols[8];
std::map<std::string, std::string> replacementTexureNames{};
std::unordered_map<Il2CppObject*, std::unique_ptr<LocalTransform>> transformOverriding{};
std::vector<std::pair<std::string, std::string>> savedTransformOverridingJson{};

std::map<int, RunwayMotion> knownRunwayMotions{};
std::vector<OverrideRunwayMotionData> overrideRunwayMotionData(5);

/// @return if the given `transform` is matched (maybe not modified if it's unavailable)
bool OverrideTransform(Il2CppObject* transform) {
	auto startSize = transformOverriding.size();
	auto it = transformOverriding.find(transform);
	if (it != transformOverriding.end()) {
		auto& localTransform = it->second;
		if (!localTransform->transform || !reflection::UnityObject_op_Implicit(localTransform->transform)) {
			transformOverriding.erase(it->first);
			return true;
		}
		else {
			localTransform->WriteLocalPosition((Il2CppObject*)transform);
			localTransform->WriteLocalRotation((Il2CppObject*)transform);
			localTransform->WriteLocalScale((Il2CppObject*)transform);
			return true;
		}
	}
	auto endSize = transformOverriding.size();
	if (endSize != startSize) {
		std::cout << "[OverrideTransform] size changed: " << startSize << " -> " << endSize << std::endl;
	}
	return false;
}
void OverrideAllTransforms() {
	auto startSize = transformOverriding.size();
	for (auto& it : transformOverriding) {
		auto& localTransform = it.second;
		if (!localTransform->transform || !reflection::UnityObject_op_Implicit(localTransform->transform)) {
			transformOverriding.erase(it.first);
		}
		else {
			localTransform->WriteLocalPosition((Il2CppObject*)localTransform->transform);
			localTransform->WriteLocalRotation((Il2CppObject*)localTransform->transform);
			localTransform->WriteLocalScale((Il2CppObject*)localTransform->transform);
		}
	}
	auto endSize = transformOverriding.size();
	if (endSize != startSize) {
		std::cout << "[OverrideAllTransforms] size changed: " << startSize << " -> " << endSize << std::endl;
	}
}


void loadGUIDataCache() {
	try {
		if (!std::filesystem::exists("scsp-gui-save.json")) return;
		std::ifstream file("scsp-gui-save.json");
		if (!file.is_open()) return;
		std::string fileContent((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
		file.close();

		auto fileData = nlohmann::json::parse(fileContent);

		if (fileData.contains("charaSwayStringOffset")) {
			auto& swaySaveData = fileData["charaSwayStringOffset"];
			for (auto& sway : swaySaveData.items()) {
				const std::string keyStr = sway.key();
				const int key = atoi(keyStr.c_str());

				const auto& value = sway.value();
				const float rate = value["rate"];
				const float P_bendStrength = value["P_bendStrength"];
				const float P_baseGravity = value["P_baseGravity"];
				const float P_inertiaMoment = value["P_inertiaMoment"];
				const float P_airResistance = value["P_airResistance"];
				const float P_deformResistance = value["P_deformResistance"];

				if (auto it = charaSwayStringOffset.find(key); it != charaSwayStringOffset.end()) {
					it->second.rate = rate;
					it->second.P_bendStrength = P_bendStrength;
					it->second.P_baseGravity = P_baseGravity;
					it->second.P_inertiaMoment = P_inertiaMoment;
					it->second.P_airResistance = P_airResistance;
					it->second.P_deformResistance = P_deformResistance;
				}
				else {
					charaSwayStringOffset.emplace(key, CharaSwayStringParam_t(rate, P_bendStrength, P_baseGravity,
						P_inertiaMoment, P_airResistance, P_deformResistance));
				}
			}
		}
	}
	catch (std::exception& e) {
		printf("initcharaSwayStringOffset failed: %s\n\n", e.what());
	}
}

void initcharaSwayStringOffset() {
	for (auto& i : swayTypes) {
		charaSwayStringOffset.emplace(i.first, CharaSwayStringParam_t());
	}
	loadGUIDataCache();
}

void saveGUIDataCache() {
	try {
		auto saveData = nlohmann::json::object();
		saveData["charaSwayStringOffset"] = nlohmann::json::object();

		auto& swaySaveData = saveData["charaSwayStringOffset"];
		for (const auto& pair : charaSwayStringOffset) {
			const auto currKey = std::to_string(pair.first);
			swaySaveData[currKey] = nlohmann::json::object();
			swaySaveData[currKey]["rate"] = pair.second.rate;
			swaySaveData[currKey]["P_bendStrength"] = pair.second.P_bendStrength;
			swaySaveData[currKey]["P_baseGravity"] = pair.second.P_baseGravity;
			swaySaveData[currKey]["P_inertiaMoment"] = pair.second.P_inertiaMoment;
			swaySaveData[currKey]["P_airResistance"] = pair.second.P_airResistance;
			swaySaveData[currKey]["P_deformResistance"] = pair.second.P_deformResistance;
		}

		const auto saveStr = saveData.dump(4);
		std::ofstream out("scsp-gui-save.json");
		out << saveStr;
		out.close();
	}
	catch (std::exception& e) {
		printf("saveGUIDataCache error: %s\n", e.what());
	}
}

template<typename T, typename TF>
void convertPtrType(T* cvtTarget, TF func_ptr) {
	*cvtTarget = reinterpret_cast<T>(func_ptr);
}

#pragma region HOOK_MACRO
#ifdef __SAFETYHOOK
void AddSafetyHook(const char* orig_name, void* orig, void* hook, SafetyHookInline& result) {
	if (orig == nullptr) {
		std::cout << "[ERROR] Failed to create hook for \"" << orig_name << "\" (orig=0x" << orig << "): nullptr" << std::endl;
		return;
	}
	try {
		auto value = safetyhook::InlineHook::create(orig, hook);
		if (value) {
			result = std::move(value.value());
			std::cout << "Hook created for \"" << orig_name << "\" (orig=0x" << orig << ")" << std::endl;
		}
		else {
			auto err = value.error();
			std::cout << "[ERROR] Failed to create hook for \"" << orig_name << "\" (" << orig << "): ";
			if (err.type == safetyhook::InlineHook::Error::BAD_ALLOCATION) {
				std::cout << "BAD_ALLOCATION (" << (uint8_t)err.allocator_error << ")";
			}
			else {
				std::cout << std::to_string(err.type) << "(" << ((void*)err.ip) << ")";
			}
			std::cout << std::endl;
			return;
		}
	}
	catch (const std::exception& e) {
		std::cout << "[ERROR] Failed to create hook for \"" << orig_name << "\" (orig=0x" << orig << "): " << e.what() << std::endl;
	}
	catch (...) {
		std::cout << "[ERROR] Failed to create hook for \"" << orig_name << "\" (orig=0x" << orig << "): unknown exception" << std::endl;
	}
}
#define ADD_HOOK(_name_, _nothing_) AddSafetyHook(#_name_, (void*)_name_##_addr, (void*)_name_##_hook, _name_##_orig);
#else
#define ADD_HOOK(_name_, _fmt_) \
	auto _name_##_offset = reinterpret_cast<void*>(_name_##_addr); \
 	\
	const auto _name_##stat1 = MH_CreateHook(_name_##_offset, _name_##_hook, &_name_##_orig); \
	const auto _name_##stat2 = MH_EnableHook(_name_##_offset); \
	printf(_fmt_##" (%s, %s)\n", _name_##_offset, MH_StatusToString(_name_##stat1), MH_StatusToString(_name_##stat2))
#endif
#define ADD_HOOK_1(_name_) ADD_HOOK(_name_, #_name_##" at %p")
#define ADD_HOOK_ADDR(_raw_assembly_, _raw_namespace_, _raw_class_, _raw_method_, _val_param_count_) \
	auto _raw_class_##_##_raw_method_##_addr = il2cpp_symbols_logged::get_method_pointer(#_raw_assembly_, #_raw_namespace_, #_raw_class_, #_raw_method_, _val_param_count_); \
	ADD_HOOK_1(_raw_class_##_##_raw_method_);
#pragma endregion

bool exd = false;
HOOK_ORIG_TYPE SetResolution_orig;
HOOK_ORIG_TYPE AssembleCharacter_ApplyParam_orig;
Il2CppString* (*environment_get_stacktrace)();


void CharaParam_t::Apply() {
	const auto ApplyParamFunc = reinterpret_cast<void (*)(void*, float, float, float, float, float)>(
		HOOK_GET_ORIG(AssembleCharacter_ApplyParam)
		);
	auto currObjPtr = getObjPtr();
	if (currObjPtr) {
		ApplyParamFunc(currObjPtr, height + baseParam.height, bust + baseParam.bust,
			head + baseParam.head, arm + baseParam.arm, hand + baseParam.hand);
	}
}

void CharaParam_t::ApplyOnMainThread() {
	mainThreadTasks.push_back([this]() {
		this->Apply();
		if (!g_enable_chara_param_edit) return true;
		return !(this->gui_real_time_apply || baseParam.gui_real_time_apply);
		});
}


namespace Utils {
	template <typename KT = void*, typename VT = void*>
	class CSDictEditor {
	public:
		// @param dict: Dictionary instance.
		// @param dictTypeStr: Reflection type. eg: "System.Collections.Generic.Dictionary`2[System.Int32, System.Int32]"
		CSDictEditor(void* dict, const char* dictTypeStr) {
			dic_klass = il2cpp_symbols::get_system_class_from_reflection_type_str(dictTypeStr);
			this->dict = dict;

			get_Item_method = il2cpp_class_get_method_from_name(dic_klass, "get_Item", 1);
			Add_method = il2cpp_class_get_method_from_name(dic_klass, "Add", 2);
			ContainsKey_method = il2cpp_class_get_method_from_name(dic_klass, "ContainsKey", 1);

			dic_get_Item = (dic_get_Item_t)get_Item_method->methodPointer;
			dic_Add = (dic_Add_t)Add_method->methodPointer;
			dic_containsKey = (dic_containsKey_t)ContainsKey_method->methodPointer;
		}

		void Add(KT key, VT value) {
			dic_Add(dict, key, value, Add_method);
		}

		bool ContainsKey(KT key) {
			return dic_containsKey(dict, key, ContainsKey_method);
		}

		VT get_Item(KT key) {
			return dic_get_Item(dict, key, get_Item_method);
		}

		VT operator[] (KT key) {
			return get_Item(key);
		}

		void* dict;
		void* dic_klass;

	private:
		typedef VT(*dic_get_Item_t)(void*, KT, void* mtd);
		typedef VT(*dic_Add_t)(void*, KT, VT, void* mtd);
		typedef VT(*dic_containsKey_t)(void*, KT, void* mtd);

		CSDictEditor();
		MethodInfo* get_Item_method;
		MethodInfo* Add_method;
		MethodInfo* ContainsKey_method;
		dic_get_Item_t dic_get_Item;
		dic_Add_t dic_Add;
		dic_containsKey_t dic_containsKey;
	};

	template <typename T = void*>
	class CSListEditor {
	public:
		CSListEditor(void* list) {
			list_klass = il2cpp_symbols::get_class_from_instance(list);
			lst = list;

			lst_get_Count_method = il2cpp_class_get_method_from_name(list_klass, "get_Count", 0);
			lst_get_Item_method = il2cpp_class_get_method_from_name(list_klass, "get_Item", 1);
			lst_Add_method = il2cpp_class_get_method_from_name(list_klass, "Add", 1);

			lst_get_Count = reinterpret_cast<lst_get_Count_t>(lst_get_Count_method->methodPointer);
			lst_get_Item = reinterpret_cast<lst_get_Item_t>(lst_get_Item_method->methodPointer);
			lst_Add = reinterpret_cast<lst_Add_t>(lst_Add_method->methodPointer);
		}

		void Add(T value) {
			lst_Add(lst, value, lst_Add_method);
		}

		T get_Item(int index) {
			return lst_get_Item(lst, index, lst_get_Item_method);
		}

		int get_Count() {
			return lst_get_Count(lst, lst_get_Count_method);
		}

		T operator[] (int key) {
			return get_Item(key);
		}

		class Iterator {
		public:
			Iterator(CSListEditor<T>* editor, int index) : editor(editor), index(index) {}

			T operator*() const {
				return editor->get_Item(index);
			}

			Iterator& operator++() {
				++index;
				return *this;
			}

			bool operator!=(const Iterator& other) const {
				return index != other.index;
			}

		private:
			CSListEditor<T>* editor;
			int index;
		};

		Iterator begin() {
			return Iterator(this, 0);
		}

		Iterator end() {
			return Iterator(this, get_Count());
		}

		void* lst;
		void* list_klass;
	private:
		typedef T(*lst_get_Item_t)(void*, int, void* mtd);
		typedef void(*lst_Add_t)(void*, T, void* mtd);
		typedef int(*lst_get_Count_t)(void*, void* mtd);

		MethodInfo* lst_get_Item_method;
		MethodInfo* lst_Add_method;
		MethodInfo* lst_get_Count_method;

		lst_get_Item_t lst_get_Item;
		lst_Add_t lst_Add;
		lst_get_Count_t lst_get_Count;
	};

}


namespace
{
	void path_game_assembly();
	void patchNP(HMODULE module);
	bool mh_inited = false;
	void* load_library_w_orig = nullptr;
	bool (*CloseNPGameMon)();

	void reopen_self() {
		int result = MessageBoxW(NULL, L"未检测到目标加载，插件初始化失败。是否重启游戏？", L"提示", MB_OKCANCEL);

		if (result == IDOK)
		{
			STARTUPINFOA startupInfo{ .cb = sizeof(STARTUPINFOA) };
			PROCESS_INFORMATION pi{};
			const auto commandLine = GetCommandLineA();
			if (CreateProcessA(NULL, commandLine, NULL, NULL, FALSE, 0, NULL, NULL, &startupInfo, &pi)) {
				// printf("open external plugin: %s (%lu)\n", commandLine, pi.dwProcessId);
				// DWORD dwRetun = 0;
				// WaitForSingleObject(pi.hProcess, INFINITE);
				// GetExitCodeProcess(pi.hProcess, &dwRetun);
				// printf("plugin exit: %d\n", dwRetun);
				CloseHandle(pi.hThread);
				CloseHandle(pi.hProcess);
			}
			TerminateProcess(GetCurrentProcess(), 0);
		}
	}

	HMODULE __stdcall load_library_w_hook(const wchar_t* path)
	{
		using namespace std;
		// printf("load library: %ls\n", path);
		if (!exd && (wstring_view(path).find(L"NPGameDLL.dll") != wstring_view::npos)) {
			// printf("fing NP\n");
			// Sleep(10000000000000);
			// printf("end sleep\n");
			auto ret = reinterpret_cast<decltype(LoadLibraryW)*>(load_library_w_orig)(path);
			patchNP(ret);
			if (environment_get_stacktrace) {
				// printf("NP: %ls\n", environment_get_stacktrace()->start_char);
			}
			return ret;
		}
		// else if (path == L"GameAssembly.dll"sv) {
		//	auto ret = reinterpret_cast<decltype(LoadLibraryW)*>(load_library_w_orig)(path);
		//	return ret;
		// }
		else if (path == L"cri_ware_unity.dll"sv) {
			path_game_assembly();
		}

		return reinterpret_cast<decltype(LoadLibraryW)*>(load_library_w_orig)(path);
	}

	void* (*Encoding_get_UTF8)();
	Il2CppString* (*Encoding_GetString)(void* _this, void* bytes);
	bool isInitedEncoding = false;

	void initEncoding() {
		if (isInitedEncoding) return;
		isInitedEncoding = true;
		convertPtrType(&Encoding_get_UTF8, il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.Text", "Encoding", "get_UTF8", 0));
		convertPtrType(&Encoding_GetString, il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.Text", "Encoding", "GetString", 1) - 0x1B0);
		// convertPtrType(&Encoding_GetString, 0x182ABF800);  // F800 = PTR - 0x1B0
		// printf("Encoding_GetString at %p\n", Encoding_GetString);
		/*
		auto Encoding_GetString_addr = il2cpp_symbols::find_method("mscorlib.dll", "System.Text", "Encoding", [](const MethodInfo* mtd) {
			if (mtd->parameters_count == 1) {
				//if (strcmp(mtd->name, "GetString") == 0) {
				//	printf("GetString Type: %x\n", mtd->parameters->parameter_type->type);
				//}
			}
			return false;
			});
			*/

	}

	Il2CppString* bytesToIl2cppString(void* bytes) {
		initEncoding();
		auto encodingInstance = Encoding_get_UTF8();
		// return Encoding_GetString(encodingInstance, bytes);
		return Encoding_GetString(encodingInstance, bytes);
	}

	struct TransparentStringHash : std::hash<std::wstring>, std::hash<std::wstring_view>
	{
		using is_transparent = void;
	};

	typedef std::unordered_set<std::wstring, TransparentStringHash, std::equal_to<void>> AssetPathsType;
	std::unordered_map<std::string, void*> CustomAssetBundleGcHandleMap{};
	void* (*AssetBundle_LoadFromFile)(Il2CppString* path, UINT32 crc, UINT64 offset);

	void* ReplaceFontGcHandle;
	bool (*Object_IsNativeObjectAlive)(void*);
	void* (*AssetBundle_LoadAsset)(void* _this, Il2CppString* name, Il2CppReflectionType* type);
	Il2CppReflectionType* Font_Type;

	std::unordered_set<std::string> unfoundAssetBundles{};

	void* LoadExternAsset(std::string assetFullPath, Il2CppReflectionType* assetType) {
		if (unfoundAssetBundles.find(assetFullPath) != unfoundAssetBundles.end()) {
			return nullptr;
		}

		const std::string delimiter = "::";
		size_t index = assetFullPath.rfind(delimiter);
		std::string bundlePath, assetPath;
		if (index == std::string::npos) {
			bundlePath = "";
			assetPath = assetFullPath;
		}
		else {
			bundlePath = assetFullPath.substr(0, index);
			assetPath = assetFullPath.substr(index + delimiter.length());
		}

		if (bundlePath.empty() || !std::filesystem::exists(bundlePath)) {
			unfoundAssetBundles.emplace(assetFullPath);
			std::cout << "[ERROR] AssetBundle \"" << bundlePath << "\" doesn't exist." << std::endl;
			return nullptr;
		}

		void* assetBundle;
		auto it = CustomAssetBundleGcHandleMap.find(bundlePath);
		if (it != CustomAssetBundleGcHandleMap.end()) {
			auto gcHandle = it->second;
			assetBundle = il2cpp_gchandle_get_target(gcHandle);
		}
		else
		{
			static auto func_Path_GetFullPath = reinterpret_cast<Il2CppString * (*)(Il2CppString*)>(il2cpp_symbols_logged::get_method_pointer("mscorlib.dll", "System.IO", "Path", "GetFullPath", 1));
			const auto extraAssetBundle = AssetBundle_LoadFromFile(func_Path_GetFullPath(il2cpp_string_new(bundlePath.c_str())), 0, 0);
			if (extraAssetBundle) {
				assetBundle = extraAssetBundle;
				CustomAssetBundleGcHandleMap.emplace(bundlePath, il2cpp_gchandle_new(extraAssetBundle, false));
			}
			else {
				std::cout << "[ERROR] Failed to load AssetBundle \"" << bundlePath << "\"." << std::endl;
				return nullptr;
			}
		}

		auto asset = AssetBundle_LoadAsset(assetBundle, il2cpp_string_new(assetPath.c_str()), assetType);
		if (!asset) {
			std::cout << "[ERROR] Failed to load asset \"" << assetFullPath << "\"." << std::endl;
			return nullptr;
		}
		return asset;
	}

	bool firstFontUnfoundError = true;
	void* getReplaceFont() {
		void* replaceFont{};
		if (g_custom_font_path.empty()) return replaceFont;

		if (ReplaceFontGcHandle)
		{
			replaceFont = il2cpp_gchandle_get_target(ReplaceFontGcHandle);

			// 加载场景时会�?Resources.UnloadUnusedAssets 干掉，且不受 DontDestroyOnLoad 影响，暂且判断是否存活，并在必要的时候重新加�?
			// TODO: 考虑挂载�?GameObject �?
			// AssetBundle 不会被干�?
			if (Object_IsNativeObjectAlive(replaceFont))
			{
				return replaceFont;
			}
			else
			{
				il2cpp_gchandle_free(std::exchange(ReplaceFontGcHandle, nullptr));
			}
		}

		replaceFont = LoadExternAsset(g_custom_font_path, Font_Type);
		if (replaceFont)
		{
			ReplaceFontGcHandle = il2cpp_gchandle_new(replaceFont, false);
		}
		else
		{
			if (firstFontUnfoundError) {
				firstFontUnfoundError = false;
				printf("[ERROR] Failed to load the font to replace.\n");
			}
		}

		return replaceFont;
	}

	HOOK_ORIG_TYPE DataFile_GetBytes_orig;
	bool (*DataFile_IsKeyExist)(Il2CppString*);

	void set_fps_hook(int value);
	void set_vsync_count_hook(int value);

	std::filesystem::path dumpBasePath("dumps");

	// 调用之前检�?DataFile_IsKeyExist
	void fmtAndDumpJsonBytesData(const std::wstring& dumpName) {
		const auto dumpNameIl = il2cpp_symbols::NewWStr(dumpName);
		auto dataBytes = (reinterpret_cast<void* (*)(Il2CppString*)>HOOK_GET_ORIG(DataFile_GetBytes))(dumpNameIl);
		auto newStr = bytesToIl2cppString(dataBytes);
		auto writeWstr = std::wstring(newStr->start_char);
		const std::wstring searchStr = L"\r";
		const std::wstring replaceStr = L"\\r";
		size_t pos = writeWstr.find(searchStr);
		while (pos != std::wstring::npos) {
			writeWstr.replace(pos, 1, replaceStr);
			pos = writeWstr.find(searchStr, pos + replaceStr.length());
		}
		if (writeWstr.ends_with(L",]")) {  // 代哥�?Json 就是不一�?
			writeWstr.erase(writeWstr.length() - 2, 1);
		}
		const auto dumpLocalFilePath = dumpBasePath / SCLocal::getFilePathByName(dumpName, true, dumpBasePath);
		std::ofstream dumpFile(dumpLocalFilePath, std::ofstream::out);
		dumpFile << utility::conversions::to_utf8string(writeWstr).c_str();
		printf("dump %ls success. (%ls)\n", dumpName.c_str(), dumpLocalFilePath.c_str());
	}

	int dumpScenarioDataById(const std::string& sid) {
		int i = 0;
		int notFoundCount = 0;
		int dumpedCount = 0;
		printf("dumping: %s\n", sid.c_str());
		while (true) {
			const auto dumpName = std::format(L"{}_{:02}.json", utility::conversions::to_utf16string(sid), i);
			const auto dumpNameIl = il2cpp_symbols::NewWStr(dumpName);
			if (!DataFile_IsKeyExist(dumpNameIl)) {
				// printf("%ls - continue.\n", dumpName.c_str());
				notFoundCount++;
				if (notFoundCount < 5) {
					i++;
					continue;
				}
				else {
					break;
				}
			}
			fmtAndDumpJsonBytesData(dumpName);
			dumpedCount++;
			i++;
		}
		return dumpedCount;
	}

	bool dumpScenarioDataByJsonFileName(const std::string& fileName) {
		std::string searchName;
		if (!fileName.ends_with(".json")) {
			searchName = fileName + ".json";
		}
		else {
			searchName = fileName;
		}
		auto searchNameStr = il2cpp_string_new(searchName.c_str());
		if (!DataFile_IsKeyExist(searchNameStr)) return false;
		fmtAndDumpJsonBytesData(utility::conversions::to_string_t(searchName));
		return true;
	}

	void dumpByteArray(const std::wstring& tag, const std::wstring& name, void* bytes) {
		static auto WriteAllBytes = reinterpret_cast<void (*)(Il2CppString*, void*)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.IO",
				"File", "WriteAllBytes", 2)
			);

		std::filesystem::path dumpPath = dumpBasePath / tag;
		if (!std::filesystem::is_directory(dumpPath)) {
			std::filesystem::create_directories(dumpPath);
		}
		std::filesystem::path dumpName = dumpPath / name;
		WriteAllBytes(il2cpp_symbols::NewWStr(dumpName.c_str()), bytes);

	}

	int dumpScenarioFromCatalog();

	std::string localizationDataCache("{}");
	int dumpAllScenarioData() {
		try {
			return dumpScenarioFromCatalog();
		}
		catch (std::exception& e) {
			printf("dumpScenarioFromCatalog error: %s\n", e.what());
		}
		// 下方方法已过�?
		int totalCount = 0;
		const auto titleData = nlohmann::json::parse(localizationDataCache);
		for (auto& it : titleData.items()) {
			const auto& key = it.key();
			const std::string_view keyView(key);
			if (keyView.starts_with("mlADVInfo_Title")) {
				totalCount += dumpScenarioDataById(key.substr(16));
			}
		}
		return totalCount;
	}

	bool guiStarting = false;
	void startSCGUI() {
		if (guiStarting) return;
		guiStarting = true;
		std::thread([]() {
			printf("GUI START\n");
			guimain();
			guiStarting = false;
			printf("GUI END\n");
			}).detach();
	}

	void* (*ReadAllBytes)(Il2CppString*);
	void* readFileAllBytes(const std::wstring& name) {
		return ReadAllBytes(il2cpp_symbols::NewWStr(name));
	}

	void itLocalizationManagerDic(void* _this) {
		if (!SCGUIData::needExtractText) return;
		SCGUIData::needExtractText = false;

		static auto LocalizationManager_klass = il2cpp_symbols::get_class_from_instance(_this);
		static auto dic_field = il2cpp_class_get_field_from_name(LocalizationManager_klass, "dic");
		auto dic = il2cpp_symbols::read_field(_this, dic_field);

		static auto toJsonStr = reinterpret_cast<Il2CppString * (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Newtonsoft.Json.dll", "Newtonsoft.Json",
				"JsonConvert", "SerializeObject", 1)
			);

		auto jsonStr = toJsonStr(dic);
		printf("dump text...\n");
		std::wstring jsonWStr(jsonStr->start_char);

		if (!std::filesystem::is_directory(dumpBasePath)) {
			std::filesystem::create_directories(dumpBasePath);
		}
		std::ofstream file(dumpBasePath / "localify.json", std::ofstream::out);
		const auto writeStr = utility::conversions::to_utf8string(jsonWStr);
		localizationDataCache = writeStr;
		file << writeStr.c_str();
		file.close();
		printf("write done.\n");

		const auto dumpCount = dumpAllScenarioData();
		printf("Dump finished. Total %d files\n", dumpCount);

		return;
	}

	void updateDicText(void* _this, Il2CppString* category, int id, std::string& newStr) {
		static auto LocalizationManager_klass = il2cpp_symbols::get_class_from_instance(_this);
		static auto dic_field = il2cpp_class_get_field_from_name(LocalizationManager_klass, "dic");
		auto dic = il2cpp_symbols::read_field(_this, dic_field);

		static auto dic_klass = il2cpp_symbols::get_class_from_instance(dic);
		static auto dict_get_Item = reinterpret_cast<void* (*)(void*, void*)>(
			il2cpp_class_get_method_from_name(dic_klass, "get_Item", 1)->methodPointer
			);

		auto categoryDict = dict_get_Item(dic, category);
		static auto cdic_klass = il2cpp_symbols::get_class_from_instance(categoryDict);
		static auto dict_set_Item = reinterpret_cast<void* (*)(void*, int, void*)>(
			il2cpp_class_get_method_from_name(cdic_klass, "set_Item", 2)->methodPointer
			);
		dict_set_Item(categoryDict, id, il2cpp_string_new(newStr.c_str()));

	}

	HOOK_ORIG_TYPE StoryExtensions_IsLocked_orig;
	bool StoryExtensions_IsLocked_hook(void* self) {
		if (g_unlock_PIdol_and_SChara_events) {
			return false;
		}
		else {
			return HOOK_CAST_CALL(bool, StoryExtensions_IsLocked)(self);
		}
	}

	// photo studio unlocking
	// =====================================================================
	// [PATCH] v10 - permanent limited-time EVENTS (Shiny Runway and friends)
	//
	//   The client decides "this event is over" from its own master table
	//   PRISM.Definitions.MstEvent { Id, EventType, BeginDate, EndDate, ... }.
	//   That table is inside the encrypted master, so no offline-server reply
	//   can change it - the two DateTime fields have to be rewritten in
	//   memory, exactly like the costume isUnlocked_ flag was.
	//
	//   v10 hooked set_BeginDate / set_EndDate and WROTE the new dates back into
	//   the master rows.  That crashed the game before the title screen with
	//   ErrorCode[E6A359E6] and produced a 17 MB mst-events.txt full of garbage,
	//   i.e. either the resolved method or its calling convention was wrong, so
	//   the writes landed on unrelated objects.
	//
	//   v11 is therefore strictly READ-ONLY: it hooks the *getter* get_EndDate
	//   and replaces its RETURN VALUE.  Nothing is ever written to memory, and
	//   the override only happens when the returned value is unmistakably a
	//   DateTime in ticks (2000..2100).  If this build ever returns something
	//   else (e.g. a pointer to the struct), the original value is handed back
	//   untouched - a wrong guess can therefore only fail to have an effect, it
	//   cannot corrupt anything.
	//
	//   System.DateTime is one ulong of 100 ns ticks since 0001-01-01:
	//       ticks = (unixSeconds + 62135596800) * 10000000
	//   2000-01-01 -> 630822816000000000
	//   2038-01-19 -> 642830804470000000   (the value handed back = "never ends")
	//
	//   mst-events.txt always records the real values, so the data is verifiable
	//   even with the patch switched off (scsp-config.json "extendEventDates").
	//
	//   v13 (diagnostic, NO hooks): v12 crashed the game twice right after it
	//   installed its hooks (0xc0000005 inside GameAssembly, same offset both
	//   runs).  runway-diag.txt showed why the getters cannot be hooked:
	//   get_EndDate / get_BeginDate report MH_ERROR_ALREADY_CREATED (their code
	//   addresses are already hooked or shared via ICF with unrelated methods -
	//   which is also why v11 never produced mst-events.txt), and the two new
	//   hooks that did install sit on addresses shared by other getters.
	//   v13 therefore installs NOTHING and calls NOTHING: it reads the real
	//   stored values straight out of MasterData.Events by field offset
	//   (mst-events-table.txt) and writes an install report (runway-diag.txt).
	//
	//   v14 (the real fix, still NO hooks): once per session the newest
	//   Shiny Runway row (EventType==7, highest Id) is overwritten in the
	//   live master - EndDate and DisplayEndDate := 2099-12-31 23:59:59,
	//   BeginDate stays 2026-09-26 20:30 (already in the past), so the
	//   event window permanently contains "now" and the event can never be
	//   over.  The write targets the exact FieldInfo offset of the row that
	//   was just verified to be a real MstEvent - no hook, no managed call,
	//   no other object is touched.  The result is logged to
	//   mst-events-patch.txt (old value -> new value, read back).
	//
	//   v15: identical writes, but applied to EVERY Shiny Runway row
	//   (EventType==7) of this master - all five holdings become permanent
	//   events in the list, each still with its own real BeginDate.  Rows
	//   that fail the DateTime sanity check are skipped individually, so
	//   one odd row can never keep the others from being patched.
	// =====================================================================

	namespace EventDates {
		// v13: strictly read-only master dump.  No hooks, no managed calls -
		// every value is read straight out of the master objects by field
		// offset, so nothing here can execute game code or write memory.
		std::mutex& Mtx() { static std::mutex m; return m; }

		void DumpLine(const std::string& line) {
			std::lock_guard<std::mutex> lk(Mtx());
			std::ofstream f("mst-events-table.txt", std::ios::app);
			if (!f.is_open()) return;
			f << line << "\n";
			f.flush();
		}

		bool PlausiblePtr(uint64_t p) {
			return p >= 0x10000ULL && p < 0x7FFFFFFFFFFFULL && (p & 7) == 0;
		}

		// klass pointer of a live object = first 8 bytes (pure read)
		void* ClassOf(void* obj) {
			if (!obj || !PlausiblePtr((uint64_t)obj)) return nullptr;
			return il2cpp_symbols::get_class_from_instance(obj);
		}

		const char* ClassNameOf(void* obj) {
			auto k = ClassOf(obj);
			return k ? il2cpp_class_get_name(k) : nullptr;
		}

		FieldInfo* Field(void* klass, const char* name) {
			return klass ? il2cpp_symbols_logged::il2cpp_class_get_field_from_name(klass, name) : nullptr;
		}

		void* ReadPtr(void* obj, const char* fieldName) {
			auto fi = Field(ClassOf(obj), fieldName);
			if (!fi) return nullptr;
			return il2cpp_symbols::read_field<void*>(obj, fi);
		}

		int ReadInt(void* obj, const char* fieldName) {
			auto fi = Field(ClassOf(obj), fieldName);
			if (!fi) return -1;
			return il2cpp_symbols::read_field<int>(obj, fi);
		}

		std::string Hex(uint64_t v) {
			char b[32];
			snprintf(b, sizeof(b), "%llx", (unsigned long long)v);
			return b;
		}

		std::string PtrStr(void* p) { return "0x" + Hex((uint64_t)p); }

		// IL2CPP array on x64: [klass(8) monitor(8) bounds(8) max_length(4)+pad]
		// -> elements start at +0x20
		int ArrayLength(void* arr) {
			if (!arr || !PlausiblePtr((uint64_t)arr)) return 0;
			int n = *reinterpret_cast<int*>(reinterpret_cast<uintptr_t>(arr) + 0x18);
			return (n >= 0 && n <= 1000000) ? n : 0;
		}
		uintptr_t ArrayElem(void* arr, int i, int stride) {
			return reinterpret_cast<uintptr_t>(arr) + 0x20 + (size_t)i * stride;
		}

		// MstEvent backing fields (names verified against global-metadata.dat)
		struct MstFields {
			FieldInfo* id = nullptr;
			FieldInfo* type = nullptr;
			FieldInfo* begin = nullptr;
			FieldInfo* end = nullptr;
			FieldInfo* dispEnd = nullptr;
		};
		MstFields& Fields() {
			static MstFields f = [] {
				MstFields r;
				auto k = il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstEvent");
				if (k) {
					r.id = Field(k, "<Id>k__BackingField");
					r.type = Field(k, "<EventType>k__BackingField");
					r.begin = Field(k, "<BeginDate>k__BackingField");
					r.end = Field(k, "<EndDate>k__BackingField");
					r.dispEnd = Field(k, "<DisplayEndDate>k__BackingField");
				}
				return r;
			}();
			return f;
		}

		// ---------------- v14 "never ends" patch (field write only) ----------------
		// 2099-12-31 23:59:59 UTC as a System.DateTime: ticks since 0001-01-01
		// = 662380415990000000, Kind=Utc sets bit 62.
		constexpr uint64_t kNeverEnds = 5274066434417387904ULL;

		// v15: every EventType==7 row seen by the master walk (dedup by Id -
		// the walk can be attempted more than once per session)
		std::vector<std::pair<int, void*>> g_runwayRows;

		void PatchLine(const std::string& line) {
			std::lock_guard<std::mutex> lk(Mtx());
			std::ofstream f("mst-events-patch.txt", std::ios::app);
			if (!f.is_open()) return;
			f << line << "\n";
			f.flush();
		}

		bool LooksLikeDateTime(uint64_t raw) {
			uint64_t ticks = raw & 0x3FFFFFFFFFFFFFFFULL;
			return ticks >= 630822816000000000ULL   // 2000-01-01
				&& ticks <= 662380415990000000ULL;  // 2099-12-31
		}

		// called once, right after the master walk has seen every row
		void ApplyPatch() {
			static bool done = false;
			if (done) return;
			done = true;
			if (!g_extend_event_dates) {
				PatchLine("extendEventDates=false - master untouched (diagnostic run)");
				return;
			}
			if (g_runwayRows.empty()) {
				PatchLine("no EventType==7 row found - master untouched");
				return;
			}
			auto& F = Fields();
			if (!F.end || !F.dispEnd) {
				PatchLine("MstEvent date fields unresolved - master untouched");
				return;
			}
			PatchLine("patching " + std::to_string(g_runwayRows.size()) + " Shiny Runway row(s)");
			for (auto& r : g_runwayRows) {
				int id = r.first;
				void* row = r.second;
				uint64_t oldEnd = il2cpp_symbols::read_field<uint64_t>(row, F.end);
				uint64_t oldDisp = il2cpp_symbols::read_field<uint64_t>(row, F.dispEnd);
				// sanity: the old values must look like real DateTimes (2000..2099),
				// otherwise this row is not what we think it is - do not touch it
				if (!LooksLikeDateTime(oldEnd) || !LooksLikeDateTime(oldDisp)) {
					PatchLine("row id=" + std::to_string(id)
						+ " has unexpected date values - skipped");
					continue;
				}
				il2cpp_symbols::write_field<uint64_t>(row, F.end, kNeverEnds);
				il2cpp_symbols::write_field<uint64_t>(row, F.dispEnd, kNeverEnds);
				uint64_t newEnd = il2cpp_symbols::read_field<uint64_t>(row, F.end);
				uint64_t newDisp = il2cpp_symbols::read_field<uint64_t>(row, F.dispEnd);
				PatchLine("PATCHED id=" + std::to_string(id)
					+ " row=" + PtrStr(row)
					+ " end " + std::to_string(oldEnd) + " -> " + std::to_string(newEnd)
					+ " | displayEnd " + std::to_string(oldDisp) + " -> " + std::to_string(newDisp));
			}
		}

		// (v13: no call logging, no caller resolution, no managed method calls -
		// all values are read straight from the row's fields.)

		// ---------------- v13 master table dump (pure field reads) ----------------
		// MasterData.Events (name verified against global-metadata.dat) holds the
		// MstEvent table.  Dump the client's own rows once per session so the real
		// stored dates can be compared with what the getters report.  Every value
		// below is read straight from the object graph - no method is called.
		std::string CN(void* o) {
			const char* n = ClassNameOf(o);
			return n ? n : "?";
		}

		void DumpRow(void* item, int* count) {
			if (!item || *count >= 4000) return;
			if (!PlausiblePtr((uint64_t)item)) return;
			auto k = il2cpp_symbols::get_class_from_instance(item);
			const char* cn = k ? il2cpp_class_get_name(k) : nullptr;
			if (!cn || strcmp(cn, "MstEvent") != 0) return;
			auto& F = Fields();
			if (!F.id || !F.type || !F.begin || !F.end || !F.dispEnd) return;
			++*count;
			int idv = il2cpp_symbols::read_field<int>(item, F.id);
			int tv = il2cpp_symbols::read_field<int>(item, F.type);
			if (tv == 7) {
				// v15 target list: dedup by Id, keep the first pointer seen
				bool seen = false;
				for (auto& r : g_runwayRows) { if (r.first == idv) { seen = true; break; } }
				if (!seen && g_runwayRows.size() < 64) g_runwayRows.push_back(std::make_pair(idv, item));
			}
			char buf[320];
			snprintf(buf, sizeof(buf),
				"MstEvent id=%d type=%d begin=%llu end=%llu displayEnd=%llu",
				idv, tv,
				(unsigned long long)il2cpp_symbols::read_field<uint64_t>(item, F.begin),
				(unsigned long long)il2cpp_symbols::read_field<uint64_t>(item, F.end),
				(unsigned long long)il2cpp_symbols::read_field<uint64_t>(item, F.dispEnd));
			DumpLine(buf);
		}

		bool Contains(const char* hay, const char* needle) {
			return hay && strstr(hay, needle) != nullptr;
		}

		// walkers: the container class is decided from its own name, then the
		// backing fields are read directly (List`1 / Dictionary`2 / SortedList`2 /
		// array).  Element stride assumes the standard IL2CPP x64 layout.
		void DumpListLike(void* list, int* n, const char* itemsName, const char* sizeName) {
			auto arr = ReadPtr(list, itemsName);
			int size = ReadInt(list, sizeName);
			if (size < 0) size = ArrayLength(arr);
			if (size > 4000) size = 4000;
			DumpLine("  (list " + CN(list) + " size=" + std::to_string(size) + ")");
			if (!arr || !PlausiblePtr((uint64_t)arr)) { DumpLine("  (items array missing)"); return; }
			for (int i = 0; i < size; i++) DumpRow(*(void**)ArrayElem(arr, i, 8), n);
		}

		void DumpDictionary(void* dict, int* n) {
			auto entries = ReadPtr(dict, "_entries");
			int count = ReadInt(dict, "_count");
			if (count < 0) count = ArrayLength(entries);
			if (count > 1000000) count = 1000000;
			DumpLine("  (dict " + CN(dict) + " count=" + std::to_string(count) + ")");
			if (!entries || !PlausiblePtr((uint64_t)entries)) { DumpLine("  (entries array missing)"); return; }
			for (int i = 0; i < count; i++) {
				uintptr_t e = ArrayElem(entries, i, 24);   // Entry<int, MstEvent>
				if (*(int*)e < 0) continue;               // free slot
				DumpRow(*(void**)(e + 16), n);
			}
		}

		void DumpSortedList(void* sl, int* n) {
			auto values = ReadPtr(sl, "values");
			int size = ReadInt(sl, "_size");
			if (size < 0) size = ArrayLength(values);
			if (size > 4000) size = 4000;
			DumpLine("  (sortedlist " + CN(sl) + " size=" + std::to_string(size) + ")");
			if (!values || !PlausiblePtr((uint64_t)values)) { DumpLine("  (values array missing)"); return; }
			for (int i = 0; i < size; i++) DumpRow(*(void**)ArrayElem(values, i, 8), n);
		}

		void DumpArray(void* arr, int* n) {
			int len = ArrayLength(arr);
			DumpLine("  (array len=" + std::to_string(len) + ")");
			for (int i = 0; i < len && i < 4000; i++) DumpRow(*(void**)ArrayElem(arr, i, 8), n);
		}

		// fallback: storage class unknown - probe the usual backing field names
		// and report what exists so the next build can target it exactly
		void ProbeUnknown(void* container, int* n) {
			(void)n;
			auto k = ClassOf(container);
			DumpLine("  (unknown container " + CN(container) + " - probing fields)");
			static const char* kProbe[] = { "_items", "items", "_values", "values", "_list", "list", "_entries", "entries", "_array", "array", "_data", "data" };
			for (const char* fn : kProbe) {
				auto fi = Field(k, fn);
				if (!fi) continue;
				DumpLine(std::string("    field ") + fn + " offset=" + std::to_string(fi->offset));
			}
		}

		void TryDumpTable() {
			static long frame = 0;
			static int tries = 0;
			static bool finished = false;
			if (finished) return;
			if ((++frame % 60) != 1) return;
			if (++tries > 180) { finished = true; DumpLine("(gave up after 180 attempts)"); return; }

			// the only managed calls kept: two getters proven safe in v11/v12
			static auto method_get_Instance = il2cpp_symbols_logged::get_method(
				"PRISM.Adapters.dll", "PRISM.Adapters", "IAdapterLocator", "get_Instance", 0);
			if (!method_get_Instance || !method_get_Instance->methodPointer) return;
			auto locator = method_get_Instance->Invoke<Il2CppObject*>(nullptr, {});
			if (!locator) return;
			auto locatorType = il2cpp_symbols::get_class_from_instance(locator);
			auto mget = locatorType ? il2cpp_class_get_method_from_name(locatorType, "get_MasterData", 0) : nullptr;
			if (!mget || !mget->methodPointer) return;
			auto masterData = mget->Invoke<Il2CppObject*>(locator, {});
			if (!masterData) return;

			static auto klass_MasterData = il2cpp_symbols_logged::get_class(
				"PRISM.Definitions.dll", "PRISM.Definitions", "MasterData");
			if (!klass_MasterData) return;
			auto fi = il2cpp_symbols_logged::il2cpp_class_get_field_from_name(klass_MasterData, "Events");
			if (!fi) { DumpLine("MasterData.Events field not found"); return; }
			auto table = il2cpp_symbols::read_field<Il2CppObject*>(masterData, fi);
			if (!table) { DumpLine("MasterData.Events = null"); return; }
			DumpLine("MasterData.Events -> " + CN(table) + " @ " + PtrStr(table));

			// SortedMasterTable`2 itself has no fields - "data" lives on the base
			// MasterTable`1, which il2cpp_class_get_field_from_name also searches
			auto data = ReadPtr(table, "data");
			DumpLine("  data=" + PtrStr(data));
			if (!data || !PlausiblePtr((uint64_t)data)) return;
			const char* dcn = ClassNameOf(data);
			DumpLine(std::string("  data class=") + (dcn ? dcn : "?"));
			int n = 0;
			if (Contains(dcn, "List`1")) DumpListLike(data, &n, "_items", "_size");
			else if (Contains(dcn, "Dictionary`2")) DumpDictionary(data, &n);
			else if (Contains(dcn, "SortedList`2")) DumpSortedList(data, &n);
			else if (Contains(dcn, "[]")) DumpArray(data, &n);
			else ProbeUnknown(data, &n);
			DumpLine("  entries=" + std::to_string(n));
			if (n > 0) {
				finished = true;
				ApplyPatch();   // v15: overwrite every Shiny Runway row's dates
			}
		}
	}

	// =====================================================================
	// [DIAG] v21 - runway master/runtime field dump (read-only reflection).
	//   The il2cpp_symbols import table has no field-enumeration entries, so
	//   il2cpp_class_get_fields / il2cpp_field_get_flags are resolved straight
	//   from GameAssembly.dll; FieldInfo itself carries name/type/offset.
	//   Output (append):
	//     runway-master-dump.txt  - MstRunway*/MstEvent class field lists,
	//       the MasterData field list, every Runway* master table row and
	//       every Shiny Runway MstEvent row with ALL of its fields.
	//     runway-runtime-dump.txt - every RunwayEventStartData handed to
	//       PreLoadAsync (once per object).
	//   Read-only: no writes, no managed calls beyond the two getters
	//   EventDates already uses.
	// =====================================================================
	namespace RunwayDump {
		using EventDates::PlausiblePtr;
		using EventDates::ClassOf;
		using EventDates::ClassNameOf;
		using EventDates::ArrayLength;
		using EventDates::ArrayElem;
		using EventDates::PtrStr;
		using EventDates::Hex;
		using EventDates::ReadPtr;
		using EventDates::ReadInt;

		int g_lines = 0;
		std::unordered_set<uintptr_t> g_seen;
		int g_startDataClasses = 0;

		void DumpLine(const char* file, const std::string& line) {
			if (g_lines++ > 45000) return;
			std::lock_guard<std::mutex> lk(EventDates::Mtx());
			std::ofstream f(file, std::ios::app);
			if (!f.is_open()) return;
			f << line << "\n";
			f.flush();
		}
		void ToMaster(const std::string& l) { DumpLine("runway-master-dump.txt", l); }
		void ToRuntime(const std::string& l) { DumpLine("runway-runtime-dump.txt", l); }

		struct FieldApi {
			void* (*class_get_fields)(void*, void**) = nullptr;
			uint32_t(*field_get_flags)(void*) = nullptr;
			bool ok = false;
		};
		FieldApi& API() {
			static FieldApi a = [] {
				FieldApi r;
				auto m = GetModuleHandleW(L"GameAssembly.dll");
				if (m) {
					r.class_get_fields = reinterpret_cast<decltype(r.class_get_fields)>(GetProcAddress(m, "il2cpp_class_get_fields"));
					r.field_get_flags = reinterpret_cast<decltype(r.field_get_flags)>(GetProcAddress(m, "il2cpp_field_get_flags"));
				}
				r.ok = r.class_get_fields && r.field_get_flags;
				return r;
			}();
			return a;
		}

		bool NameHas(const char* n, std::initializer_list<const char*> keys) {
			if (!n) return false;
			for (auto k : keys) if (strstr(n, k)) return true;
			return false;
		}

		// best-effort "Id" of an Mst* row (backing field then property name)
		std::string BestId(void* obj, const char* cn) {
			if (!obj || !cn || strncmp(cn, "Mst", 3) != 0) return "";
			auto k = ClassOf(obj);
			for (const char* fname : { "<Id>k__BackingField", "<Id>", "Id" }) {
				auto fi = il2cpp_symbols_logged::il2cpp_class_get_field_from_name(k, fname);
				if (fi) return std::format(" {}#{}", cn, il2cpp_symbols::read_field<int>(obj, fi));
			}
			return "";
		}

		std::string ReadValue(void* obj, const FieldInfo* fi, const std::string& ts) {
			const size_t off = (size_t)fi->offset;
			if (off < 0x10 || off > 0x8000) return "(bad-off)";
			auto p = reinterpret_cast<uintptr_t>(obj) + off;
			uint64_t raw = *reinterpret_cast<uint64_t*>(p);
			if (ts == "System.String") {
				try {
					void* s = il2cpp_field_get_value_object((void*)fi, obj);
					if (!s) return "null";
					return "\"" + reinterpret_cast<Il2CppString*>(s)->ToUtf8String() + "\"";
				}
				catch (...) { return "(string-err)"; }
			}
			if (ts == "System.Int64" || ts == "System.UInt64" || ts == "System.DateTime")
				return std::format("{} 0x{}", (long long)raw, Hex(raw));
			if (ts == "System.Int32" || ts == "System.UInt32")
				return std::to_string((int)(uint32_t)raw);
			if (ts == "System.Boolean")
				return (raw & 0xFF) ? "true" : "false";
			if (ts == "System.Single") {
				uint32_t u = (uint32_t)raw; float f = 0;
				std::memcpy(&f, &u, 4);
				return std::to_string(f);
			}
			if (ts == "System.Double") {
				double d = 0; std::memcpy(&d, &raw, 8);
				return std::to_string(d);
			}
			if (PlausiblePtr(raw)) {
				std::string r = PtrStr(reinterpret_cast<void*>(raw));
				auto k2 = ClassOf(reinterpret_cast<void*>(raw));
				const char* cn2 = k2 ? il2cpp_class_get_name(k2) : nullptr;
				if (cn2) r += std::string(" ") + cn2 + BestId(reinterpret_cast<void*>(raw), cn2);
				return r;
			}
			return "0x" + Hex(raw);
		}

		void ReflectDump(void* obj, int depth, const char* tag, bool runtime);

		void DumpContainerElems(void* cont, int stride, int capacity, const char* tag, int depth, bool runtime) {
			int len = ArrayLength(cont);
			if (len > capacity) len = capacity;
			for (int i = 0; i < len; i++) {
				auto e = ArrayElem(cont, i, stride);
				if (!e) continue;
				void* item = *reinterpret_cast<void**>(e);
				if (!item) continue;
				ReflectDump(item, depth, tag, runtime);
			}
		}

		void ReflectDump(void* obj, int depth, const char* tag, bool runtime) {
			if (!obj || !PlausiblePtr((uint64_t)obj)) return;
			void (*W)(const std::string&) = runtime ? ToRuntime : ToMaster;
			if (!g_seen.insert((uintptr_t)obj).second) return;
			auto k = ClassOf(obj);
			const char* cn = k ? il2cpp_class_get_name(k) : nullptr;
			std::string c = cn ? cn : "?";
			W(std::format("  [{}] {} @ {}", tag, c, PtrStr(obj)));

			if (c.find("List`1") != std::string::npos) {
				auto arr = ReadPtr(obj, "_items");
				int size = ReadInt(obj, "_size");
				W(std::format("    list size={} items={}", size, PtrStr(arr)));
				if (arr && PlausiblePtr((uint64_t)arr)) DumpContainerElems(arr, 8, 64, tag, depth, runtime);
				return;
			}
			if (!c.empty() && c.back() == ']') {
				if (NameHas(c.c_str(), { "Runway", "Scene", "Stage", "Mst" })) DumpContainerElems(obj, 8, 64, tag, depth, runtime);
				return;
			}
			if (!API().ok) { W("    (field API unavailable)"); return; }

			void* iter = nullptr;
			void* fiRaw = nullptr;
			int found = 0;
			while ((fiRaw = API().class_get_fields(k, &iter)) != nullptr) {
				if (++found > 250) { W("    ... (field cap)"); break; }
				auto fi = reinterpret_cast<const FieldInfo*>(fiRaw);
				uint32_t flags = API().field_get_flags(fiRaw);
				if (flags & (0x10 | 0x40)) continue;   // static / literal
				std::string ts = fi->type ? il2cpp_type_get_name(fi->type) : "";
				std::string vs = ReadValue(obj, fi, ts);
				W(std::format("    {} = {} ({} @{})", fi->name ? fi->name : "?", vs, ts, fi->offset));
				if (depth <= 0 || ts.empty()) continue;
				if (ts.rfind("System.", 0) == 0
					&& !NameHas(ts.c_str(), { "Runway", "Camerawork", "LiveCut", "Scene", "Stage" })) continue;
				if ((size_t)fi->offset < 0x10 || (size_t)fi->offset > 0x8000) continue;
				uint64_t raw = *reinterpret_cast<uint64_t*>(reinterpret_cast<uintptr_t>(obj) + (size_t)fi->offset);
				if (!PlausiblePtr(raw)) continue;
				auto child = reinterpret_cast<void*>(raw);
				auto ck = ClassOf(child);
				const char* ccn = ck ? il2cpp_class_get_name(ck) : nullptr;
				if (!ccn) continue;
				bool isArr = ts.size() >= 2 && ts[ts.size() - 1] == ']';
				if (!isArr && !NameHas(ccn, { "Runway", "Scene", "Stage", "MstEvent", "Camerawork", "LiveCut" })
					&& !NameHas(ts.c_str(), { "Runway", "Scene", "Stage", "Camerawork", "LiveCut" })) continue;
				if (isArr && !NameHas(ts.c_str(), { "Runway", "Scene", "Stage", "Mst", "Camerawork", "LiveCut" })) continue;
				ReflectDump(child, depth - 1, fi->name ? fi->name : "?", runtime);
			}
		}

		void DumpClassFields(void* klass, const char* label, void (*W)(const std::string&)) {
			if (!klass) { W(std::format("=== class {} : NOT FOUND ===", label)); return; }
			W(std::format("=== fields of {} ===", label));
			if (!API().ok) { W("  (field API unavailable)"); return; }
			void* iter = nullptr;
			void* fiRaw = nullptr;
			int cap = 0;
			while ((fiRaw = API().class_get_fields(klass, &iter)) != nullptr) {
				if (++cap > 300) break;
				auto fi = reinterpret_cast<const FieldInfo*>(fiRaw);
				uint32_t flags = API().field_get_flags(fiRaw);
				if (flags & 0x40) continue;
				std::string ts = fi->type ? il2cpp_type_get_name(fi->type) : "?";
				W(std::format("  {}{} off={} type={}", (flags & 0x10) ? "static " : "", fi->name ? fi->name : "?", fi->offset, ts));
			}
		}

		void DumpTableRows(void* table, const char* label, int maxRows = 1000) {
			ToMaster(std::format("--- table {} ---", label));
			if (!table || !PlausiblePtr((uint64_t)table)) { ToMaster("  (null)"); return; }
			const char* tcn = ClassNameOf(table);
			ToMaster(std::format("  container {} {}", tcn ? tcn : "?", PtrStr(table)));
			auto data = ReadPtr(table, "data");   // MasterTable`1.data
			const char* dcn = data && PlausiblePtr((uint64_t)data) ? ClassNameOf(data) : nullptr;
			ToMaster(std::format("  data={} {}", data ? PtrStr(data) : "(null)", dcn ? dcn : ""));
			if (!dcn) return;
			std::string c = dcn;
			if (c.find("List`1") != std::string::npos) {
				auto arr = ReadPtr(data, "_items");
				int size = ReadInt(data, "_size");
				if (size < 0) size = ArrayLength(arr);
				if (size > maxRows) size = maxRows;
				ToMaster(std::format("  list size={}", size));
				if (arr && PlausiblePtr((uint64_t)arr))
					for (int i = 0; i < size; i++) ReflectDump(*(void**)ArrayElem(arr, i, 8), 1, label, false);
			}
			else if (c.find("Dictionary`2") != std::string::npos) {
				auto entries = ReadPtr(data, "_entries");
				int count = ReadInt(data, "_count");
				if (count < 0) count = ArrayLength(entries);
				if (count > maxRows) count = maxRows;
				ToMaster(std::format("  dict count={}", count));
				if (entries && PlausiblePtr((uint64_t)entries))
					for (int i = 0; i < count; i++) {
						uintptr_t e = ArrayElem(entries, i, 24);
						if (*(int*)e < 0) continue;
						ReflectDump(*(void**)(e + 16), 1, label, false);
					}
			}
			else if (c.find("SortedList`2") != std::string::npos) {
				auto values = ReadPtr(data, "values");
				int size = ReadInt(data, "_size");
				if (size < 0) size = ArrayLength(values);
				if (size > 1000) size = 1000;
				ToMaster(std::format("  sortedlist size={}", size));
				if (values && PlausiblePtr((uint64_t)values))
					for (int i = 0; i < size; i++) ReflectDump(*(void**)ArrayElem(values, i, 8), 1, label, false);
			}
			else if (!c.empty() && c.back() == ']') {
				DumpContainerElems(data, 8, maxRows, label, 1, false);
			}
			else {
				ToMaster(std::format("  (container class {} not walkable)", c));
			}
		}

		// one-shot: dump the runway master tables + all Shiny Runway MstEvent rows
		void TryDumpMasters() {
			static bool done = false;
			static long frame = 0;
			static int tries = 0;
			if (done) return;
			if ((++frame % 90) != 1) return;
			if (++tries > 300) { done = true; return; }
			if (!API().ok) {
				if (tries == 1) ToMaster("field-enumeration API unresolved - dump skipped");
				done = true;
				return;
			}
			if (EventDates::g_runwayRows.empty()) return;

			static auto method_get_Instance = il2cpp_symbols_logged::get_method(
				"PRISM.Adapters.dll", "PRISM.Adapters", "IAdapterLocator", "get_Instance", 0);
			if (!method_get_Instance || !method_get_Instance->methodPointer) return;
			auto locator = method_get_Instance->Invoke<Il2CppObject*>(nullptr, {});
			if (!locator) return;
			auto locatorType = il2cpp_symbols::get_class_from_instance(locator);
			auto mget = locatorType ? il2cpp_class_get_method_from_name(locatorType, "get_MasterData", 0) : nullptr;
			if (!mget || !mget->methodPointer) return;
			auto masterData = mget->Invoke<Il2CppObject*>(locator, {});
			if (!masterData) return;
			done = true;

			ToMaster(std::format("=== v21 runway master dump (pid {}) ===", GetCurrentProcessId()));
			DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstRunwayScene"), "MstRunwayScene", ToMaster);
			DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstRunwayStage"), "MstRunwayStage", ToMaster);
			DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstRunwayMotion"), "MstRunwayMotion", ToMaster);
			DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstEvent"), "MstEvent", ToMaster);
			DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstLiveCutScene"), "MstLiveCutScene", ToMaster);
			DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstLiveCutSceneCostume"), "MstLiveCutSceneCostume", ToMaster);

			auto mk = il2cpp_symbols::get_class_from_instance(masterData);
			ToMaster("=== MasterData fields ===");
			std::vector<std::pair<std::string, void*>> tables;
			void* iter = nullptr;
			void* fiRaw = nullptr;
			int cap = 0;
			while ((fiRaw = API().class_get_fields(mk, &iter)) != nullptr && cap++ < 500) {
				auto fi = reinterpret_cast<const FieldInfo*>(fiRaw);
				const char* fn = fi->name;
				std::string ts = fi->type ? il2cpp_type_get_name(fi->type) : "?";
				void* v = il2cpp_symbols::read_field<void*>(masterData, fi);
				const char* vc = v && PlausiblePtr((uint64_t)v) ? ClassNameOf(v) : nullptr;
				ToMaster(std::format("  {} : {} = {} {}", fn ? fn : "?", ts,
					v && PlausiblePtr((uint64_t)v) ? PtrStr(v) : "(null)", vc ? vc : ""));
				if (fn && (strstr(fn, "Runway") || strstr(fn, "LiveCutScene")) && v && PlausiblePtr((uint64_t)v))
					tables.emplace_back(fn, v);
			}
			for (auto& kv : tables)
				DumpTableRows(kv.second, kv.first.c_str(),
					NameHas(kv.first.c_str(), { "LiveCutScene" }) ? 400 : 1000);

			ToMaster("=== MstEvent runway rows (all fields) ===");
			for (auto& r : EventDates::g_runwayRows) {
				ToMaster(std::format("-- event row id={} @ {}", r.first, PtrStr(r.second)));
				ReflectDump(r.second, 1, "MstEvent", false);
			}
			ToMaster("=== v21 master dump complete ===");
		}

		// v22: last runway event id seen by RunwayUnitConfirmationModel ctor
		int g_lastEventId = 0;   // [DIAG] v22

		// v22: runtime scene override test switch (env SCSP_RUNWAY_SCENE=900_DressO_Summer etc.)
		void ForceSceneName(Il2CppObject* data) {
			static std::string forced = [] {
				const char* v = getenv("SCSP_RUNWAY_SCENE");
				return v ? std::string(v) : std::string();
			}();
			if (forced.empty() || !data) return;
			try {
				auto k = ClassOf(data);
				const char* cn = k ? il2cpp_class_get_name(k) : nullptr;
				if (!cn || !strstr(cn, "RunwayEventStartData")) return;
				auto fi = il2cpp_symbols_logged::il2cpp_class_get_field_from_name(k, "<SceneName>k__BackingField");
				if (!fi) { ToRuntime("[scene-force] <SceneName> field not found"); return; }
				auto s = il2cpp_string_new(forced.c_str());
				il2cpp_symbols::write_field<Il2CppString*>(data, fi, s);
				ToRuntime(std::format("[scene-force] SceneName -> \"{}\"", forced));
			}
			catch (...) {}
		}

		// runtime: every RunwayEventStartData handed to PreLoadAsync
		void DumpStartData(Il2CppObject* data) {
			if (!data) return;
			try {
				auto k = ClassOf(data);
				const char* cn = k ? il2cpp_class_get_name(k) : nullptr;
				if (!cn) return;
				const bool runway = NameHas(cn, { "Runway" });
				const bool startData = NameHas(cn, { "StartData" });
				if (!runway && !startData) return;
				if (!runway && g_startDataClasses >= 2) return;
				static std::unordered_set<uintptr_t> seen;
				if (!seen.insert((uintptr_t)data).second) return;
				if (seen.size() > 200) return;
				if (!runway) g_startDataClasses++;
				ToRuntime(std::format("=== start data #{} {} event={} @ {} ===",
					(int)seen.size(), cn, g_lastEventId, PtrStr(data)));
				ReflectDump(data, 4, cn, true);
			}
			catch (...) {}
		}
	}

	// v13: the four MstEvent getter hooks were removed - those addresses are
	// ICF-shared with unrelated methods and hooking them crashed the game
	// (GameAssembly.dll+0x20af266).  All date inspection is pure field reads.

	HOOK_ORIG_TYPE DioramaProductViewModel_IsLocked_orig;
	bool DioramaProductViewModel_IsLocked_hook(void* self) {
		if (g_unlock_photo_studio) {
			return false;
		}
		return HOOK_CAST_CALL(bool, DioramaProductViewModel_IsLocked)(self);
	}

	HOOK_ORIG_TYPE RunwayPoseSettingContentViewModel_ctor_orig;
	void RunwayPoseSettingContentViewModel_ctor_hook(void* self, void* motion, int position) {
		HOOK_CAST_CALL(void, RunwayPoseSettingContentViewModel_ctor)(self, motion, position);

		static auto klass_MstRunwayMotion = il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstRunwayMotion");
		static auto method_MstRunwayMotion_get_Id = il2cpp_symbols_logged::get_method(klass_MstRunwayMotion, "get_Id", 0);
		static auto method_MstRunwayMotion_get_MotionName = il2cpp_symbols_logged::get_method(klass_MstRunwayMotion, "get_MotionName", 0);
		static auto method_MstRunwayMotion_get_IsPose = il2cpp_symbols_logged::get_method(klass_MstRunwayMotion, "get_IsPose", 0);
		static auto method_MstRunwayMotion_get_IsWalkingPattern = il2cpp_symbols_logged::get_method(klass_MstRunwayMotion, "get_IsWalkingPattern", 0);

		const auto managedMotion = (Il2CppObject*)motion;

		static bool motionSaved = false;
		static bool headerPrinted = false;

		if (!motionSaved) {
			if (!headerPrinted) {
				std::cout << "=== Runway Motions ===" << std::endl << "Id\tName\tIsWalking\tIsPose\n";
				headerPrinted = true;
			}

			auto id = method_MstRunwayMotion_get_Id->Invoke(managedMotion, {})->unbox_value<int>();
			auto name = method_MstRunwayMotion_get_MotionName->Invoke<Il2CppString*>(managedMotion, {})->ToUtf8String();
			auto isWalking = method_MstRunwayMotion_get_IsWalkingPattern->Invoke(managedMotion, {})->unbox_value<bool>();
			auto isPose = method_MstRunwayMotion_get_IsPose->Invoke(managedMotion, {})->unbox_value<bool>();

			if (knownRunwayMotions.find(id) != knownRunwayMotions.end()) {
				motionSaved = true;
			}
			else {
				std::cout
					<< id << '\t' << name << '\t'
					<< (isWalking ? "O" : "X") << '\t' << (isPose ? "O" : "X")
					<< std::endl;

				RunwayMotion savedata{
					.Id = id,
					.Name = name,
					.IsWalking = isWalking,
					.IsPose = isPose
				};
				knownRunwayMotions.emplace(id, savedata);
			}
		}
	}

	namespace SoloUnlock { int DrySwimsuitCostumeId(int id); }
	HOOK_ORIG_TYPE LocalizationManager_GetTextOrNull_orig;
	Il2CppString* LocalizationManager_GetTextOrNull_hook(void* _this, Il2CppString* category, int id) {
		if (g_max_fps != -1) set_fps_hook(g_max_fps);
		if (g_vsync_count != -1) set_vsync_count_hook(g_vsync_count);
		itLocalizationManagerDic(_this);
		if (const int dry = SoloUnlock::DrySwimsuitCostumeId(id); dry && category) {
			const auto key = category->ToUtf8String();
			if (key.starts_with("mlCostume")) {
				auto* original = LocalizationManager_GetTextOrNull_hook(_this, category, dry);
				if (key.ends_with("_Name")) {
					auto text = original ? original->ToUtf8String() : std::string("Swimsuit");
					text += "\xef\xbc\x88\xe6\xbf\xa1\xe3\x82\x8c\xef\xbc\x89";
					return il2cpp_string_new(text.c_str());
				}
				return original;
			}
		}
		std::string resultText = "";
		if (SCLocal::getLocalifyText(utility::conversions::to_utf8string(category->start_char), id, &resultText)) {
			//updateDicText(_this, category, id, resultText);
			return il2cpp_string_new(resultText.c_str());
		}
		// GG category: mlPublicText_GameGuard, id: 1
		return HOOK_CAST_CALL(Il2CppString*, LocalizationManager_GetTextOrNull)(_this, category, id);
	}

	HOOK_ORIG_TYPE GetResolutionSize_orig;
	Vector2Int_t GetResolutionSize_hook(void* camera, void* method) {
		auto ret = HOOK_CAST_CALL(Vector2Int_t, GetResolutionSize)(camera, method);
		if (g_3d_resolution_scale != 1.0f) {
			ret.x *= g_3d_resolution_scale;
			ret.y *= g_3d_resolution_scale;
			SCCamera::currRenderResolution.x = ret.x;
			SCCamera::currRenderResolution.y = ret.y;
		}
		return ret;
	}

	static const char* UnityShaderUsualPropertyNames[] = {
		"_MainTex",
		"_BaseMap",
		"_Color",
		"_BaseColor",
		"_TintColor",
		"_MainTex_ST",
		"_NormalMap",
		"_BumpMap",
		"_Metallic",
		"_Glossiness",
		"_Smoothness",
		"_SpecColor",
		"_SpecularColor",
		"_EmissionColor",
		"_EmissionMap",
		"_OcclusionMap",
		"_HeightMap",
		"_ParallaxMap",
		"_Cutoff",
		"_AlphaClipThreshold",
		"_DetailAlbedoMap",
		"_DetailNormalMap",
		"_RimColor",
		"_RimPower",
		"_EmissionScaleUI",
		"_GlossMapScale",
		"_Time",
		"_SinTime",
		"_CosTime"
	};
	static std::vector<int> UnityShaderUsualPropertyNameIds{};

	std::unordered_set<std::string> dumpedTextureNames{};
	std::map<std::string, std::vector<int>> shaderPropIds{};

	Il2CppObject* CreateNewTexure2D(int width, int height) {
		static auto klass_Texture2D = il2cpp_symbols::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "Texture2D");
		static auto ctor_Texture2D_2 = il2cpp_class_get_method_from_name(klass_Texture2D, ".ctor", 2);
		auto tex = (Il2CppObject*)il2cpp_object_new(klass_Texture2D);
		void* args_ctor_Texture2D_2[2]{ &width, &height };
		reflection::Invoke(ctor_Texture2D_2, tex, (Il2CppObject**)args_ctor_Texture2D_2, "DumpTexture2D|new Texture2D");
		return tex;
	}

	void PrintProgressBar(uint32_t i, uint32_t upper, bool withLeadingReturn) {
		if (withLeadingReturn) printf("\r");
		float percent = i / (float)upper * 100.f;
		int charCount = (int)(percent / 10);
		printf("[");
		for (int c = 0; c < charCount; ++c) { printf("="); }
		for (int c = charCount; c < 10; ++c) { printf(" "); }
		printf("] %.4f%% (%u)", percent, i);
	}

	void SaveShaderTextureIds(const std::string& shaderName, const std::vector<int>& propIds) {
		if (!std::filesystem::exists(g_localify_base)) {
			std::cerr << "[ERROR] Failed to save shader data. (root data directory \"" << g_localify_base << "\" doesn't exist)" << std::endl;
			return;
		}

		auto filepath = g_localify_base / "shaderdata";
		if (!std::filesystem::exists(filepath)) {
			if (!std::filesystem::create_directory(filepath)) {
				std::cerr << "[ERROR] Failed to save shader data. (failed to create data directory)" << std::endl;
				return;
			}
		}
		filepath /= shaderName;

		rapidjson::Document doc;
		doc.SetArray();
		auto& allocator = doc.GetAllocator();
		for (int id : propIds) {
			doc.PushBack(id, allocator);
		}

		rapidjson::StringBuffer buffer;
		rapidjson::Writer<rapidjson::StringBuffer> writer(buffer);
		doc.Accept(writer);

		std::ofstream ofs(filepath);
		if (!ofs.is_open()) {
			std::cerr << "[ERROR] Failed to save shader data. (failed to open the file " << filepath << std::endl;
			return;
		}
		ofs << buffer.GetString();
		if (!ofs) {
			std::cerr << "[ERROR] Failed to save shader data. (failed to write contents)" << "\n";
			return;
		}
	}

	void DetectShaderTextureIds(const std::string& shaderName, Il2CppObject* material, std::vector<int>& propIds, uint32_t upper = 0) {
		static auto method_Material_PropertyToID = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Shader", "PropertyToID", 1);
		if (UnityShaderUsualPropertyNameIds.size() == 0) {
			auto length = sizeof(UnityShaderUsualPropertyNames) / sizeof(UnityShaderUsualPropertyNames[0]);
			for (int i = 0; i < length; ++i) {
				auto name = (Il2CppObject*)il2cpp_string_new(UnityShaderUsualPropertyNames[i]);
				auto boxed = reflection::Invoke(method_Material_PropertyToID, nullptr, &name, "DetectShaderTextureIds|Material::PropertyToID");
				auto id = il2cpp_symbols::unbox<int>(boxed);
				UnityShaderUsualPropertyNameIds.push_back(id);
			}
		}

		static auto method_Material_GetTextureImpl = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Material", "GetTextureImpl", 1);
		if (upper == 0) upper = UINT32_MAX;
		auto startTime = std::chrono::steady_clock::now();
		auto lastTime = startTime;
		PrintProgressBar(0, upper, false);
		int i = 0;
	LOOP_START:
		for (; i <= upper; ++i) {
			auto now = std::chrono::steady_clock::now();
			if (now - lastTime >= std::chrono::seconds(1)) {
				PrintProgressBar(i, upper, true);
				lastTime = now;
			}

			auto pi = &i;
			auto t = reflection::Invoke(method_Material_GetTextureImpl, material, (Il2CppObject**)&pi, "DetectShaderTextureIds|Material::GetTextureImpl");
			if (t != nullptr) {
				propIds.push_back(i);
				printf("\rTextureId found at %i          \n", i);
			}
		}
		if (upper < UINT32_MAX) {
			for (int knownId : UnityShaderUsualPropertyNameIds) {
				if (knownId > upper) {
					auto pi = &knownId;
					auto t = reflection::Invoke(method_Material_GetTextureImpl, material, (Il2CppObject**)&pi, "DetectShaderTextureIds|Material::GetTextureImpl");
					if (t != nullptr) {
						propIds.push_back(i);
						printf("\rTextureId found at %i          \n", i);
					}
				}
			}
		}
		PrintProgressBar(upper, upper, true);
		printf("\n");
		if (upper == UINT32_MAX) {
			SaveShaderTextureIds(shaderName, propIds);
		}
		else {
			printf("[INFO] Shader data won't be saved for a quick probing.\n");
		}
	}
	bool DetectShaderTextureIdsUnsafe(const std::string& shaderName, Il2CppObject* material, std::vector<int>& propIds) {
		bool isFirst = true;
		for (auto id : propIds) {
			if (!isFirst) std::cout << ", ";
			std::cout << id;
			isFirst = false;
		}
		std::cout << "}" << std::endl;

		auto success = material_texture_ids_sim::enumerate_texture_property_name_ids_from_managed_material(
			material, propIds
		);

		isFirst = true;
		for (auto id : propIds) {
			if (!isFirst) std::cout << ", ";
			std::cout << id;
			isFirst = false;
		}
		std::cout << "}" << std::endl;
		return success;
	}

	bool TryLoadShaderData(const std::string& shaderName) {
		auto filepath = g_localify_base / "shaders" / shaderName;

		if (!std::filesystem::exists(filepath)) {
			return false;
		}

		std::ifstream ifs(filepath, std::ios::binary);
		if (!ifs.is_open()) {
			std::cerr << "[ERROR] Failed to open file " << filepath << std::endl;
			return false;
		}

		std::string content;
		content.assign((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());

		rapidjson::Document doc;
		doc.Parse(content.c_str());
		if (doc.HasParseError()) {
			std::cerr << "[ERROR] Failed to deserialize " << filepath << std::endl;
			return false;
		}

		if (!doc.IsArray()) {
			std::cerr << "[ERROR] Invalid shader data " << filepath << std::endl;
			return false;
		}

		std::vector<int> propIds{};
		for (rapidjson::SizeType i = 0; i < doc.Size(); ++i) {
			const rapidjson::Value& v = doc[i];
			if (!v.IsInt()) {
				std::cerr << "[ERROR] Invalid shader data " << filepath << " (element " << i << ")" << std::endl;
				continue;
			}
			int value = v.GetInt();
			propIds.push_back(value);
		}

		shaderPropIds.insert_or_assign(shaderName, std::move(propIds));
		return true;
	}

	void LoadReplacementTextures() {
		const auto filepath = g_localify_base / "textures";
		if (!std::filesystem::exists(filepath))
			return;
		for (const auto& entry : std::filesystem::directory_iterator(filepath)) {
			if (entry.is_regular_file()) {
				std::filesystem::path filePath = entry.path();
				std::string stem = filePath.stem().string();
				std::string name = filePath.filename().string();
				replacementTexureNames[stem] = name;
			}
		}
	}

	void ReplaceMaterialTexture(Il2CppObject* meterial, int width, int height, std::string texName, int texId) {
		static auto method_File_ReadAllBytes = il2cpp_symbols_logged::get_method_corlib(
			"System.IO", "File", "ReadAllBytes", 1
		);
		static auto method_ImageConversion_LoadImage_2 = il2cpp_symbols_logged::get_method(
			"UnityEngine.ImageConversionModule.dll", "UnityEngine", "ImageConversion", "LoadImage", 2
		);
		static auto method_Material_SetTextureImpl = il2cpp_symbols_logged::get_method(
			"UnityEngine.CoreModule.dll", "UnityEngine", "Material", "SetTextureImpl", 2
		);

		auto it = replacementTexureNames.find(texName);
		if (it != replacementTexureNames.end()) {
			auto replacementFilepath = g_localify_base / "textures" / it->second;
			if (std::filesystem::exists(replacementFilepath)) {
				auto tex = CreateNewTexure2D(width, height);
				auto managedFilepath = (Il2CppObject*)il2cpp_string_new(replacementFilepath.string().c_str());
				auto bytes = reflection::Invoke(method_File_ReadAllBytes, nullptr, &managedFilepath, "LoadReplacementTexture|File::ReadAllBytes");
				Il2CppObject* args_ImageConversion_LoadImage_2[2]{ tex, bytes };
				reflection::InvokeVoid(method_ImageConversion_LoadImage_2, nullptr, args_ImageConversion_LoadImage_2, "LoadReplacementTexture|ImageConversion::LoadImage");
				Il2CppObject* args_Material_SetTextureImpl[2]{ (Il2CppObject*)(&texId), tex };
				reflection::InvokeVoid(method_Material_SetTextureImpl, meterial, args_Material_SetTextureImpl, "LoadReplacementTexture|Material::SetTextureImpl");
				printf("Texture '%s' is replaced.\n", texName.c_str());
			}
		}
	}

	// reference: https://github.com/Kimjio/imas-sc-prism-localify
	// returns: name of the texture
	std::string DumpTexture2D(Il2CppObject* texture, std::string type, int* pOutWidth = nullptr, int* pOutHeight = nullptr) {
		if (texture == nullptr) return "";

		static int32_t zero = 0, one = 1;
		static auto klass_Int32 = il2cpp_symbols_logged::get_class_corlib("System", "Int32");
		static auto klass_Rect = (Il2CppClass*)il2cpp_symbols_logged::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "Rect");
		static auto klass_RenderTextureFormat = (Il2CppClass*)il2cpp_symbols_logged::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "RenderTextureFormat");
		static auto klass_RenderTextureReadWrite = (Il2CppClass*)il2cpp_symbols_logged::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "RenderTextureReadWrite");

		static auto method_UnityObject_getname = il2cpp_symbols_logged::get_method(
			"UnityEngine.CoreModule.dll", "UnityEngine",
			"Object", "get_name", 0);
		auto textureName = reflection::Invoke<Il2CppString*>(method_UnityObject_getname, texture, nullptr, "DumpTexture2D|Object::get_name");

		std::string strTextureName = reflection::helper::ToUtf8(textureName);
		if (dumpedTextureNames.contains(strTextureName)) {
			return strTextureName;
		}

		auto method_getwidth = il2cpp_class_get_method_from_name(texture->klass, "get_width", 0);
		auto method_getheight = il2cpp_class_get_method_from_name(texture->klass, "get_height", 0);
		auto managedWidth = reflection::Invoke(method_getwidth, texture, nullptr, "DumpTexture2D|Texture2D::get_width");
		auto managedHeight = reflection::Invoke(method_getheight, texture, nullptr, "DumpTexture2D|Texture2D::get_height");
		auto width = il2cpp_symbols::unbox<int>(managedWidth);
		auto height = il2cpp_symbols::unbox<int>(managedHeight);

		if (pOutWidth != nullptr) {
			*pOutWidth = width;
		}
		if (pOutHeight != nullptr) {
			*pOutHeight = height;
		}

		// var renderTexture = RenderTexture.GetTemporary(width, height, 0, 0, 1);
		static auto method_RenderTexture_GetTemporary_5 = il2cpp_symbols_logged::get_method(
			"UnityEngine.CoreModule.dll", "UnityEngine",
			"RenderTexture", "GetTemporary", 5);
		void* args_RenderTexture_GetTemporary_5[5]{ &width, &height, &zero, &zero, &one };
		auto renderTexture = reflection::Invoke(method_RenderTexture_GetTemporary_5, nullptr, (Il2CppObject**)args_RenderTexture_GetTemporary_5, "DumpTexture2D|RenderTexture::GetTemporary");

		// Graphics.Blit(texture, renderTexture);
		static auto method_Graphics_Blit_2 = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Graphics", "Blit", 2);
		Il2CppObject* args_Graphics_Blit_2[2]{ texture, renderTexture };
		reflection::InvokeVoid(method_Graphics_Blit_2, nullptr, args_Graphics_Blit_2, "DumpTexture2D|Graphics::Blit2");

		// var previous = RenderTexture.active;
		static auto method_RenderTexture_getactive = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "RenderTexture", "get_active", 0);
		auto previous = reflection::Invoke(method_RenderTexture_getactive, nullptr, nullptr, "DumpTexture2D|RenderTexture::get_active");

		// RenderTexture.active = renderTexture;
		static auto method_RenderTexture_setactive = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "RenderTexture", "set_active", 1);
		reflection::InvokeVoid(method_RenderTexture_setactive, nullptr, &renderTexture, "DumpTexture2D|RenderTexture::set_active");

		// var readableTexture = new Texture2D(width, height);
		auto readableTexture = CreateNewTexure2D(width, height);

		// readableTexture.ReadPixels(new Rect(0, 0, width, height), 0, 0);
		static auto method_Texture2D_ReadPixels = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Texture2D", "ReadPixels", 3);
		auto rect = Rect_t{ 0.f, 0.f, (float)width, (float)height };
		void* args_Texture2D_ReadPixels[3]{ &rect , &zero, &zero };
		reflection::InvokeVoid(method_Texture2D_ReadPixels, readableTexture, (Il2CppObject**)args_Texture2D_ReadPixels, "DumpTexture2D|Texture2D::ReadPixels");

		// readableTexture.Apply();
		static auto method_Texture2D_Apply = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Texture2D", "Apply", 0);
		reflection::InvokeVoid(method_Texture2D_Apply, readableTexture, nullptr, "DumpTexture2D|Texture2D::Apply");

		// RenderTexture.set_active(previous);
		reflection::InvokeVoid(method_RenderTexture_setactive, nullptr, &previous, "DumpTexture2D|RenderTexture::set_active(previous)");
		// RenderTexture.ReleaseTemporary(renderTexture);
		static auto method_RenderTexture_ReleaseTemporary = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "RenderTexture", "ReleaseTemporary", 1);
		reflection::InvokeVoid(method_RenderTexture_ReleaseTemporary, nullptr, &renderTexture, "DumpTexture2D|RenderTexture::ReleaseTemporary");

		// var pngData = ImageConversion.EncodeToPNG(readableTexture);
		static auto method_ImageConversion_EncodeToPNG = il2cpp_symbols::get_method("UnityEngine.ImageConversionModule.dll", "UnityEngine", "ImageConversion", "EncodeToPNG", 1);
		auto pngData = reflection::Invoke<Il2CppArray*>(method_ImageConversion_EncodeToPNG, nullptr, &readableTexture, "DumpTexture2D|ImageConversion::EncodeToPNG");

		static auto klass_String = il2cpp_symbols_logged::get_class_corlib("System", "String");
		static auto method_String_Replace = il2cpp_symbols::find_method(
			klass_String,
			[](const MethodInfo* mi) {
				if (2 != il2cpp_method_get_param_count(mi)) return false;
				return 0 == strcmp("String", il2cpp_symbols::il2cpp_method_get_param_type_name(mi, 0));
			});
		Il2CppObject* args_String_Replace[2]{ (Il2CppObject*)il2cpp_string_new("|"), (Il2CppObject*)il2cpp_string_new("_") };
		reflection::Invoke(method_String_Replace, (Il2CppObject*)textureName, args_String_Replace, "DumpTexture2D|String::Replace");

		static auto method_Directory_Exists = il2cpp_symbols_logged::get_method_corlib("System.IO", "Directory", "Exists", 1);
		static auto method_Directory_CreateDirectory = il2cpp_symbols_logged::get_method_corlib("System.IO", "Directory", "CreateDirectory", 1);
		static auto method_File_WriteAllBytes = il2cpp_symbols_logged::get_method_corlib("System.IO", "File", "WriteAllBytes", 2);

		Il2CppObject* mstr;

		mstr = (Il2CppObject*)il2cpp_string_new("TextureDump");
		if (!il2cpp_symbols::unbox<bool>(
			reflection::Invoke(method_Directory_Exists, nullptr, &mstr, "DumpTexture2D|Directory::Exists")
		)) {
			reflection::Invoke(method_Directory_CreateDirectory, nullptr, &mstr, "DumpTexture2D|Directory::CreateDirectory");
		}

		mstr = (Il2CppObject*)il2cpp_string_new(("TextureDump/" + type).c_str());
		if (!il2cpp_symbols::unbox<bool>(
			reflection::Invoke(method_Directory_Exists, nullptr, &mstr, "DumpTexture2D|Directory::Exists")
		)) {
			reflection::Invoke(method_Directory_CreateDirectory, nullptr, &mstr, "DumpTexture2D|Directory::CreateDirectory");
		}

		// File.WriteAllBytes(saveFilePath, pngData);
		std::string saveFilePath = "TextureDump/" + type + "/" + strTextureName;
		if (strTextureName.find(".png") == std::string::npos) {
			saveFilePath += ".png";
		}

		Il2CppObject* args_File_WriteAllBytes[2]{
			(Il2CppObject*)il2cpp_string_new(saveFilePath.c_str()),
			pngData
		};
		std::cout << "[DumpTexture2D] " << saveFilePath << std::endl;
		reflection::Invoke(method_File_WriteAllBytes, nullptr, args_File_WriteAllBytes, "DumpTexture2D|File::WriteAllBytes");
		dumpedTextureNames.emplace(strTextureName);

		return strTextureName;
	}

	// =====================================================================
	// [DIAG] v23 - runway scene discovery: while a runway run is playing,
	// scan loaded TMP texts + textures, log names/texts to
	// runway-runtime-dump.txt and export candidate textures as PNG into
	// TextureDump/scene-scan/ so the wall/screen art source can be identified.
	// =====================================================================
	namespace RunwaySceneScan {
		int g_countdown = -1;
		int g_pass = 0;
		int g_dumped = 0;
		std::unordered_set<uintptr_t> g_seenTmp;
		std::unordered_set<uintptr_t> g_seenTex;
		std::unordered_set<std::string> g_seenNames;
		std::vector<void*> g_dumpQueue;

		void Log(const std::string& l) { RunwayDump::ToRuntime(l); }

		bool NameHasAny(const std::string& s, std::initializer_list<const char*> keys) {
			for (auto k : keys) if (s.find(k) != std::string::npos) return true;
			return false;
		}

		Il2CppArray* FindAllOfType(void* k) {
			static auto m = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Resources", "FindObjectsOfTypeAll", 1);
			if (!m || !m->methodPointer || !k) return nullptr;
			auto type = il2cpp_type_get_object(il2cpp_class_get_type(k));
			if (!type) return nullptr;
			return m->Invoke<Il2CppArray*>(nullptr, { (Il2CppObject*)type });
		}

		std::string ObjName(void* obj) {
			static auto getName = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Object", "get_name", 0);
			if (!getName || !getName->methodPointer) return "";
			auto s = getName->Invoke<Il2CppString*>((Il2CppObject*)obj, {});
			return s ? s->ToUtf8String() : std::string();
		}

		void ScanTmpClass(const char* cls) {
			auto k = il2cpp_symbols_logged::get_class("Unity.TextMeshPro.dll", "TMPro", cls);
			if (!k) { Log(std::format("  [tmp-scan] {} class NOT FOUND", cls)); return; }
			auto getText = il2cpp_class_get_method_from_name(k, "get_text", 0);
			auto arr = FindAllOfType(k);
			int n = arr ? RunwayDump::ArrayLength(arr) : 0;
			int cap = n > 400 ? 400 : n;
			int matched = 0;
			for (int i = 0; i < cap; i++) {
				void* obj = *reinterpret_cast<void**>(RunwayDump::ArrayElem(arr, i, 8));
				if (!obj) continue;
				if (!g_seenTmp.insert((uintptr_t)obj).second) continue;
				std::string txt;
				if (getText && getText->methodPointer) {
					auto ts = getText->Invoke<Il2CppString*>((Il2CppObject*)obj, {});
					if (ts) txt = ts->ToUtf8String();
				}
				if (NameHasAny(txt, { "ShowPiece", "Shiny", "SHINY", "Runway", "RUNWAY", "Collection", "2026", "Spring", "Summer", "DressO" })) {
					matched++;
					Log(std::format("  [tmp] {} obj=\"{}\" text=\"{}\"", cls, ObjName(obj), txt));
				}
			}
			Log(std::format("  [tmp-scan] {} loaded={} scannedNew={} matched={}", cls, n, cap, matched));
		}

		void ScanTextures(const char* cls) {
			auto k = il2cpp_symbols_logged::get_class("UnityEngine.CoreModule.dll", "UnityEngine", cls);
			if (!k) { Log(std::format("  [tex-scan] {} NOT FOUND", cls)); return; }
			auto arr = FindAllOfType(k);
			int n = arr ? RunwayDump::ArrayLength(arr) : 0;
			int cap = n > 800 ? 800 : n;
			int matched = 0;
			for (int i = 0; i < cap; i++) {
				void* obj = *reinterpret_cast<void**>(RunwayDump::ArrayElem(arr, i, 8));
				if (!obj) continue;
				if (!g_seenTex.insert((uintptr_t)obj).second) continue;
				std::string nm = ObjName(obj);
				if (nm.empty()) continue;
				if (g_seenNames.insert(nm).second)
					Log(std::format("  [tex-name] {} {}", cls, nm));
				if (NameHasAny(nm, { "DressO", "Logo", "Title", "ShowPiece", "Wall", "Screen", "Board", "Banner", "Panel", "Sign", "Monitor", "2026", "Runway", "Label" })) {
					matched++;
					if (g_dumped + (int)g_dumpQueue.size() < 24) g_dumpQueue.push_back(obj);
				}
			}
			Log(std::format("  [tex-scan] {} loaded={} scannedNew={} matched={}", cls, n, cap, matched));
		}

		void TickSceneScan() {
			if (!g_dumpQueue.empty()) {
				void* ptr = g_dumpQueue.front();
				g_dumpQueue.erase(g_dumpQueue.begin());
				try {
					g_dumped++;
					DumpTexture2D((Il2CppObject*)ptr, "scene-scan");
				}
				catch (...) {}
				return;
			}
			if (g_countdown < 0) return;
			if (g_countdown > 0) { g_countdown--; return; }
			g_pass++;
			Log(std::format("=== runway scene scan pass {} (event={}) ===", g_pass, RunwayDump::g_lastEventId));
			try {
				ScanTmpClass("TextMeshProUGUI");
				ScanTmpClass("TextMeshPro");
				ScanTextures("Texture2D");
				ScanTextures("RenderTexture");
			}
			catch (...) { Log("  [scene-scan] error during scan"); }
			if (g_pass == 1) g_countdown = 1800;
			else { g_countdown = -1; Log("=== runway scene scan done ==="); }
		}

		void ArmSceneScan() {
			g_countdown = 900;
			g_pass = 0;
			Log(std::format("[scene-scan] armed (event={})", RunwayDump::g_lastEventId));
		}
	}

	void DumpSprite(Il2CppObject* sprite, std::string sourceType) {
		if (sprite == nullptr) return;
		auto method_gettexture = il2cpp_class_get_method_from_name(sprite->klass, "get_texture", 0);
		auto texture = reflection::Invoke(method_gettexture, sprite, nullptr, "DumpSprite|Sprite::get_texture");
		DumpTexture2D(texture, sourceType);
	}

	void DumpMaterial(Il2CppObject* material, std::string sourceType) {
		if (material == nullptr) return;

		static auto method_Material_GetTextureImpl = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Material", "GetTextureImpl", 1);
		static auto method_Material_getshader = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Material", "get_shader", 0);
		auto shader = reflection::Invoke(method_Material_getshader, material, nullptr, "DumpMaterial|Material::get_shader");
		static auto method_Material_getname = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Material", "get_name", 0);
		auto managedShaderName = reflection::Invoke<Il2CppString*>(method_Material_getname, shader, nullptr, "DumpMaterial|Object::get_name");
		auto shaderName = reflection::helper::ToUtf8(managedShaderName);
		std::replace(shaderName.begin(), shaderName.end(), '/', '$');

		auto it = shaderPropIds.find(shaderName);
		if (it == shaderPropIds.end()) {
			if (TryLoadShaderData(shaderName)) {
				printf("Shader data '%s' is loaded from local file.\n", shaderName.c_str());
				it = shaderPropIds.find(shaderName);
			}
			if (it == shaderPropIds.end()) {
				std::vector<int> propIds{};
				uint32_t upper = g_shader_quickprobing ? 8192 : 0;
				printf("Detecting shader '%s'... (%i)\n", shaderName.c_str(), upper);
				if (!(g_shader_unsafe_probing && DetectShaderTextureIdsUnsafe(shaderName, material, propIds))) {
					if (g_shader_unsafe_probing) {
						printf("Failed to probe unsafely. Fall back to normal probing...\n");
						propIds.clear();
					}
					DetectShaderTextureIds(shaderName, material, propIds, upper);
				}
				shaderPropIds.emplace(shaderName, propIds);
				it = shaderPropIds.find(shaderName);
			}
		}
		if (it != shaderPropIds.end()) {
			for (int id : it->second) {
				auto pi = &id;
				auto texture = reflection::Invoke(method_Material_GetTextureImpl, material, (Il2CppObject**)&pi, "DumpMaterial|Material::GetTextureImpl");
				int width = 0, height = 0;
				auto texName = DumpTexture2D(texture, sourceType, &width, &height);
				ReplaceMaterialTexture(material, width, height, texName, id);
			}
		}
	}

	void ExtractAsset(Il2CppObject* obj, Il2CppString* name) {
		static auto klass_Renderer = il2cpp_symbols_logged::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "Renderer");

		if (0 == strcmp(obj->klass->name, "Image")) {
			if (g_extract_asset_image) {
				auto method_getsprite = il2cpp_class_get_method_from_name(obj->klass, "get_sprite", 0);
				auto sprite = reflection::Invoke(method_getsprite, obj, nullptr, "ExtractAsset|Image::get_sprite");
				DumpSprite(sprite, "Image");
			}
		}
		else if (0 == strcmp(obj->klass->name, "RawImage")) {
			if (g_extract_asset_rawimage) {
				auto method_gettexture = il2cpp_class_get_method_from_name(obj->klass, "get_texture", 0);
				auto texture = reflection::Invoke(method_gettexture, obj, nullptr, "ExtractAsset|RawImage::get_texture");
				DumpTexture2D(texture, "RawImage");
			}
		}
		else if (il2cpp_class_is_assignable_from(klass_Renderer, obj->klass)) {
			if (g_extract_asset_renderer) {
				static auto method_Renderer_getsharedMaterial = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Renderer", "get_sharedMaterial", 0);
				static auto method_Renderer_getsharedMaterials = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Renderer", "get_sharedMaterials", 0);

				auto sharedMaterials = reflection::Invoke(method_Renderer_getsharedMaterials, obj, nullptr, "ExtractAsset|Renderer::get_sharedMaterials");
				auto length = il2cpp_array_length(sharedMaterials);
				for (uint32_t i = 0; i < length; ++i) {
					auto material = (Il2CppObject*)il2cpp_symbols::array_get_value(sharedMaterials, i);
					DumpMaterial(material, obj->klass->name);
				}
			}
		}
		else if (0 == strcmp(obj->klass->name, "Sprite")) {
			if (g_extract_asset_sprite) {
				DumpSprite(obj, "Sprite");
			}
		}
		else if (0 == strcmp(obj->klass->name, "Texture")) {
			if (g_extract_asset_texture2d) {
				DumpTexture2D(obj, "Texture2D");
			}
		}
		else if (g_extract_asset_log_unknown_asset) {
			printf("  [Asset] %s : %s\n", reflection::helper::ToUtf8(name).c_str(), obj->klass->name);
		}
	}

	void ExtractAssetsGameObject(Il2CppObject* obj, Il2CppString* name) {
		if (!obj) return;

		if (0 == strcmp(obj->klass->name, "GameObject")) {
			static auto method_GameObject_GetComponentsInternal = il2cpp_symbols::get_method(
				"UnityEngine.CoreModule.dll", "UnityEngine",
				"GameObject", "GetComponentsInternal", 6
			);
			static auto type_UnityObject = reflection::typeof("UnityEngine.CoreModule.dll", "UnityEngine", "Object");
			static auto func_GameObject_GetComponentsInternal = reinterpret_cast<
				Il2CppArray * (*)(
					Il2CppObject * instance,
					void* cppTypeObject,
					bool useSearchTypeAsArrayReturnType,
					bool recursive,
					bool includeInactive,
					bool reverse,
					void* resultList)
			>(method_GameObject_GetComponentsInternal->methodPointer);
			auto components = func_GameObject_GetComponentsInternal(obj, type_UnityObject, true, true, true, false, nullptr);
			auto length = il2cpp_array_length(components);
			for (uint32_t i = 0; i < length; ++i) {
				const auto item = (Il2CppObject*)il2cpp_symbols::array_get_value(components, i);
				static auto method_UnityObject_getname = il2cpp_symbols_logged::get_method(
					"UnityEngine.CoreModule.dll", "UnityEngine",
					"Object", "get_name", 0
				);
				auto name = (Il2CppString*)reflection::Invoke(method_UnityObject_getname, obj, nullptr, "ExtractAssets|Object::get_name");
				ExtractAsset((Il2CppObject*)item, name);
			}
		}
		else ExtractAsset(obj, name);
	}

	HOOK_ORIG_TYPE AssetBundle_LoadAsset_orig;
	void* AssetBundle_LoadAsset_hook(Il2CppObject* _this, Il2CppString* name, Il2CppReflectionType* type)
	{
		static auto method_AssetBundle_get_name = il2cpp_symbols_logged::get_method("UnityEngine.AssetBundleModule.dll", "UnityEngine", "AssetBundle", "get_name", 0);

		if (g_loadasset_output) {
			auto assetBundleName = method_AssetBundle_get_name->Invoke<Il2CppString*>(_this, {});
			auto cAssetBundleName = assetBundleName->toWstring();
			auto cName = name->toWstring();
			std::wcout << L"[LoadAsset] " << cAssetBundleName << "::" << cName;
			auto klass = il2cpp_class_from_il2cpp_type(type->type);
			std::cout << " : " << klass->namespaze << "::" << klass->name << std::endl;
		}

		auto ret = HOOK_CAST_CALL(void*, AssetBundle_LoadAsset)(_this, name, type);

		if (g_extract_asset) {
			ExtractAssetsGameObject((Il2CppObject*)ret, name);
		}

		return ret;
	}

	class SpanReader {
	private:
		const uint8_t* dataPtr;
		size_t dataSize;
		size_t offset;

	public:
		SpanReader(const uint8_t* data, size_t size) : dataPtr(data), dataSize(size), offset(0) {}

		template<typename T>
		T Read() {
			T value;
			std::memcpy(&value, dataPtr + offset, sizeof(T));
			offset += sizeof(T);

			// if !littleEndian
			std::reverse(reinterpret_cast<uint8_t*>(&value), reinterpret_cast<uint8_t*>(&value) + sizeof(T));

			return value;
		}

		uint64_t ReadUInt64() {
			return Read<uint64_t>();
		}

		uint64_t ReadVarUInt64() {
			uint64_t value = 0;
			int shift = 0;

			do {
				uint8_t b = dataPtr[offset++];
				value |= static_cast<uint64_t>(b & 0x7FU) << shift;
				if (b < 0x80)
					break;
				shift += 7;
			} while (64 > shift);

			return value;
		}
	};

	void* FromCatalogInfo(const std::wstring& encodedInfo, const UINT64 rootHash) {
		static auto CatalogManifest_FromValues = reinterpret_cast<void* (*)(UINT64 labelCrc, UINT64 size, UINT64 checksum, UINT64 seed)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogManifest", "FromValues", 4)
			);

		unsigned char info[5120];
		const auto cvString = utility::conversions::to_utf8string(encodedInfo);
		boost::beast::detail::base64::decode(&info, cvString.c_str(), cvString.size());

		SpanReader reader(info, sizeof(info));

		const auto checksum = reader.ReadUInt64();
		const auto size = reader.ReadVarUInt64();
		const auto seed = reader.ReadUInt64();

		// wprintf(L"encodedInfo: %ls, rootHash: %llu, size: %llu, checksum: %llu, seed: %llu\n", encodedInfo.c_str(), rootHash, size, checksum, seed);
		return CatalogManifest_FromValues(rootHash, size, checksum, seed);
	}

	void* entryAsManifest(void* entry) {
		static auto CatalogManifest_FromValues = reinterpret_cast<void* (*)(UINT64 labelCrc, UINT64 size, UINT64 checksum, UINT64 seed)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogManifest", "FromValues", 4)
			);

		static auto CatalogBinaryEntry_klass = il2cpp_symbols::get_class("Limelight.Shared.dll", "Limelight", "CatalogBinaryEntry");
		static auto LabelCrc_field = il2cpp_class_get_field_from_name(CatalogBinaryEntry_klass, "<LabelCrc>k__BackingField");
		static auto Size_field = il2cpp_class_get_field_from_name(CatalogBinaryEntry_klass, "<Size>k__BackingField");
		static auto Checksum_field = il2cpp_class_get_field_from_name(CatalogBinaryEntry_klass, "<Checksum>k__BackingField");
		static auto Seed_field = il2cpp_class_get_field_from_name(CatalogBinaryEntry_klass, "<Seed>k__BackingField");

		const auto LabelCrc = il2cpp_symbols::read_field<UINT64>(entry, LabelCrc_field);
		const auto Size = il2cpp_symbols::read_field<UINT64>(entry, Size_field);
		const auto Checksum = il2cpp_symbols::read_field<UINT64>(entry, Checksum_field);
		const auto Seed = il2cpp_symbols::read_field<UINT64>(entry, Seed_field);

		return CatalogManifest_FromValues(LabelCrc, Size, Checksum, Seed);
	}


	void* checkAndDownloadFile(Il2CppString* fileNameStr) {
		try {
			const std::wstring fileName(fileNameStr->start_char);

			std::filesystem::path userProfile = getenv("UserProfile");
			std::filesystem::path filePath = userProfile / "AppData/LocalLow/BNE/imasscprism/D" / fileName.substr(0, 2) / fileName;
			if (std::filesystem::exists(filePath)) {
				return readFileAllBytes(filePath);
			}

			const auto url = std::format(L"https://asset.imassc.song4.prism.bn765.com/r/{}/{}", fileName.substr(0, 2), fileName);
			web::http::client::http_client_config cfg;
			cfg.set_timeout(utility::seconds(30));
			web::http::client::http_client client(url, cfg);
			auto response = client.request(web::http::methods::GET).get();
			if (response.status_code() != 200) {
				wprintf(L"File download failed: %ls (%d)\n", url.c_str(), response.status_code());
				return NULL;
			}

			concurrency::streams::fstream::open_ostream(filePath.c_str()).then([=](concurrency::streams::ostream output_stream) {
				return response.body().read_to_end(output_stream.streambuf());
				}).then([=](size_t) {
					wprintf(L"File downloaded successfully: %ls\n", filePath.c_str());
					}).wait();

				return readFileAllBytes(filePath);
		}
		catch (std::exception& e) {
			printf("checkAndDownloadFile error: %s\n", e.what());
			return NULL;
		}

	}

	struct GameVersion {
		std::wstring gameVersion;
		std::wstring resourceVersion;
	};

	GameVersion getGameVersions() {
		static auto getGameVersion = reinterpret_cast<Il2CppString * (*)()>(
			il2cpp_symbols::get_method_pointer(
				"UnityEngine.CoreModule.dll", "UnityEngine",
				"Application", "get_version", 0
			)
			);

		static auto Global_get_instance = reinterpret_cast<void* (*)()>(
			il2cpp_symbols::get_method_pointer("PRISM.ResourceManagement.dll", "PRISM",
				"Global", "get_Instance", 0)
			);

		static auto get_CurrentResourceVersion = reinterpret_cast<Il2CppString * (*)(void*)>(
			il2cpp_symbols::get_method_pointer("PRISM.ResourceManagement.dll", "PRISM",
				"Global", "get_CurrentResourceVersion", 0)
			);

		const std::wstring gameVer(getGameVersion()->start_char);
		const std::wstring resVersion(get_CurrentResourceVersion(Global_get_instance())->start_char);

		return GameVersion{ .gameVersion = gameVer , .resourceVersion = resVersion };
	}

	std::pair<void*, void*> getManifestFile(Il2CppString* defaultFileName) {
		try {
			auto defaultData = checkAndDownloadFile(defaultFileName);
			if (defaultData != NULL) {
				return std::make_pair(nullptr, defaultData);
			}
			printf("Try get fallback version...\n");

			static auto CatalogManifest_FromUniqueVersion = reinterpret_cast<void* (*)(Il2CppString * uniqueVersion, Il2CppString * bundleVersion)>(
				il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
					"CatalogManifest", "FromUniqueVersion", 2)
				);
			static auto CatalogManifest_GetRealName = reinterpret_cast<Il2CppString * (*)(void*)>(
				il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
					"CatalogManifest", "GetRealName", 0)
				);

			const auto gameVerInfo = getGameVersions();
			const std::wstring gameVer = gameVerInfo.gameVersion;
			const std::wstring resVersion = gameVerInfo.resourceVersion;

			const auto subPointPos = gameVer.rfind(L'.', -1);
			if (subPointPos == std::wstring::npos) {
				wprintf(L"Invalid game version: %ls\n", gameVer.c_str());
				return std::make_pair(nullptr, nullptr);
			}
			const auto baseVersionString = gameVer.substr(0, subPointPos + 1);
			auto subVersion = std::stoi(gameVer.substr(subPointPos + 1, gameVer.length()));

			while (subVersion >= 0) {
				const auto currentVersion = std::format(L"{}{}", baseVersionString, subVersion);
				wprintf(L"Checking version: %ls\n", currentVersion.c_str());
				auto manifest = CatalogManifest_FromUniqueVersion(il2cpp_symbols::NewWStr(resVersion), il2cpp_symbols::NewWStr(currentVersion));
				if (manifest) {
					auto data = checkAndDownloadFile(CatalogManifest_GetRealName(manifest));
					if (data != NULL) {
						return std::make_pair(manifest, data);
					}
				}
				else {
					printf("manifest is null.\n");
				}
				subVersion--;
			}
		}
		catch (std::exception& ex) {
			printf("getManifestFile error: %s\n", ex.what());
		}
		printf("Get manifest file failed.\n");
		return std::make_pair(nullptr, nullptr);
	}


	int dumpScenarioFromCatalog() {
		static auto string_op_Implicit = reinterpret_cast<void* (*)(void* retstr, Il2CppString*)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System",
				"String", "op_Implicit", 1)
			);

		static auto ReadOnlySpan_char_klass = il2cpp_symbols::get_system_class_from_reflection_type_str(
			"System.ReadOnlySpan`1[System.Char]");

		static auto HashUtils_Crc64 = reinterpret_cast<UINT64(*)(void*, UINT64)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"HashUtils", "Crc64", 2)
			);

		static auto CatalogManifest_GetRealName = reinterpret_cast<Il2CppString * (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogManifest", "GetRealName", 0)
			);

		static auto CatalogBinaryParser_ParseEncoded = reinterpret_cast<void* (*)(void* manifest, void* input)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogBinaryParser", "ParseEncoded", 2)
			);

		static auto CatalogBinary_get_Entries = reinterpret_cast<void* (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogBinary", "get_Entries", 0)
			);

		static auto CatalogBinaryEntry_ToCatalogManifest = reinterpret_cast<void* (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogBinaryEntry", "ToCatalogManifest", 0)
			);

		static auto CatalogBinaryEntry_get_Label = reinterpret_cast<void* (*)(void* retstr, void* _this)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogBinaryEntry", "get_Label", 0)
			);

		static auto CatalogManifest_FromUniqueVersion = reinterpret_cast<void* (*)(Il2CppString * uniqueVersion, Il2CppString * bundleVersion)>(
			il2cpp_symbols::get_method_pointer("Limelight.Shared.dll", "Limelight",
				"CatalogManifest", "FromUniqueVersion", 2)
			);

		static auto CatalogBinaryEntry_klass = il2cpp_symbols::get_class("Limelight.Shared.dll", "Limelight", "CatalogBinaryEntry");
		static auto Label_field = il2cpp_class_get_field_from_name(CatalogBinaryEntry_klass, "<Label>k__BackingField");

		static auto Encoding_get_UTF8 = reinterpret_cast<void* (*)()>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.Text",
				"Encoding", "get_UTF8", 0)
			);

		static auto Encoding_GetString = reinterpret_cast<Il2CppString * (*)(void*, void*, int, int)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.Text",
				"Encoding", "GetString", 3)
			);

		const auto gameVerInfo = getGameVersions();
		const std::wstring gameVer = gameVerInfo.gameVersion;
		const std::wstring resVersion = gameVerInfo.resourceVersion;

		const auto atPos = resVersion.find(L'@');
		const auto simpleVersion = resVersion.substr(0, atPos);
		const auto encodedInfo = resVersion.substr(atPos + 1);

		auto ReadOnlySpan_char = il2cpp_object_new(ReadOnlySpan_char_klass);

		const auto cmpStr = il2cpp_symbols::NewWStr(std::format(L"{}:{}", gameVer, simpleVersion));
		const auto rootHash = HashUtils_Crc64(string_op_Implicit(ReadOnlySpan_char, cmpStr), 0);

		auto manifest = FromCatalogInfo(encodedInfo, rootHash);
		// CatalogManifest_FromUniqueVersion(il2cpp_string_new("10003400@9t5HYphlvDRn0EijwOLgfp0="), il2cpp_string_new("1.7.0"));
		// auto manifest = CatalogManifest_FromUniqueVersion(il2cpp_symbols::NewWStr(resVersion), il2cpp_symbols::NewWStr(gameVer));

		wprintf(L"manifest at %p, rootHash: %llu (%ls), resVersion: %ls\n", manifest, rootHash, cmpStr->start_char, resVersion.c_str());

		auto [newManifest, encodedCatalog] = getManifestFile(CatalogManifest_GetRealName(manifest));
		if (encodedCatalog == nullptr) {
			printf("readCatalog failed: encodedCatalog is NULL.\n");
			return 0;
		}
		if (newManifest != nullptr) {
			manifest = newManifest;
		}

		auto catalog = CatalogBinaryParser_ParseEncoded(manifest, encodedCatalog);  // Limelight.CatalogBinary
		int dumpCount = 0;

		il2cpp_symbols::iterate_IEnumerable(CatalogBinary_get_Entries(catalog), [&dumpCount](void* entry) {
			auto manifest2 = entryAsManifest(entry);
			auto encodedCatalog2 = checkAndDownloadFile(CatalogManifest_GetRealName(manifest2));
			if (encodedCatalog2 == NULL) {
				printf("encodedCatalog2 failed: encodedCatalog is NULL.\n");
				return;
			}
			auto catalog2 = CatalogBinaryParser_ParseEncoded(manifest2, encodedCatalog2);  // Limelight.CatalogBinary

			il2cpp_symbols::iterate_IEnumerable(CatalogBinary_get_Entries(catalog2), [&dumpCount](void* info) {
				static auto toJsonStr = reinterpret_cast<Il2CppString * (*)(void*)>(
					il2cpp_symbols::get_method_pointer("Newtonsoft.Json.dll", "Newtonsoft.Json",
						"JsonConvert", "SerializeObject", 1)
					);

				/*
				wprintf(L"label:\n%ls\n\n", toJsonStr(info)->start_char);
				static auto ArraySegment_Byte_klass = il2cpp_symbols::get_system_class_from_reflection_type_str(
					"System.ArraySegment`1[System.Byte]");
				auto label = il2cpp_object_new(ArraySegment_Byte_klass);  // System.ArraySegment`1<unsigned int8>

				label = CatalogBinaryEntry_get_Label(label, info);  // System.ArraySegment`1<unsigned int8>
				*/

				auto label = il2cpp_field_get_value_object(Label_field, info);

				const std::wstring labelArrayStr(toJsonStr(label)->start_char);
				auto labelArray = nlohmann::json::parse(labelArrayStr);
				std::string labelStr;
				for (auto& i : labelArray) {
					int l = i;
					labelStr += (char)l;
				}

				static std::regex pattern("^s\\d+_\\d+_\\d+$");

				if (std::regex_match(labelStr, pattern)) {
					// printf("labelStr: %s\n", labelStr.c_str());
					if (dumpScenarioDataByJsonFileName(labelStr)) {
						dumpCount++;
					}
				}

				/*
				static auto ArraySegment_Byte_klass = il2cpp_symbols::get_class_from_instance(label);

				static auto ArraySegment_get_Array = reinterpret_cast<void* (*)(void*)>(
					il2cpp_class_get_method_from_name(ArraySegment_Byte_klass, "get_Array", 0)->methodPointer
					);
				static auto ArraySegment_get_Offset = reinterpret_cast<int (*)(void*)>(
					il2cpp_class_get_method_from_name(ArraySegment_Byte_klass, "get_Offset", 0)->methodPointer
					);
				static auto ArraySegment_get_Count = reinterpret_cast<int (*)(void*)>(
					il2cpp_class_get_method_from_name(ArraySegment_Byte_klass, "get_Count", 0)->methodPointer
					);

				auto labelStrArray = ArraySegment_get_Array(label);
				auto labelStrOffset = ArraySegment_get_Offset(label);
				auto labelStrCount = ArraySegment_get_Count(label);


				wprintf(L"labelStrOffset: %d, labelStrCount: %d\n", labelStrOffset, labelStrCount);
				auto labelStr = Encoding_GetString(Encoding_get_UTF8(), labelStrArray, labelStrOffset, labelStrCount);

				wprintf(L"labelStr: %ls\n", labelStr->start_char);*/
				});

			});
		return dumpCount;
	}

	// ---------------------------------------------------------------
	// [v101] lyric capture.
	//
	//   The game itself hands every displayed lyric line to
	//   LiveMVOverlayView.UpdateLyrics / TimelineController.SetLyric, so
	//   these two methods are the only trustworthy source for BOTH the
	//   text and where in the song it appears.  Previously the timeline
	//   was guessed by spreading the lyric file over the singing frames,
	//   which produced a table for the wrong song entirely.
	//
	//   lyric-lines.txt  "NNN<TAB>source<TAB>text"  (UTF-8, rewritten at
	//   the start of every process).  Each write is mirrored to the log,
	//   whose [seconds.millis] prefix maps onto song time through the
	//   "[v87] tick #n time=x" lines.
	int g_lyricDumpCount = 0;
	std::string g_lyricDumpLast;
	void LipDumpLyricText(const char* src, Il2CppString* text) {
		if (!text) return;
		std::string utf8;
		try { utf8 = text->ToUtf8String(); }
		catch (...) { return; }
		if (utf8.empty() || utf8 == g_lyricDumpLast) return;
		g_lyricDumpLast = utf8;
		const int n = ++g_lyricDumpCount;
		try {
			FILE* f = fopen("lyric-lines.txt", n == 1 ? "wb" : "ab");
			if (f) {
				// GetTickCount64 is the same clock the [v87] tick lines are
				// stamped with, so a later pass can map wall clock -> song time.
				const unsigned long long ms = (unsigned long long)GetTickCount64();
				const std::string line = std::format("{:03d}\t{}.{:03d}\t{}\t{}\n",
					n, ms / 1000, ms % 1000, src, utf8);
				fwrite(line.data(), 1, line.size(), f);
				fclose(f);
			}
		}
		catch (...) {}
	}

	HOOK_ORIG_TYPE LiveMVOverlayView_UpdateLyrics_orig;
	void LiveMVOverlayView_UpdateLyrics_hook(void* _this, Il2CppString* text) {
		if (text) { try { LipDumpLyricText("overlay", text); } catch (...) {} }
		const std::wstring origWstr(text->start_char);
		const auto newText = SCLocal::getLyricsTrans(origWstr);
		return HOOK_CAST_CALL(void, LiveMVOverlayView_UpdateLyrics)(_this, il2cpp_string_new(newText.c_str()));
	}

	std::pair<std::wstring, std::string> lastLrc{};
	HOOK_ORIG_TYPE TimelineController_SetLyric_orig;
	void TimelineController_SetLyric_hook(void* _this, Il2CppString* text) {
		if (text) { try { LipDumpLyricText("timeline", text); } catch (...) {} }
		const std::wstring origWstr(text->start_char);
		std::string newText = "";
		if (!origWstr.empty()) {
			if (lastLrc.first.compare(origWstr) != 0) {
				newText = SCLocal::getLyricsTrans(origWstr);
				lastLrc.first = origWstr;
				lastLrc.second = newText;
			}
			else {
				newText = lastLrc.second;
			}
		}
		return HOOK_CAST_CALL(void, TimelineController_SetLyric)(_this, il2cpp_string_new(newText.c_str()));
	}

	HOOK_ORIG_TYPE TMP_Text_set_text_orig;
	void TMP_Text_set_text_hook(void* _this, Il2CppString* value) {
		if (needPrintStack) {
			//wprintf(L"TMP_Text_set_text: %ls\n", value->start_char);
			//printf("%ls\n\n", environment_get_stacktrace()->start_char);
		}
		//if(value) value = il2cpp_symbols::NewWStr(std::format(L"(h){}", std::wstring(value->start_char)));
		HOOK_CAST_CALL(void, TMP_Text_set_text)(
			_this, value
			);
	}

	bool get_NeedsLocalization_func(void* instanceUITextMeshProUGUI) {
		return false;
		/*
		// static auto UITextMeshProUGUI_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "ENTERPRISE.UI", "UITextMeshProUGUI");
		auto this_klass = il2cpp_symbols::get_class_from_instance(instanceUITextMeshProUGUI);
		auto m_EnvMapMatrix_field = il2cpp_class_get_field_from_name(this_klass, "m_EnvMapMatrix");
		auto Matrix4x4_value_field = il2cpp_symbols::get_field("UnityEngine.CoreModule.dll", "UnityEngine", "Matrix4x4", "m32");

		auto m_EnvMapMatrix = il2cpp_symbols::read_field(instanceUITextMeshProUGUI, m_EnvMapMatrix_field);

		printf("%p, m_EnvMapMatrix_field: %p, m_EnvMapMatrix at %p\n", instanceUITextMeshProUGUI, m_EnvMapMatrix_field, m_EnvMapMatrix);

		if (!m_EnvMapMatrix) return false;

		auto m_EnvMapMatrix_klass = reinterpret_cast<Il2CppClassHead*>(il2cpp_symbols::get_class_from_instance(m_EnvMapMatrix));
		printf("m_EnvMapMatrix class: %s::%s\n", m_EnvMapMatrix_klass->namespaze, m_EnvMapMatrix_klass->name);

		auto Matrix4x4_value = il2cpp_symbols::read_field(m_EnvMapMatrix, Matrix4x4_value_field);
		if (!Matrix4x4_value) return false;

		// printf("m_EnvMapMatrix(%p) - m32: %p\n", m_EnvMapMatrix, Matrix4x4_value);

		return true;*/
	}

	void* (*TMP_FontAsset_CreateFontAsset)(void* font);
	void (*TMP_Text_set_font)(void* _this, void* fontAsset);
	void* (*TMP_Text_get_font)(void* _this);
	// void* lastUpdateFontPtr = nullptr;
	std::unordered_set<void*> updatedFontPtrs{};

	HOOK_ORIG_TYPE UITextMeshProUGUI_Awake_orig;
	void UITextMeshProUGUI_Awake_hook(void* _this) {
		static auto get_Text = reinterpret_cast<Il2CppString * (*)(void*)>(
			il2cpp_symbols::get_method_pointer(
				"PRISM.Legacy.dll", "ENTERPRISE.UI",
				"UITextMeshProUGUI", "get_text", 0
			)
			);
		static auto set_Text = reinterpret_cast<void (*)(void*, Il2CppString*)>(
			il2cpp_symbols::get_method_pointer(
				"PRISM.Legacy.dll", "ENTERPRISE.UI",
				"UITextMeshProUGUI", "set_text", 1
			)
			);

		auto origText = get_Text(_this);
		if (origText) {
			// wprintf(L"UITextMeshProUGUI_Awake: %ls\n", origText->start_char);
			if (!get_NeedsLocalization_func(_this)) {
				std::string newTrans("");
				if (SCLocal::getGameUnlocalTrans(std::wstring(origText->start_char), &newTrans)) {
					set_Text(_this, il2cpp_string_new(newTrans.c_str()));
				}
			}
			else {
				// set_Text(_this, il2cpp_symbols::NewWStr(std::format(L"(接口l){}", std::wstring(origText->start_char))));
			}
		}

		static auto set_sourceFontFile = reinterpret_cast<void (*)(void*, void* font)>(
			il2cpp_symbols::get_method_pointer("Unity.TextMeshPro.dll", "TMPro",
				"TMP_FontAsset", "set_sourceFontFile", 1)
			);
		static auto UpdateFontAssetData = reinterpret_cast<void (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Unity.TextMeshPro.dll", "TMPro",
				"TMP_FontAsset", "UpdateFontAssetData", 0)
			);
		static auto set_fontSize = reinterpret_cast<void (*)(void*, float)>(
			il2cpp_symbols::get_method_pointer("Unity.TextMeshPro.dll", "TMPro",
				"TMP_Text", "set_fontSize", 1)
			);
		static auto get_fontSize = reinterpret_cast<float (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Unity.TextMeshPro.dll", "TMPro",
				"TMP_Text", "get_fontSize", 0)
			);

		auto replaceFont = getReplaceFont();
		if (replaceFont) {
			auto origFont = TMP_Text_get_font(_this);
			set_sourceFontFile(origFont, replaceFont);
			if (!updatedFontPtrs.contains(origFont)) {
				updatedFontPtrs.emplace(origFont);
				UpdateFontAssetData(origFont);
			}
			/*
			if (origFont != lastUpdateFontPtr) {
				UpdateFontAssetData(origFont);
				lastUpdateFontPtr = origFont;
			}*/
		}
		set_fontSize(_this, get_fontSize(_this) + g_font_size_offset);
		HOOK_CAST_CALL(void, UITextMeshProUGUI_Awake)(_this);
	}

	HOOK_ORIG_TYPE ScenarioManager_Init_orig;
	void* ScenarioManager_Init_hook(void* retstr, void* _this, Il2CppString* scrName) {
		// printf("ScenarioManager_Init: %ls\n%ls\n\n", scrName->start_char, environment_get_stacktrace()->start_char);
		return HOOK_CAST_CALL(void*, ScenarioManager_Init)(retstr, _this, scrName);
	}

	void* DataFile_GetBytes_hook(Il2CppString* path) {
		std::wstring pathStr(path->start_char);
		std::wstring_view pathStrView(pathStr);
		//wprintf(L"DataFile_GetBytes: %ls\n", pathStr.c_str());


		std::filesystem::path localFileName;
		if (SCLocal::getLocalFileName(pathStr, &localFileName)) {
			return readFileAllBytes(localFileName);
		}

		auto ret = HOOK_CAST_CALL(void*, DataFile_GetBytes)(path);
		if (g_auto_dump_all_json) {
			if (pathStrView.ends_with(L".json")) {
				auto basePath = std::filesystem::path("dumps") / "autoDumpJson";
				std::filesystem::path fileName = basePath / SCLocal::getFilePathByName(pathStr, true, basePath);

				if (!std::filesystem::is_directory(basePath)) {
					std::filesystem::create_directories(basePath);
				}
				auto newStr = bytesToIl2cppString(ret);
				std::ofstream fileDump(fileName, std::ofstream::out);
				auto writeWstr = std::wstring(newStr->start_char);

				const std::wstring searchStr = L"\r";
				const std::wstring replaceStr = L"\\r";
				size_t pos = writeWstr.find(searchStr);
				while (pos != std::wstring::npos) {
					writeWstr.replace(pos, 1, replaceStr);
					pos = writeWstr.find(searchStr, pos + replaceStr.length());
				}

				fileDump << utility::conversions::to_utf8string(writeWstr).c_str();
				fileDump.close();
				printf("Auto dump: %ls\n", fileName.c_str());
			}
		}
		return ret;
	}

	bool isFirstTimeSetResolution = true;
	void SetResolution_hook(int width, int height, bool fullscreen) {
		// printf("SetResolution: %d, %d, %d, isFirstTimeSetResolution: %d\n", width, height, fullscreen, isFirstTimeSetResolution);
		if (isFirstTimeSetResolution) {
			isFirstTimeSetResolution = false;
			if ((g_start_resolution_w < 0) || (g_start_resolution_h < 0)) {
				g_start_resolution_w = width;
				g_start_resolution_h = height;
				g_start_resolution_fullScreen = fullscreen;
			}
			return HOOK_CAST_CALL(void, SetResolution)(g_start_resolution_w,
				g_start_resolution_h, g_start_resolution_fullScreen);
		}
		return;
		/*
		width = SCGUIData::screenW;
		height = SCGUIData::screenH;
		fullscreen = SCGUIData::screenFull;
		return HOOK_CAST_CALL(void, SetResolution)(width, height, fullscreen);
		*/
	}

	HOOK_ORIG_TYPE InvokeMoveNext_orig;
	void InvokeMoveNext_hook(void* enumerator, void* returnValueAddress) {
		MHotkey::start_hotkey(hotKey);
		return HOOK_CAST_CALL(void, InvokeMoveNext)(enumerator, returnValueAddress);
	}

	// Normal 3D Live
	HOOK_ORIG_TYPE DepthOfFieldClip_CreatePlayable_orig;
	void* DepthOfFieldClip_CreatePlayable_hook(void* retstr, void* _this, void* graph, void* go, void* mtd) {
		if (g_enable_free_camera) {
			static auto DepthOfFieldClip_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "PRISM", "DepthOfFieldClip");
			static auto DepthOfFieldClip_behaviour_field = il2cpp_class_get_field_from_name(DepthOfFieldClip_klass, "behaviour");

			static auto DepthOfFieldBehaviour_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "PRISM", "DepthOfFieldBehaviour");
			static auto DepthOfFieldBehaviour_focusDistance_field = il2cpp_class_get_field_from_name(DepthOfFieldBehaviour_klass, "focusDistance");
			static auto DepthOfFieldBehaviour_aperture_field = il2cpp_class_get_field_from_name(DepthOfFieldBehaviour_klass, "aperture");
			static auto DepthOfFieldBehaviour_focalLength_field = il2cpp_class_get_field_from_name(DepthOfFieldBehaviour_klass, "focalLength");
			auto depthOfFieldBehaviour = il2cpp_symbols::read_field(_this, DepthOfFieldClip_behaviour_field);
			/*
			auto focusDistance = il2cpp_symbols::read_field<float>(depthOfFieldBehaviour, DepthOfFieldBehaviour_focusDistance_field);
			auto aperture = il2cpp_symbols::read_field<float>(depthOfFieldBehaviour, DepthOfFieldBehaviour_aperture_field);
			auto focalLength = il2cpp_symbols::read_field<float>(depthOfFieldBehaviour, DepthOfFieldBehaviour_focalLength_field);
			*/

			// invalid values from game version v2.6.1 and crash at the original call; bypass temporarily
			// il2cpp_symbols::write_field(depthOfFieldBehaviour, DepthOfFieldBehaviour_focusDistance_field, 1000.0f);
			// il2cpp_symbols::write_field(depthOfFieldBehaviour, DepthOfFieldBehaviour_aperture_field, 32.0f);
			// il2cpp_symbols::write_field(depthOfFieldBehaviour, DepthOfFieldBehaviour_focalLength_field, 1.0f);

			// printf("DepthOfFieldClip_CreatePlayable, focusDistance: %f, aperture: %f, focalLength: %f\n", focusDistance, aperture, focalLength);
		}
		return HOOK_CAST_CALL(void*, DepthOfFieldClip_CreatePlayable)(retstr, _this, graph, go, mtd);
	}

	// obsolete hook removed
	// HDR Live
	//HOOK_ORIG_TYPE PostProcess_DepthOfFieldClip_CreatePlayable_orig;
	//void PostProcess_DepthOfFieldClip_CreatePlayable_hook(void* retstr, void* _this, void* graph, void* go, void* mtd) {

	//	if (g_enable_free_camera) {
	//		static auto DepthOfFieldClip_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "UnityEngine.Rendering.Universal.PostProcess", "DepthOfFieldClip");
	//		static auto DepthOfFieldClip_behaviour_field = il2cpp_class_get_field_from_name(DepthOfFieldClip_klass, "behaviour");

	//		static auto DepthOfFieldBehaviour_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "UnityEngine.Rendering.Universal.PostProcess", "DepthOfFieldBehaviour");
	//		static auto DepthOfFieldBehaviour_focusDistance_field = il2cpp_class_get_field_from_name(DepthOfFieldBehaviour_klass, "focusDistance");
	//		static auto DepthOfFieldBehaviour_aperture_field = il2cpp_class_get_field_from_name(DepthOfFieldBehaviour_klass, "aperture");
	//		static auto DepthOfFieldBehaviour_focalLength_field = il2cpp_class_get_field_from_name(DepthOfFieldBehaviour_klass, "focalLength");
	//		auto depthOfFieldBehaviour = il2cpp_symbols::read_field(_this, DepthOfFieldClip_behaviour_field);
	//		/*
	//		auto focusDistance = il2cpp_symbols::read_field<float>(depthOfFieldBehaviour, DepthOfFieldBehaviour_focusDistance_field);
	//		auto aperture = il2cpp_symbols::read_field<float>(depthOfFieldBehaviour, DepthOfFieldBehaviour_aperture_field);
	//		auto focalLength = il2cpp_symbols::read_field<float>(depthOfFieldBehaviour, DepthOfFieldBehaviour_focalLength_field);
	//		*/

	//		il2cpp_symbols::write_field(depthOfFieldBehaviour, DepthOfFieldBehaviour_focusDistance_field, 1000.0f);
	//		il2cpp_symbols::write_field(depthOfFieldBehaviour, DepthOfFieldBehaviour_aperture_field, 32.0f);
	//		il2cpp_symbols::write_field(depthOfFieldBehaviour, DepthOfFieldBehaviour_focalLength_field, 1.0f);

	//		// printf("DepthOfFieldClip_CreatePlayable, focusDistance: %f, aperture: %f, focalLength: %f\n", focusDistance, aperture, focalLength);
	//	}

	//	HOOK_CAST_CALL(void, PostProcess_DepthOfFieldClip_CreatePlayable)(retstr, _this, graph, go, mtd);
	//}

	// 已过�?
	HOOK_ORIG_TYPE Live_SetEnableDepthOfField_orig;
	void Live_SetEnableDepthOfField_hook(void* _this, bool isEnable) {
		if (g_enable_free_camera) {
			isEnable = false;
		}
		return HOOK_CAST_CALL(void, Live_SetEnableDepthOfField)(_this, isEnable);
	}

	// 未hook
	HOOK_ORIG_TYPE Live_Update_orig;
	void Live_Update_hook(void* _this) {
		HOOK_CAST_CALL(void, Live_Update)(_this);
		if (g_enable_free_camera) {
			// Live_SetEnableDepthOfField_hook(_this, false);
		}
	}

	// [PATCH] __OBSOLETE_HOOK__ guard removed - this block declares the globals
	// (confirmationingModel / cacheDressMap / cacheHairMap / cacheAccessoryMap) that the
	// costume-unlock code further below needs.
	bool isCancelTryOn = false;
	HOOK_ORIG_TYPE LiveCostumeChangeView_setTryOnMode_orig;
	void LiveCostumeChangeView_setTryOnMode_hook(void* _this, void* idol, bool isTryOn) {
		if (!isTryOn) isCancelTryOn = true;
		HOOK_CAST_CALL(void, LiveCostumeChangeView_setTryOnMode)(_this, idol, isTryOn);
		isCancelTryOn = false;
	}

	HOOK_ORIG_TYPE LiveCostumeChangeView_setIdolCostume_orig;
	void LiveCostumeChangeView_setIdolCostume_hook(void* _this, void* idol, int category, int costumeId) {
		if (g_allow_use_tryon_costume) {
			static auto iidol_klass = il2cpp_symbols::get_class_from_instance(idol);
			static auto get_CharacterId_mtd = il2cpp_class_get_method_from_name(iidol_klass, "get_CharacterId", 0);
			if (get_CharacterId_mtd) {
				const auto idolId = reinterpret_cast<int (*)(void*)>(get_CharacterId_mtd->methodPointer)(idol);
				printf("LiveCostumeChangeView_setIdolCostume idol: %d, category: %d, costumeId: %d\n", idolId, category, costumeId);
			}
			if (isCancelTryOn) return;
		}

		return HOOK_CAST_CALL(void, LiveCostumeChangeView_setIdolCostume)(_this, idol, category, costumeId);
	}

	void* (*LiveCostumeChangeModel_get_Idol)(void*);

#define replaceResourceId(curr) \
	const auto idol = LiveCostumeChangeModel_get_Idol(_this);\
	static auto iidol_klass = il2cpp_symbols::get_class_from_instance(idol);\
	static auto get_CharacterId_mtd = il2cpp_class_get_method_from_name(iidol_klass, "get_CharacterId", 0);\
	const auto idolId = reinterpret_cast<int (*)(void*)>(get_CharacterId_mtd->methodPointer)(idol);\
	const auto resId = il2cpp_symbols::read_field<int>(ret, resourceId_field);\
	printf(#curr"_orig idol: %d, dressId: %d, ResId: %d, this at %p\n", idolId, id, resId, _this);\
	\
	int replaceDressId = baseId + idolId * 1000;\
	\
	auto replaceResId = id == replaceDressId ? baseResId : il2cpp_symbols::read_field<int>(ret, resourceId_field);\
	auto newRet = HOOK_CAST_CALL(void*, curr)(_this, replaceDressId);\
	if (!newRet) {\
		printf("ReplaceId: %d not found. try++\n", replaceDressId);\
		replaceDressId++;\
		newRet = HOOK_CAST_CALL(void*, curr)(_this, replaceDressId);\
		if (!newRet){\
			printf("replaceId: %d not found. Replace failed.\n", replaceDressId);\
			return ret;\
		}\
		replaceResId = id == replaceDressId ? baseResId : il2cpp_symbols::read_field<int>(ret, resourceId_field);\
	}\
	il2cpp_symbols::write_field(newRet, resourceId_field, replaceResId)


	HOOK_ORIG_TYPE LiveCostumeChangeModel_GetDress_orig;
	void* LiveCostumeChangeModel_GetDress_hook(void* _this, int id) {  // 替换服装 ResID
		auto ret = HOOK_CAST_CALL(void*, LiveCostumeChangeModel_GetDress)(_this, id);
		if (!g_unlock_all_dress) return ret;
		if (!ret) {
			printf("LiveCostumeChangeModel_GetDress returns NULL ResId: %d, this at %p\n", id, _this);
			return ret;
		}
		static auto ret_klass = il2cpp_symbols::get_class_from_instance(ret);
		static auto resourceId_field = il2cpp_class_get_field_from_name(ret_klass, "resourceId_");

		const auto baseId = 100001;
		const auto baseResId = 1;
		replaceResourceId(LiveCostumeChangeModel_GetDress);
		return newRet;
	}

	HOOK_ORIG_TYPE LiveCostumeChangeModel_GetAccessory_orig;
	void* LiveCostumeChangeModel_GetAccessory_hook(void* _this, int id) {  // 替换饰品 ResID
		auto ret = HOOK_CAST_CALL(void*, LiveCostumeChangeModel_GetAccessory)(_this, id);
		if (!(g_unlock_all_dress && g_unlock_all_headwear)) return ret;
		if (!ret) {
			printf("LiveCostumeChangeModel_GetAccessory returns NULL ResId: %d, this at %p\n", id, _this);
			return ret;
		}
		static auto ret_klass = il2cpp_symbols::get_class_from_instance(ret);
		static auto resourceId_field = il2cpp_class_get_field_from_name(ret_klass, "resourceId_");
		static auto accessoryType_field = il2cpp_class_get_field_from_name(ret_klass, "accessoryType_");

		const auto accessoryType = il2cpp_symbols::read_field<int>(ret, accessoryType_field);
		printf("accessoryType: %d\n", accessoryType);
		int baseId;
		int baseResId;
		switch (accessoryType) {
		case 0x1: {  // Glasses
			baseId = 800006;
			baseResId = 1103400;
		}; break;
		case 0x2: {  // Earrings
			baseId = 800001;
			baseResId = 2101300;
		}; break;
		case 0x3: {  // Makeup
			baseId = 800009;
			baseResId = 9100103;
		}; break;
		default: return ret;
		}

		replaceResourceId(LiveCostumeChangeModel_GetAccessory);
		// LiveCostumeChangeModel_GetAccessory_hook idol : 15, dressId : 815004, ResId : 1103200, this at 0000021E62ADDD80
		return newRet;
	}

	HOOK_ORIG_TYPE LiveCostumeChangeModel_GetHairstyle_orig;
	void* LiveCostumeChangeModel_GetHairstyle_hook(void* _this, int id) {  // 替换头发 ResID
		auto ret = HOOK_CAST_CALL(void*, LiveCostumeChangeModel_GetHairstyle)(_this, id);
		if (!(g_unlock_all_dress && g_unlock_all_headwear)) return ret;
		if (!ret) {
			printf("LiveCostumeChangeModel_GetHairstyle returns NULL ResId: %d, this at %p\n", id, _this);
			return ret;
		}
		static auto ret_klass = il2cpp_symbols::get_class_from_instance(ret);
		static auto resourceId_field = il2cpp_class_get_field_from_name(ret_klass, "resourceId_");

		const auto baseId = 600001;
		const auto baseResId = 1;
		replaceResourceId(LiveCostumeChangeModel_GetHairstyle);

		static auto accessoryResourceIdList_field = il2cpp_class_get_field_from_name(ret_klass, "accessoryResourceIdList_");
		const auto replaceaccessoryResourceIdList = il2cpp_symbols::read_field(ret, accessoryResourceIdList_field);
		if (id == replaceDressId) {
			static auto RepeatedField_klass = il2cpp_symbols::get_class_from_instance(replaceaccessoryResourceIdList);
			static auto RepeatedField_Add_mtd = il2cpp_class_get_method_from_name(RepeatedField_klass, "Add", 1);
			static auto RepeatedField_Add = reinterpret_cast<void (*)(void*, int, void* mtd)>(RepeatedField_Add_mtd->methodPointer);
			static auto RepeatedField_ctor_mtd = il2cpp_class_get_method_from_name(RepeatedField_klass, ".ctor", 0);
			static auto RepeatedField_ctor = reinterpret_cast<void (*)(void*, void* mtd)>(RepeatedField_ctor_mtd->methodPointer);

			auto newRepeatedField = il2cpp_object_new(RepeatedField_klass);
			RepeatedField_ctor(newRepeatedField, RepeatedField_ctor_mtd);
			RepeatedField_Add(newRepeatedField, 0, RepeatedField_ctor_mtd);
			RepeatedField_Add(newRepeatedField, 0, RepeatedField_ctor_mtd);
			il2cpp_symbols::write_field(newRet, accessoryResourceIdList_field, newRepeatedField);
		}
		else {
			il2cpp_symbols::write_field(newRet, accessoryResourceIdList_field, replaceaccessoryResourceIdList);
		}

		return newRet;
	}

	bool confirmationingModel = false;
	std::map<int, void*> cacheDressMap{};
	std::map<int, void*> cacheHairMap{};
	std::map<int, void*> cacheAccessoryMap{};

	HOOK_ORIG_TYPE LiveCostumeChangeModel_ctor_orig;
	void LiveCostumeChangeModel_ctor_hook(void* _this, void* reply, void* idol, int costumeType, bool forceDressOrdered) {  // 添加服装�?dressDic
		/*
		static auto iidol_klass = il2cpp_symbols::get_class_from_instance(idol);
		static auto get_CharacterId_mtd = il2cpp_class_get_method_from_name(iidol_klass, "get_CharacterId", 0);
		if (get_CharacterId_mtd) {
			const auto idolId = reinterpret_cast<int (*)(void*)>(get_CharacterId_mtd->methodPointer)(idol);
			printf("LiveCostumeChangeModel_ctor idolId: %d, costumeType: %d\n", idolId, costumeType);
		}
		*/
		HOOK_CAST_CALL(void, LiveCostumeChangeModel_ctor)(_this, reply, idol, costumeType, forceDressOrdered);

		if (g_unlock_all_dress && (costumeType == 1)) {
			static auto LiveCostumeChangeModel_klass = il2cpp_symbols::get_class("PRISM.Adapters.dll", "PRISM.Adapters", "LiveCostumeChangeModel");
			static auto dressDic_field = il2cpp_class_get_field_from_name(LiveCostumeChangeModel_klass, "dressDic");
			static auto hairstyleDic_field = il2cpp_class_get_field_from_name(LiveCostumeChangeModel_klass, "hairstyleDic");
			static auto accessoryDic_field = il2cpp_class_get_field_from_name(LiveCostumeChangeModel_klass, "accessoryDic");

			auto dressDicInstance = il2cpp_field_get_value_object(dressDic_field, _this);
			// auto hairstyleDicInstance = il2cpp_field_get_value_object(hairstyleDic_field, _this);
			// auto accessoryDicInstance = il2cpp_field_get_value_object(accessoryDic_field, _this);

			auto dressDic = Utils::CSDictEditor<int>(dressDicInstance, "System.Collections.Generic.Dictionary`2[System.Int32, PRISM.Module.Networking.ICostumeStatus]");
			// auto hairstyleDic = Utils::CSDictEditor<int>(hairstyleDicInstance, "System.Collections.Generic.Dictionary`2[System.Int32, PRISM.Module.Networking.IHairstyleStatus]");
			// auto accessoryDic = Utils::CSDictEditor<int>(accessoryDicInstance, "System.Collections.Generic.Dictionary`2[System.Int32, PRISM.Module.Networking.IAccessoryStatus]");

			const auto addToDic = [](std::map<int, void*>& cacheMap, Utils::CSDictEditor<int>& dict) {
				for (auto& i : cacheMap) {
					const auto currId = i.first;
					if (!dict.ContainsKey(currId)) {
						auto& costumeStat = i.second;
						// printf("add: %p\n", costumeStat);
						dict.Add(currId, costumeStat);
					}
				}};

			addToDic(cacheDressMap, dressDic);
			// addToDic(cacheHairMap, hairstyleDic);  // TODO PRISM.ResourceManagement.ResourceLoader._throwMissingKeyException
			// addToDic(cacheAccessoryMap, accessoryDic);  // TODO PRISM.ResourceManagement.ResourceLoader._throwMissingKeyException
		}
	}
	// [PATCH] #endif removed (matching the #ifdef __OBSOLETE_HOOK__ that was deleted above)


	// [DIAG] v32 - solo index mapping experiment.  The ctor gets the index of
	// the selected character in the *pre-sort* lineup, but the vocal stem /
	// post-load lineup may use another order.  Log the candidate orders and
	// optionally write the mapped index back into the LiveMVStartData field.
	void* g_liveViewManager = nullptr;
	Il2CppReflectionType* g_liveMusicSelectionType = nullptr;
	Il2CppReflectionType* g_liveMvConfirmType = nullptr;
	void* g_liveMvConfirmParam = nullptr;
	void* g_liveMvConfirmParamHandle = nullptr;

	namespace SoloUnlock {
		int ReadSongIdFromMvStage(void* mvStage);
		std::string ReadMvSceneFromMvStage(void* mvStage);
		void DumpSongPartsForSong(int songId);
		void ApplySoloIndexMap(void* _this, void* onStageIdols, int origIndex, int charaId, int songId);
		void RememberStartData(void* data, int origIndex, int charaId, int songId);
		void RemapAtPreLoad(void* data, void* onStageIdols);
	}

		int g_lastSoloVocalMode = -1;
		int g_lastSoloVocalIndex = -1;
		int g_lastSoloPostIndex = -1;
		// [v77] character id at each slot of the sorted on-stage lineup, so a
		// cut-scene SetLipSync(soloIndex) can be resolved back to a character and
		// then to the lip table that the MV already loaded for it.
		std::vector<int> g_lastPostIds;
		// [v82] scene alias of the running MV ("118_Summer") and the idol name token
		// learned from the game's own lip table names ("Summer/summer_fuyuko").
		std::string g_lastMvSceneName;
		std::unordered_map<int, std::string> g_lipTokenByChara;
		// [v100] only tokens parsed out of a cut-scene name ("...18fuyuko...")
		// are written back to lip-idols.txt.  MV table names are learned in
		// memory only: writing them used to overwrite the hand-maintained
		// cache with slot-based garbage (4=kiriko 5=mamimi 6=sakuya 7=yuika),
		// after which every lookup for 18=fuyuko missed and the soloist lost
		// her lips entirely.
		std::set<std::pair<int, std::string>> g_lipTokenAuthoritative;
		bool g_lipTokensLoaded = false;
		int g_autoLiveModeOverride = -1;
		int g_autoLiveSoloIndexOverride = -999;
		int g_randomMvStartSong = 0, g_randomMvStartMode = 0;
		std::atomic_bool g_randomMvForceAutoCamera{false};
		ULONGLONG g_randomMvStartUntil = 0;
	int g_lastSoloIsSortIdols = 0;
	int g_soloPositionLogCalls = 0;

	void ModifyOnStageIdols(void* onStageIdols) {
		FILE* soloLog = nullptr;
		__try {
			auto idolsLength = il2cpp_array_length(onStageIdols);
			if (g_soloPositionLogCalls++ < 100) {
				soloLog = fopen("solo-unlock.txt", "a");
				if (soloLog) {
					fprintf(soloLog, "[v31] lineup mode=%d soloIndex=%d sortIdols=%d positions=[",
						g_lastSoloVocalMode, g_lastSoloVocalIndex, g_lastSoloIsSortIdols);
					for (int i = 0; i < idolsLength && i < 32; ++i) {
						auto idol = (managed::UnitIdol*)il2cpp_symbols::array_get_value(onStageIdols, i);
						fprintf(soloLog, "%s%d:%d", i ? "," : "", i,
							idol ? UnitIdol::GetCharaId(idol) : -1);
					}
					fprintf(soloLog, "]\n");
					fclose(soloLog);
					soloLog = nullptr;
				}
			}
			if (g_save_and_replace_costume_changes) {
				for (int i = 0; i < idolsLength; i++) {
					auto item = (managed::UnitIdol*)il2cpp_symbols::array_get_value(onStageIdols, i);
					auto it = savedCostumes.find(UnitIdol::GetCharaId(item));
					if (it != savedCostumes.end()) {
						it->second.ApplyTo(item, true);
						std::cout << "CharaId " << it->first << " has been modified." << std::endl;
					}
				}
			}
			if (g_overrie_mv_unit_idols) {
				auto loopMax = idolsLength;
				if (idolsLength > overridenMvUnitIdols_length) {
					printf("[WARNING]: `onStageIdols.Length` = %d, greater than expected `overridenMvUnitIdols_length`.\n", idolsLength);
					loopMax = overridenMvUnitIdols_length;
				}
				for (int i = 0; i < loopMax; ++i) {
					if (!overridenMvUnitIdols[i].IsEmpty()) {
						auto item = (managed::UnitIdol*)il2cpp_symbols::array_get_value(onStageIdols, i);
						overridenMvUnitIdols[i].ApplyTo(item, true);
						printf("MV unit idol [%d] is overriden.\n", i);
					}
				}
			}
		}
		__except (seh_filter(GetExceptionInformation())) {
			if (soloLog) fclose(soloLog);
			printf("SEH exception detected in `ModifyOnStageIdols`.\n");
		}
	}

	HOOK_ORIG_TYPE LiveMVStartData_ctor_orig;
	void LiveMVStartData_ctor_hook(void* _this, void* mvStage, void* sceneName, void* onStageIdols, void* cameraworkConfig, int vocalSeparatedMode, int vocalSeparatedSoloIndex, int renderingDynamicRange, int soundEffectMode, bool isSortIdols) {
		// [DIAG] v31 - scalar-only logging; do not inspect managed arguments here.
		g_lastSoloVocalMode = vocalSeparatedMode;
		g_lastSoloVocalIndex = vocalSeparatedSoloIndex;
		g_lastSoloIsSortIdols = isSortIdols ? 1 : 0;

		int selectedCharaId = -1;
		int mvSongId = -1;
		std::string mvScene;
		void* effectiveCameraworkConfig = cameraworkConfig;
		try { mvSongId = SoloUnlock::ReadSongIdFromMvStage(mvStage); } catch (...) {}
		try { mvScene = SoloUnlock::ReadMvSceneFromMvStage(mvStage); } catch (...) {}
		const bool randomStart = g_randomMvStartSong > 0 && mvSongId == g_randomMvStartSong &&
			GetTickCount64() <= g_randomMvStartUntil;
		if (randomStart) {
			const char* configClass = cameraworkConfig ? RunwayDump::ClassNameOf(cameraworkConfig) : nullptr;
			void* cameraPatterns = cameraworkConfig
				? RunwayDump::ReadPtr(cameraworkConfig, "<Patterns>k__BackingField") : nullptr;
			const int patternCount = cameraPatterns ? RunwayDump::ArrayLength(cameraPatterns) : 0;
			if (FILE* cameraLog = fopen("solo-unlock.txt", "a")) {
				fprintf(cameraLog, "[mv-random] MV start camera config song=%d class=%s ptr=%p\n",
					mvSongId, configClass ? configClass : "(null)", cameraworkConfig);
				fprintf(cameraLog, "[mv-random] camera patterns ptr=%p count=%d\n", cameraPatterns, patternCount);
				for (int i = 0; i < patternCount && i < 64; ++i) {
					const auto entry = RunwayDump::ArrayElem(cameraPatterns, i, 8);
					const int mode = *reinterpret_cast<const int*>(entry);
					const int value = *reinterpret_cast<const int*>(entry + 4);
					fprintf(cameraLog, "[mv-random] camera pattern[%d] mode=%d value=%d\n", i, mode, value);
				}
				fclose(cameraLog);
			}
			// NEO and several other MVs use the legacy CameraworkManager path. Its
			// requested mode is stored in CameraworkLoadConfig.Patterns, not on the
			// manager itself. Clone both objects so random playback cannot mutate the
			// song's shared/default camera settings.
			if (cameraworkConfig && cameraPatterns && patternCount > 0 && patternCount <= 64) {
				const auto gameAssembly = GetModuleHandleW(L"GameAssembly.dll");
				using GetElementClass = void* (*)(void*);
				auto getElementClass = gameAssembly
					? reinterpret_cast<GetElementClass>(GetProcAddress(gameAssembly, "il2cpp_class_get_element_class"))
					: nullptr;
				const auto* objectClone = il2cpp_class_get_method_from_name(
					il2cpp_class_from_name(il2cpp_get_corlib(), "System", "Object"), "MemberwiseClone", 0);
				auto* configClass = RunwayDump::ClassOf(cameraworkConfig);
				auto* patternsField = configClass
					? il2cpp_symbols_logged::il2cpp_class_get_field_from_name(configClass, "<Patterns>k__BackingField")
					: nullptr;
				void* elementClass = getElementClass ? getElementClass(RunwayDump::ClassOf(cameraPatterns)) : nullptr;
				void* patternsCopy = elementClass ? il2cpp_array_new(elementClass, patternCount) : nullptr;
				void* configCopy = objectClone && objectClone->methodPointer
					? objectClone->Invoke<Il2CppObject*>(static_cast<Il2CppObject*>(cameraworkConfig), {}) : nullptr;
				if (patternsCopy && configCopy && patternsField) {
					std::memcpy(reinterpret_cast<void*>(RunwayDump::ArrayElem(patternsCopy, 0, 8)),
						reinterpret_cast<const void*>(RunwayDump::ArrayElem(cameraPatterns, 0, 8)),
						static_cast<size_t>(patternCount) * 8);
					for (int i = 0; i < patternCount; ++i) {
						const auto entry = RunwayDump::ArrayElem(patternsCopy, i, 8);
						const int previousMode = *reinterpret_cast<const int*>(entry);
						*reinterpret_cast<int*>(entry) = 0; // PRISM.CameraworkMode.Normal
						if (FILE* cameraLog = fopen("solo-unlock.txt", "a")) {
							fprintf(cameraLog, "[mv-random] camera pattern[%d] mode %d -> %d (value=%d)\n",
								i, previousMode, *reinterpret_cast<const int*>(entry), *reinterpret_cast<const int*>(entry + 4));
							fclose(cameraLog);
						}
					}
					il2cpp_field_set_value_object(configCopy, patternsField, patternsCopy);
					effectiveCameraworkConfig = configCopy;
					if (FILE* cameraLog = fopen("solo-unlock.txt", "a")) {
						fprintf(cameraLog, "[mv-random] cloned camera config %p -> %p patterns %p -> %p count=%d\n",
							cameraworkConfig, configCopy, cameraPatterns, patternsCopy, patternCount);
						fclose(cameraLog);
					}
				}
				else if (FILE* cameraLog = fopen("solo-unlock.txt", "a")) {
					fprintf(cameraLog, "[mv-random] camera config clone unavailable field=%p element=%p copy=%p objectClone=%p\n",
						patternsField, elementClass, patternsCopy,
						reinterpret_cast<void*>(objectClone ? objectClone->methodPointer : 0));
					fclose(cameraLog);
				}
			}
			g_randomMvStartSong = 0;
			vocalSeparatedMode = g_lastSoloVocalMode = g_randomMvStartMode;
			vocalSeparatedSoloIndex = g_lastSoloVocalIndex = 0;
		}
		if (!mvScene.empty()) g_lastMvSceneName = mvScene;   // [v82] for the solo lip table name
		try {
			auto idolsLength = onStageIdols ? il2cpp_array_length(onStageIdols) : 0;
			if (onStageIdols && vocalSeparatedSoloIndex >= 0 && (uint32_t)vocalSeparatedSoloIndex < idolsLength) {
				auto idol = (managed::UnitIdol*)il2cpp_symbols::array_get_value(onStageIdols, vocalSeparatedSoloIndex);
				if (idol) selectedCharaId = UnitIdol::GetCharaId(idol);
			}
		} catch (...) {}
		try { SoloUnlock::DumpSongPartsForSong(mvSongId); } catch (...) {}
		try { SoloUnlock::RememberStartData(_this, vocalSeparatedSoloIndex, selectedCharaId, mvSongId); } catch (...) {}

		static int soloStartDataLogs = 0;
		if (soloStartDataLogs++ < 100) {
			FILE* f = fopen("solo-unlock.txt", "a");
			if (f) {
				fprintf(f, "[v31] LiveMVStartData mode=%d soloIndex=%d sortIdols=%d mvStage=%p sceneName=%p onStageIdols=%p camerawork=%p\n",
					vocalSeparatedMode, vocalSeparatedSoloIndex, isSortIdols ? 1 : 0,
					mvStage, sceneName, onStageIdols, cameraworkConfig);
				fprintf(f, "[v32] start song=%d scene=\"%s\" mode=%d soloIndex=%d chara=%d\n",
					mvSongId, mvScene.c_str(), vocalSeparatedMode, vocalSeparatedSoloIndex, selectedCharaId);
				fclose(f);
			}
		}
		if (g_override_isVocalSeparatedOn) {
			vocalSeparatedMode = 1;
		}
		if (!randomStart && g_autoLiveModeOverride >= 0) {
			vocalSeparatedMode = g_autoLiveModeOverride;
		}
		if (!randomStart && g_autoLiveSoloIndexOverride >= -1) {
			vocalSeparatedSoloIndex = g_autoLiveSoloIndexOverride;
		}
		HOOK_CAST_CALL(void*, LiveMVStartData_ctor)(_this, mvStage, sceneName, onStageIdols, effectiveCameraworkConfig, vocalSeparatedMode, vocalSeparatedSoloIndex, renderingDynamicRange, soundEffectMode, isSortIdols);
		if (selectedCharaId >= 0) {
			try { SoloUnlock::ApplySoloIndexMap(_this, onStageIdols, vocalSeparatedSoloIndex, selectedCharaId, mvSongId); } catch (...) {}
		}
	}

	void* GetLiveStartDataOnStageIdols(Il2CppObject* data) {
		if (data == nullptr) return nullptr;
		auto method_get_OnStageIdols = il2cpp_symbols_logged::get_method(
			il2cpp_object_get_class(data), "get_OnStageIdols", 0
		);
		return method_get_OnStageIdols->Invoke(data, {});
	}
	Il2CppObject* CreateRunwayMotionInstanceOrDefault(int id) {
		if (id <= 0) return nullptr;

		// IAdapterLocator locator = IAdapterLocator.Instance;
		static auto method_IAdapterLocator_get_Instance = il2cpp_symbols_logged::get_method(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"IAdapterLocator", "get_Instance", 0);
		auto locator = method_IAdapterLocator_get_Instance->Invoke<Il2CppObject*>(nullptr, {});
		auto locatorType = il2cpp_symbols::get_class_from_instance(locator);

		// MasterData masterData = locator.MasterData;
		auto method_locatorType_get_MasterData = il2cpp_class_get_method_from_name(
			locatorType, "get_MasterData", 0);
		auto masterData = method_locatorType_get_MasterData
			->Invoke<Il2CppObject*>(locator, {});

		// SortedMasterTable<int, MstRunwayMotion> runwayMotions = masterData.RunwayMotions;
		static auto klass_MasterData = il2cpp_symbols_logged::get_class(
			"PRISM.Definitions.dll", "PRISM.Definitions", "MasterData");
		static auto field_MasterData_RunwayMotions =
			il2cpp_symbols_logged::il2cpp_class_get_field_from_name(
				klass_MasterData, "RunwayMotions");
		auto runwayMotions = il2cpp_symbols::read_field<Il2CppObject*>(
			masterData, field_MasterData_RunwayMotions);

		// var motion = runwayMotions.GetValueOrDefault(id);
		// if (motion is null) { Console.WriteLine(...); }
		// return motion;
		auto method_runwayMotions_GetValueOrDefault =
			il2cpp_class_get_method_from_name(il2cpp_symbols::get_class_from_instance(
				runwayMotions), "GetValueOrDefault", 1);
		auto motion = method_runwayMotions_GetValueOrDefault
			->Invoke<Il2CppObject*>(runwayMotions, { (Il2CppObject*)&id }
			);
		if (!motion) {
			printf("[Error] Failed to resolve motion id '%d' from MasterData.", id);
		}
		return motion;
	}

	void OverrideRunwayStartData(
		Il2CppObject* runwayEventStartData, int position, int walkingId, int poseId
	) {
		// RunwayEventMotionConfig config = runwayEventStartData.MotionConfig;
		static auto method_RunwayEventStartData_get_MotionConfig = il2cpp_symbols_logged::get_method(
			"PRISM.Legacy.dll", "PRISM.RunwayEvent",
			"RunwayEventStartData", "get_MotionConfig", 0);
		auto config = method_RunwayEventStartData_get_MotionConfig
			->Invoke<Il2CppObject*>(runwayEventStartData, {});

		// IReadOnlyList<RunwayEventMotion> motions = config.Motions;
		static auto method_RunwayEventMotionConfig_get_Motions = il2cpp_symbols_logged::get_method(
			"PRISM.Legacy.dll", "PRISM.RunwayEvent",
			"RunwayEventMotionConfig", "get_Motions", 0);
		auto motions = method_RunwayEventMotionConfig_get_Motions
			->Invoke<Il2CppObject*>(config, {});

		// MstRunwayMotion walking = ::CreateRunwayMotionInstanceOrDefault(walkingId);
		auto walking = CreateRunwayMotionInstanceOrDefault(walkingId);
		// if (!walking.IsWalkingPattern) {
		//     Console.WriteLine(...);
		//     walking = null;
		// }
		static auto method_MstRunwayMotion_get_IsWalkingPattern =
			il2cpp_symbols_logged::get_method(
				"PRISM.Definitions.dll", "PRISM.Definitions",
				"MstRunwayMotion", "get_IsWalkingPattern", 0);
		auto isWalkingPattern = method_MstRunwayMotion_get_IsWalkingPattern
			->Invoke((Il2CppObject*)walking, {})
			->unbox_value<bool>();
		if (!isWalkingPattern) {
			std::cout << "[OverrideRunwayStartData] Motion id '" << walkingId << "' isn't a walking. Keeping unchanged." << std::endl;
			walking = nullptr;
		}

		// MstRunwayMotion pose = ::CreateRunwayMotionInstanceOrDefault(poseId);
		auto pose = CreateRunwayMotionInstanceOrDefault(poseId);
		// if (!pose.IsPose) {
		//     Console.WriteLine(...);
		//     pose = null;
		// }
		static auto method_MstRunwayMotion_get_IsPose =
			il2cpp_symbols_logged::get_method(
				"PRISM.Definitions.dll", "PRISM.Definitions",
				"MstRunwayMotion", "get_IsPose", 0);
		auto isPose = method_MstRunwayMotion_get_IsPose
			->Invoke((Il2CppObject*)pose, {})
			->unbox_value<bool>();
		if (!isPose) {
			std::cout << "[OverrideRunwayStartData] Motion id '" << walkingId << "' isn't a pose. Keeping unchanged." << std::endl;
			pose = nullptr;
		}

		// if (position < motions.Length) {
		//     var item = motions[position];
		//     if (walking != null) { item.WalkingMotion = walking; }
		//     if (pose != null) { item.PoseMotion = pose; }
		//     if (walking != null || pose != null) Console.WriteLine(...);
		// }
		if (position < il2cpp_array_length(motions)) {
			static auto method_RunwayEventMotion_set_WalkingMotion = il2cpp_symbols_logged::get_method(
				"PRISM.Legacy.dll", "PRISM.RunwayEvent", "RunwayEventMotion", "set_WalkingMotion", 1);
			static auto method_RunwayEventMotion_set_PoseMotionn = il2cpp_symbols_logged::get_method(
				"PRISM.Legacy.dll", "PRISM.RunwayEvent", "RunwayEventMotion", "set_PoseMotion", 1);

			auto item = (Il2CppObject*)il2cpp_symbols::array_get_value(motions, position);
			if (walking)
				method_RunwayEventMotion_set_WalkingMotion->InvokeAsVoid(item, { walking });
			if (pose)
				method_RunwayEventMotion_set_PoseMotionn->InvokeAsVoid(item, { pose });
			if (walking || pose) {
				std::cout << "[OverrideRunwayStartData] set position[" << position <<
					"] to walk '" << walkingId
					<< "', pose '" << poseId
					<< "'." << std::endl;
			}
		}
	}

	HOOK_ORIG_TYPE LiveStartDataExtensions_PreLoadAsync_orig;
	void* LiveStartDataExtensions_PreLoadAsync_hook(void* retstr, Il2CppObject* data, const MethodInfo* method) {
		RunwayDump::ForceSceneName(data);   // [TEST] v22 - env-driven scene override
		// Diagnostic reflection was dereferencing invalid value-type fields in focus-camera start data.
		// Skip the diagnostic; the game receives the original data below.
		try {   // [DIAG] v23 - arm the runway scene scan for runway runs
			auto cls = RunwayDump::ClassOf(data);
			const char* cn = cls ? il2cpp_class_get_name(cls) : nullptr;
			if (cn && strstr(cn, "Runway")) RunwaySceneScan::ArmSceneScan();
		}
		catch (...) {}
		auto onStageIdols = GetLiveStartDataOnStageIdols(data);
		if (onStageIdols != nullptr) {
			ModifyOnStageIdols(onStageIdols);
		}
		try { SoloUnlock::RemapAtPreLoad(data, onStageIdols); } catch (...) {}
		if (g_override_runway_motion) {
			for (int i = 0; i < overrideRunwayMotionData.size(); ++i) {
				OverrideRunwayStartData(data, i, overrideRunwayMotionData[i].WalkingMotionId, overrideRunwayMotionData[i].PoseMotionId);
			}
		}
		return HOOK_CAST_CALL(void*, LiveStartDataExtensions_PreLoadAsync)(retstr, data, method);
	}


	int getCharacterParamAliveCount(const std::string& objName) {
		int aliveCount = 0;
		for (auto& i : charaParam) {
			if (i.first.starts_with(objName)) {
				if (i.second.checkObjAlive()) {
					aliveCount++;
				}
			}
		}
		return aliveCount;
	}

	void AssembleCharacter_ApplyParam_hook(void* mdl, float height, float bust, float head, float arm, float hand) {
		if (g_enable_chara_param_edit) {
			static auto get_ObjectName = reinterpret_cast<Il2CppString * (*)(void*)>(
				il2cpp_symbols::get_method_pointer(
					"UnityEngine.CoreModule.dll", "UnityEngine",
					"Object", "GetName", 0
				)
				);
			const auto objNameIlStr = get_ObjectName(mdl);
			const std::string objName = objNameIlStr ? utility::conversions::to_utf8string(std::wstring(objNameIlStr->start_char)) : std::format("Unnamed Obj {:p}", mdl);
			std::string showObjName;
			if (objName.starts_with("m_ALL_")) {
				const auto nextFlagPos = objName.find_first_of(L'_', 6);
				if (nextFlagPos > 6) {
					showObjName = objName.substr(0, nextFlagPos);
				}
				else {
					showObjName = objName;
				}

				const auto objAliveCount = getCharacterParamAliveCount(showObjName);
				if (objAliveCount > 0) {
					showObjName = std::format("{} [{}]", showObjName, objAliveCount);
				}
				/*
				if (auto it = charaParam.find(showObjName); it != charaParam.end()) {
					if (it->second.checkObjAlive()) {
						showObjName = std::format("{} ({:p})", showObjName, mdl);
					}
				}*/
			}
			else {
				showObjName = objName;
			}
			if (auto it = charaParam.find(showObjName); it != charaParam.end()) {
				it->second.SetObjPtr(mdl);
				it->second.UpdateParam(&height, &bust, &head, &arm, &hand);
				return it->second.Apply();
			}
			else {
				charaParam.emplace(showObjName, CharaParam_t(height, bust, head, arm, hand, mdl));
			}
		}
		return HOOK_CAST_CALL(void, AssembleCharacter_ApplyParam)(mdl, height, bust, head, arm, hand);
	}

	HOOK_ORIG_TYPE MainThreadDispatcher_LateUpdate_orig;
	static bool g_saveAuditScanComplete = false;

	static std::string ToLowerAscii(std::string value) {
		for (char& c : value) {
			if (c >= 'A' && c <= 'Z') c = static_cast<char>(c - 'A' + 'a');
		}
		return value;
	}

	static bool IsSaveAuditType(const char* namespaze, const char* className) {
		std::string typeName;
		if (namespaze) typeName += namespaze;
		typeName += "::";
		if (className) typeName += className;
		typeName = ToLowerAscii(std::move(typeName));
		return typeName.find("sqlite") != std::string::npos
			|| typeName.find("database") != std::string::npos
			|| typeName.find("savedata") != std::string::npos
			|| typeName.find("userdata") != std::string::npos
			|| typeName.find("localdata") != std::string::npos
			|| typeName.find("masterdata") != std::string::npos
			|| typeName.find("emberbox") != std::string::npos;
	}

	static void DumpSaveAuditMethodSignatures() {
		std::ofstream output("save-audit-methods.txt", std::ios::trunc);
		if (!output.is_open()) {
			printf("[save-audit] Cannot create save-audit-methods.txt\n");
			return;
		}

		output << "SCSP save-path metadata scan\n"
			<< "Method/type signatures only; no arguments, object values, or save files are read.\n\n";

		size_t assemblyCount = 0;
		auto** assemblies = il2cpp_domain_get_assemblies(il2cpp_domain_get(), &assemblyCount);
		size_t matchedTypes = 0;
		size_t writtenMethods = 0;
		constexpr size_t maxTypes = 500;
		constexpr size_t maxMethods = 5000;

		for (size_t a = 0; assemblies && a < assemblyCount && matchedTypes < maxTypes && writtenMethods < maxMethods; ++a) {
			auto* image = il2cpp_assembly_get_image((void*)assemblies[a]);
			if (!image) continue;
			const size_t classCount = il2cpp_image_get_class_count(image);
			for (size_t i = 0; i < classCount && matchedTypes < maxTypes && writtenMethods < maxMethods; ++i) {
				auto* klass = il2cpp_image_get_class(image, i);
				if (!klass) continue;
				const char* namespaze = il2cpp_class_get_namespace((void*)klass);
				const char* className = il2cpp_class_get_name((void*)klass);
				if (!IsSaveAuditType(namespaze, className)) continue;

				++matchedTypes;
				output << "TYPE " << (namespaze ? namespaze : "") << "::"
					<< (className ? className : "?") << "\n";
				void* iter = nullptr;
				const MethodInfo* method = nullptr;
				while ((method = il2cpp_class_get_methods((void*)klass, &iter)) && writtenMethods < maxMethods) {
					output << "  " << debug::FormatMethodInfo(method) << "\n";
					++writtenMethods;
				}
				output << "\n";
			}
		}

		output << "SUMMARY assemblies=" << assemblyCount
			<< " matchedTypes=" << matchedTypes
			<< " methods=" << writtenMethods << "\n";
		output.close();
		printf("[save-audit] Wrote %zu type(s), %zu method signature(s) to save-audit-methods.txt\n",
			matchedTypes, writtenMethods);
	}

	// ============================================================================
	// [DIAG] v15 - PRISM view-connector / viewMapping diagnostics (read-only).
	// ErrorCode[8E0AC0DA] == CRC32("IRunwayUnitConfirmationConnector"): produced by
	// BootMenuScene._toErrorCode() when a view jump cannot be resolved. These hooks
	// only log state (viewMapping content, jump targets, connector lifetime,
	// exceptions); they never modify game data.
	// ============================================================================
	namespace ViewDiag {
		void* g_bootMenuScene = nullptr;

		std::string timestamp() {
			const auto ms = GetTickCount64();
			return "[" + std::to_string((unsigned long long)(ms / 1000)) + "." + std::to_string((unsigned long long)(ms % 1000)) + "]";
		}

		std::string ptr_str(const void* p) {
			return std::format("{:p}", (void*)p);
		}

		std::string il2cpp_to_utf8(Il2CppString* s) {
			if (!s) return "(null)";
			try {
				return utility::conversions::to_utf8string(s->toWstring());
			}
			catch (...) {
				return "(convert-error)";
			}
		}

		void appendLog(const char* fileName, const std::string& line) {
			try {
				std::ofstream f(fileName, std::ios::app);
				if (f.is_open()) f << line << "\n";
			}
			catch (...) {}
		}

		void* find_class_anywhere(const char* namespaze, const char* className) {
			size_t count = 0;
			auto** assemblies = il2cpp_domain_get_assemblies(il2cpp_domain_get(), &count);
			for (size_t i = 0; assemblies && i < count; ++i) {
				auto* image = il2cpp_assembly_get_image((void*)assemblies[i]);
				if (!image) continue;
				auto* klass = il2cpp_class_from_name(image, namespaze, className);
				if (klass) return klass;
			}
			return nullptr;
		}

		void* find_method_anywhere(const char* namespaze, const char* className, const char* methodName, int paramCount) {
			auto* klass = find_class_anywhere(namespaze, className);
			if (!klass) return nullptr;
			auto* method = il2cpp_class_get_method_from_name(klass, methodName, paramCount);
			return method ? (void*)method->methodPointer : nullptr;
		}

		void* find_nested_move_next(const char* namespaze, const char* outerClassName, const char* nestedClassName) {
			auto* outer = (Il2CppClass*)find_class_anywhere(namespaze, outerClassName);
			if (!outer) return nullptr;
			auto* nested = il2cpp_symbols::get_nested_class(outer, nestedClassName);
			if (!nested) return nullptr;
			auto* method = il2cpp_class_get_method_from_name(nested, "MoveNext", 0);
			return method ? (void*)method->methodPointer : nullptr;
		}

		std::string reflection_type_name(Il2CppReflectionType* type) {
			if (!type) return "(null-type)";
			try {
				auto* klass = il2cpp_class_from_system_type(type);
				if (!klass) return "(unresolved-type)";
				const char* ns = il2cpp_class_get_namespace(klass);
				const char* name = il2cpp_class_get_name(klass);
				std::string result;
				if (ns && *ns) { result += ns; result += "."; }
				result += (name ? name : "?");
				return result;
			}
			catch (...) {
				return "(type-error)";
			}
		}

		void DumpViewMapping(const char* reason) {
			const std::string head = timestamp() + " dump(" + std::string(reason) + ")";
			try {
				if (!g_bootMenuScene) {
					appendLog("viewmap-dump.txt", head + " SKIP: BootMenuScene instance not captured yet");
					return;
				}
				auto* scene_klass = find_class_anywhere("PRISM.Boot", "BootMenuScene");
				if (!scene_klass) { appendLog("viewmap-dump.txt", head + " SKIP: BootMenuScene class not found"); return; }
				auto* mapping_field = il2cpp_class_get_field_from_name(scene_klass, "viewMapping");
				if (!mapping_field) { appendLog("viewmap-dump.txt", head + " SKIP: viewMapping field not found"); return; }
				auto* dict = il2cpp_symbols::read_field<Il2CppObject*>(g_bootMenuScene, mapping_field);
				if (!dict) { appendLog("viewmap-dump.txt", head + " viewMapping=NULL"); return; }

				auto* dict_klass = il2cpp_symbols::get_system_class_from_reflection_type_str(
					"System.Collections.Generic.Dictionary`2[System.String, PRISM.ViewBundle]");
				if (!dict_klass) { appendLog("viewmap-dump.txt", head + " SKIP: Dictionary<string,ViewBundle> type unresolved"); return; }

				auto* entries_field = il2cpp_class_get_field_from_name(dict_klass, "_entries");
				auto* count_field = il2cpp_class_get_field_from_name(dict_klass, "_count");
				auto* entry_klass = (void*)il2cpp_symbols::get_nested_class((Il2CppClass*)dict_klass, "Entry");
				auto* key_field = entry_klass ? il2cpp_class_get_field_from_name(entry_klass, "key") : nullptr;
				auto* value_field = entry_klass ? il2cpp_class_get_field_from_name(entry_klass, "value") : nullptr;
				auto* bundle_klass = find_class_anywhere("PRISM", "ViewBundle");
				auto* b_typeName_field = bundle_klass ? il2cpp_class_get_field_from_name(bundle_klass, "typeName") : nullptr;
				auto* b_reference_field = bundle_klass ? il2cpp_class_get_field_from_name(bundle_klass, "reference") : nullptr;
				auto* b_tags_field = bundle_klass ? il2cpp_class_get_field_from_name(bundle_klass, "tags") : nullptr;

				if (!entries_field || !count_field) {
					appendLog("viewmap-dump.txt", head + " SKIP: dictionary internals unresolved");
					return;
				}

				// Entry<string,ViewBundle> layout: hashCode@0, next@4, key@8, value@0x10.
				int key_off = 0x8;
				int value_off = 0x10;
				if (key_field && value_field) {
					key_off = key_field->offset;
					value_off = value_field->offset;
				}

				auto* entries = il2cpp_symbols::read_field<Il2CppObject*>(dict, entries_field);
				const int count = il2cpp_symbols::read_field<int>(dict, count_field);
				const int stride = value_off + (int)sizeof(void*);

				std::ofstream f("viewmap-dump.txt", std::ios::app);
				if (!f.is_open()) return;
				f << head << " COUNT=" << count << "\n";
				if (entries) {
					for (int i = 0; i < count; ++i) {
						const char* entry = il2cpp_array_addr_with_size(entries, stride, i);
						auto* key = *(Il2CppString**)(entry + key_off);
						auto* bundle = *(void**)(entry + value_off);
						f << "  [" << i << "] " << il2cpp_to_utf8(key);
						if (bundle && b_typeName_field) {
							auto* typeName = il2cpp_symbols::read_field<Il2CppString*>(bundle, b_typeName_field);
							auto* reference = b_reference_field ? il2cpp_symbols::read_field<Il2CppString*>(bundle, b_reference_field) : nullptr;
							f << "  typeName=" << il2cpp_to_utf8(typeName) << "  ref=" << il2cpp_to_utf8(reference);
							if (b_tags_field) {
								auto* tags = il2cpp_symbols::read_field<Il2CppObject*>(bundle, b_tags_field);
								if (tags) {
									const int tagCount = *(int*)((char*)tags + 0x18);
									f << "  tags=[";
									for (int t = 0; t < tagCount && t < 16; ++t) {
										auto* tag = *(Il2CppString**)il2cpp_array_addr_with_size(tags, (int)sizeof(void*), t);
										if (t) f << ",";
										f << il2cpp_to_utf8(tag);
									}
									f << "]";
								}
							}
						}
						else if (bundle) {
							f << "  (ViewBundle fields unresolved, obj=" << ptr_str(bundle) << ")";
						}
						f << "\n";
					}
				}
				f.close();
			}
			catch (...) {
				appendLog("viewmap-dump.txt", head + " EXCEPTION during dump");
			}
		}

		HOOK_ORIG_TYPE BootMenuScene_Start_MoveNext_orig;
		void BootMenuScene_Start_MoveNext_hook(void* _this) {
			try {
				if (_this && !g_bootMenuScene) {
					auto* scene = *(void**)((char*)_this + 0x10);
					if (scene) {
						g_bootMenuScene = scene;
						appendLog("viewmap-dump.txt", timestamp() + " BootMenuScene instance captured from <Start>d__0.MoveNext obj=" + ptr_str(scene));
					}
				}
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, BootMenuScene_Start_MoveNext)(_this);
		}

		HOOK_ORIG_TYPE BootMenuScene_SelectView_MoveNext_orig;
		void BootMenuScene_SelectView_MoveNext_hook(void* _this) {
			try {
				if (_this) {
					const int state = *(int*)((char*)_this + 0x0);
					auto* scene = *(void**)((char*)_this + 0x20);
					if (scene && !g_bootMenuScene) g_bootMenuScene = scene;
					if (state == 0) {
						auto* viewType = *(Il2CppReflectionType**)((char*)_this + 0x28);
						appendLog("view-select-log.txt", timestamp() + " _selectViewAsync viewType=" + reflection_type_name(viewType));
					}
				}
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, BootMenuScene_SelectView_MoveNext)(_this);
		}

		HOOK_ORIG_TYPE BootMenuScene_setupView_orig;
		int BootMenuScene_setupView_hook(void* _this) {
			try {
				if (_this && !g_bootMenuScene) {
					g_bootMenuScene = _this;
					appendLog("viewmap-dump.txt", timestamp() + " BootMenuScene instance captured from _setupView obj=" + ptr_str(_this));
				}
			}
			catch (...) {}
			return HOOK_CAST_CALL(int, BootMenuScene_setupView)(_this);
		}

		HOOK_ORIG_TYPE BootMenuScene_getViewBundles_orig;
		void* BootMenuScene_getViewBundles_hook(void* _this) {
			try {
				if (_this && !g_bootMenuScene) g_bootMenuScene = _this;
				appendLog("viewmap-dump.txt", timestamp() + " _getViewBundles called");
			}
			catch (...) {}
			return HOOK_CAST_CALL(void*, BootMenuScene_getViewBundles)(_this);
		}

		HOOK_ORIG_TYPE BootMenuScene_toErrorCode_orig;
		Il2CppString* BootMenuScene_toErrorCode_hook(Il2CppString* viewType) {
			try {
				appendLog("view-error-log.txt", timestamp() + " _toErrorCode viewType=" + il2cpp_to_utf8(viewType));
				DumpViewMapping("toErrorCode");
			}
			catch (...) {}
			return HOOK_CAST_CALL(Il2CppString*, BootMenuScene_toErrorCode)(viewType);
		}

		HOOK_ORIG_TYPE BootMenuScene_onViewErrorAsync_orig;
		void BootMenuScene_onViewErrorAsync_hook(void* retBuf, void* exception) {
			try {
				std::string detail = "(null)";
				if (exception) {
					auto* klass = il2cpp_symbols::get_class_from_instance(exception);
					if (klass) {
						const char* ns = il2cpp_class_get_namespace(klass);
						const char* name = il2cpp_class_get_name(klass);
						detail = std::string(ns ? ns : "") + "." + (name ? name : "?");
						auto* toString = il2cpp_class_get_method_from_name(klass, "ToString", 0);
						if (toString) {
							auto fn = reinterpret_cast<Il2CppString* (*)(void*)>(toString->methodPointer);
							detail += " msg=" + il2cpp_to_utf8(fn(exception));
						}
					}
				}
				appendLog("view-error-log.txt", timestamp() + " _onViewErrorAsync exception=" + detail);
				DumpViewMapping("onViewError");
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, BootMenuScene_onViewErrorAsync)(retBuf, exception);
		}

		HOOK_ORIG_TYPE BootMenuScene_LoadViewAssetAsync_orig;
		void BootMenuScene_LoadViewAssetAsync_hook(void* retBuf, void* _this, Il2CppString* viewName, void* resourceLoader) {
			try {
				appendLog("view-asset-log.txt", timestamp() + " LoadViewAssetAsync viewName=" + il2cpp_to_utf8(viewName));
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, BootMenuScene_LoadViewAssetAsync)(retBuf, _this, viewName, resourceLoader);
		}

		HOOK_ORIG_TYPE ViewManager_JumpView_orig;
		void ViewManager_JumpView_hook(void* _this, Il2CppReflectionType* viewType, bool withFade, void* param, int stackOperation) {
			g_liveViewManager = _this;
			try {
				auto vn = reflection_type_name(viewType);
				if (vn.find("ILiveMusicSelectionConnector") != std::string::npos) g_liveMusicSelectionType = viewType;
				if (vn.find("ILiveMvUnitConfirmationConnector") != std::string::npos) g_liveMvConfirmType = viewType;
				if (vn.find("ILiveMvUnitConfirmationConnector") != std::string::npos && param) {
					if (g_liveMvConfirmParamHandle) il2cpp_gchandle_free(g_liveMvConfirmParamHandle);
					g_liveMvConfirmParamHandle = il2cpp_gchandle_new((Il2CppObject*)param, false);
					g_liveMvConfirmParam = param;
					appendLog("view-jump-log.txt", "  confirm-param=" + std::string(RunwayDump::ClassNameOf(param) ? RunwayDump::ClassNameOf(param) : "?"));
				}
				appendLog("view-jump-log.txt", timestamp() + " JumpView viewType=" + vn
					+ " withFade=" + (withFade ? "1" : "0") + " stackOperation=" + std::to_string(stackOperation));
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, ViewManager_JumpView)(_this, viewType, withFade, param, stackOperation);
		}

		HOOK_ORIG_TYPE ViewManager_JumpViewAsync_orig;
		void ViewManager_JumpViewAsync_hook(void* retBuf, void* _this, Il2CppReflectionType* viewType, bool withFade, void* param, int stackOperation) {
			g_liveViewManager = _this;
			try {
				auto vn = reflection_type_name(viewType);
				if (vn.find("ILiveMusicSelectionConnector") != std::string::npos) g_liveMusicSelectionType = viewType;
				if (vn.find("ILiveMvUnitConfirmationConnector") != std::string::npos) g_liveMvConfirmType = viewType;
				if (vn.find("ILiveMvUnitConfirmationConnector") != std::string::npos && param) {
					if (g_liveMvConfirmParamHandle) il2cpp_gchandle_free(g_liveMvConfirmParamHandle);
					g_liveMvConfirmParamHandle = il2cpp_gchandle_new((Il2CppObject*)param, false);
					g_liveMvConfirmParam = param;
					appendLog("view-jump-log.txt", "  confirm-param=" + std::string(RunwayDump::ClassNameOf(param) ? RunwayDump::ClassNameOf(param) : "?"));
				}
				appendLog("view-jump-log.txt", timestamp() + " JumpViewAsync viewType=" + vn
					+ " withFade=" + (withFade ? "1" : "0") + " stackOperation=" + std::to_string(stackOperation));
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, ViewManager_JumpViewAsync)(retBuf, _this, viewType, withFade, param, stackOperation);
		}

		HOOK_ORIG_TYPE RunwayEventTopConnector_ctor_orig;
		void RunwayEventTopConnector_ctor_hook(void* _this) {
			try { appendLog("runway-connector-log.txt", timestamp() + " RunwayEventTopConnector..ctor obj=" + ptr_str(_this)); } catch (...) {}
			return HOOK_CAST_CALL(void, RunwayEventTopConnector_ctor)(_this);
		}

		HOOK_ORIG_TYPE RunwayEventTopConnector_ParseFromLegacy_orig;
		void* RunwayEventTopConnector_ParseFromLegacy_hook(void* _this, void* parameter) {
			try { appendLog("runway-connector-log.txt", timestamp() + " RunwayEventTopConnector.ParseFromLegacy param=" + ptr_str(parameter)); } catch (...) {}
			return HOOK_CAST_CALL(void*, RunwayEventTopConnector_ParseFromLegacy)(_this, parameter);
		}

		HOOK_ORIG_TYPE RunwayUnitConfirmationConnector_ctor_orig;
		void RunwayUnitConfirmationConnector_ctor_hook(void* _this) {
			try { appendLog("runway-connector-log.txt", timestamp() + " RunwayUnitConfirmationConnector..ctor obj=" + ptr_str(_this)); } catch (...) {}
			return HOOK_CAST_CALL(void, RunwayUnitConfirmationConnector_ctor)(_this);
		}

		HOOK_ORIG_TYPE RunwayUnitConfirmationConnector_ParseFromLegacy_orig;
		void* RunwayUnitConfirmationConnector_ParseFromLegacy_hook(void* _this, void* parameter) {
			try { appendLog("runway-connector-log.txt", timestamp() + " RunwayUnitConfirmationConnector.ParseFromLegacy param=" + ptr_str(parameter)); } catch (...) {}
			return HOOK_CAST_CALL(void*, RunwayUnitConfirmationConnector_ParseFromLegacy)(_this, parameter);
		}

		void Tick() {
			static ULONGLONG startTick = 0;
			static int stage = 0;
			if (!startTick) startTick = GetTickCount64();
			static const ULONGLONG thresholds[] = { 10000, 30000, 90000 };
			if (stage < 3 && GetTickCount64() - startTick >= thresholds[stage]) {
				DumpViewMapping(stage == 0 ? "T+10s" : (stage == 1 ? "T+30s" : "T+90s"));
				++stage;
			}
		}

		void InstallHooks() {
			auto BootMenuScene_Start_MoveNext_addr = find_nested_move_next("PRISM.Boot", "BootMenuScene", "<Start>d__0");
			auto BootMenuScene_SelectView_MoveNext_addr = find_nested_move_next("PRISM.Boot", "BootMenuScene", "<_selectViewAsync>d__5");
			auto BootMenuScene_setupView_addr = find_method_anywhere("PRISM.Boot", "BootMenuScene", "_setupView", 0);
			auto BootMenuScene_getViewBundles_addr = find_method_anywhere("PRISM.Boot", "BootMenuScene", "_getViewBundles", 0);
			auto BootMenuScene_toErrorCode_addr = find_method_anywhere("PRISM.Boot", "BootMenuScene", "_toErrorCode", 1);
			auto BootMenuScene_onViewErrorAsync_addr = find_method_anywhere("PRISM.Boot", "BootMenuScene", "_onViewErrorAsync", 1);
			auto BootMenuScene_LoadViewAssetAsync_addr = find_method_anywhere("PRISM.Boot", "BootMenuScene", "LoadViewAssetAsync", 2);
			auto ViewManager_JumpView_addr = find_method_anywhere("ENTERPRISE", "ViewManager", "JumpView", 4);
			auto ViewManager_JumpViewAsync_addr = find_method_anywhere("ENTERPRISE", "ViewManager", "JumpViewAsync", 4);
			auto RunwayEventTopConnector_ctor_addr = find_method_anywhere("PRISM.Interactions", "RunwayEventTopConnector", ".ctor", 0);
			auto RunwayEventTopConnector_ParseFromLegacy_addr = find_method_anywhere("PRISM.Interactions", "RunwayEventTopConnector", "ParseFromLegacy", 1);
			auto RunwayUnitConfirmationConnector_ctor_addr = find_method_anywhere("PRISM.Interactions", "RunwayUnitConfirmationConnector", ".ctor", 0);
			auto RunwayUnitConfirmationConnector_ParseFromLegacy_addr = find_method_anywhere("PRISM.Interactions", "RunwayUnitConfirmationConnector", "ParseFromLegacy", 1);

			ADD_HOOK_1(BootMenuScene_Start_MoveNext);
			ADD_HOOK_1(BootMenuScene_SelectView_MoveNext);
			ADD_HOOK_1(BootMenuScene_setupView);
			ADD_HOOK_1(BootMenuScene_getViewBundles);
			ADD_HOOK_1(BootMenuScene_toErrorCode);
			ADD_HOOK_1(BootMenuScene_onViewErrorAsync);
			ADD_HOOK_1(BootMenuScene_LoadViewAssetAsync);
			ADD_HOOK_1(ViewManager_JumpView);
			ADD_HOOK_1(ViewManager_JumpViewAsync);
			ADD_HOOK_1(RunwayEventTopConnector_ctor);
			ADD_HOOK_1(RunwayEventTopConnector_ParseFromLegacy);
			ADD_HOOK_1(RunwayUnitConfirmationConnector_ctor);
			ADD_HOOK_1(RunwayUnitConfirmationConnector_ParseFromLegacy);
		}
	}
	// =====================================================================
	// [PATCH] v24 - unlock EVERY song's "vocal separated" (分唱 / solo) parts.
	//
	//   Songs that support the part-splitting feature carry that state in the
	//   master (MstSong + the MasterData.SongPartsCharacters table).  A few
	//   songs only expose *some* of their characters as selectable solo
	//   vocals, because the rest are gated behind the "limited song parts"
	//   unlock (api.LiveService/UnlockLimitedSongParts -> HavingGroup, i.e. a
	//   product an offline profile can never own).  The client evaluates that
	//   gate in these two methods:
	//
	//     PRISM.Definitions.MstSong::CheckLimitedVocalSeparatedSatisfy() -> bool
	//     PRISM.Live.MusicData::IsLimitedVocalSeparatedLocked(<arg>)      -> bool
	//
	//   v24 replaces ONLY the two return values - no field writes, no master
	//   mutation, exactly like the v11 event-date fix:
	//       CheckLimitedVocalSeparatedSatisfy -> true
	//       IsLimitedVocalSeparatedLocked     -> false
	//
	//   Both detours ignore their arguments and never call the original, so a
	//   wrong parameter guess cannot corrupt the call: they only decide the
	//   bool that goes back to the caller.  SCSP_SOLO_UNLOCK=0 installs
	//   nothing at all.
	//
	//   SCSP_SOLO_ALL=1 additionally forces
	//     PRISM.Definitions.MstSong::IsCandidateAllCharacterVocalSeparated()
	//   -> true (installed only when that env var is set).
	//
	//   Diagnostics (append, game root):
	//     solo-unlock.txt        - install result, every forced call (first 40
	//                              each) and the class field dump of MstSong /
	//                              MstSongPartsCharacter / MusicData, so the
	//                              real master field names of the feature end
	//                              up on record.
	//     runway-master-dump.txt - the MasterData.SongPartsCharacters rows and
	//                              the full field dump of every MstSong row
	//                              that asked "am I locked?".
	// =====================================================================
	namespace SoloUnlock {
		bool g_enabled = true;      // SCSP_SOLO_UNLOCK=0 -> install nothing
		// [v27] SCSP_SOLO_ALL_SONGS=1 also opens IsSongParts on songs that do
		// not have the part feature at all.  Default OFF (v28): only songs that
		// already report IsSongParts=true get solo, exactly like v26.
		bool g_allSongs = false;
		bool g_forceAll = false;    // SCSP_SOLO_ALL=1    -> also force the
		                            //   "all characters are candidates" check
		bool g_installed = false;
		bool g_classDumped = false;
		bool g_tablesDumped = false;
		bool g_songsPatched = false;
		int g_satisfyCalls = 0, g_satisfyMstCalls = 0, g_lockedCalls = 0, g_lockedArgCalls = 0;
		int g_allCalls = 0, g_songDumps = 0, g_soloFlagCalls = 0, g_validModeCalls = 0;
		int g_lastSongId = -1;      // [DIAG] v30 - correlate lip tables with the active song row
		// [DIAG] v32 - part list / HashSet order caches for the solo index map
		std::vector<int> g_songPartsIds;
		int g_songPartsSongId = -1;
		bool g_partMethodsDumped = false;
		std::vector<int> g_soloVoiceIds;
		void* g_soloVoiceSet = nullptr;
		int g_soloMapLogs = 0;
		void* g_lastStartData = nullptr;
		int g_lastOrigSoloIndex = -1;
		int g_lastSelectedCharaId = -1;
		int g_lastMvSongId = -1;
		bool g_nightParadiseHideCoatProp = false;

		void Log(const std::string& line) {
			ViewDiag::appendLog("solo-unlock.txt", ViewDiag::timestamp() + " " + line);
		}

		// writer with a plain function-pointer type, for the RunwayDump helpers
		void ToSoloLog(const std::string& line) { Log(line); }

		void* KlassOf(void* obj) {
			if (!obj || !RunwayDump::PlausiblePtr((uintptr_t)obj)) return nullptr;
			try { return il2cpp_symbols::get_class_from_instance(obj); }
			catch (...) { return nullptr; }
		}

		FieldInfo* FieldOf(void* klass, const char* name) {
			if (!klass || !name) return nullptr;
			try { return il2cpp_symbols_logged::il2cpp_class_get_field_from_name(klass, name); }
			catch (...) { return nullptr; }
		}

		std::string StrOf(void* obj, const char* fieldName) {
			auto fi = FieldOf(KlassOf(obj), fieldName);
			if (!fi) return "";
			try { return ViewDiag::il2cpp_to_utf8(il2cpp_symbols::read_field<Il2CppString*>(obj, fi)); }
			catch (...) { return ""; }
		}

		// ---------------------------------------------------------------
		// one-shot class field dump - reveals the exact master field names of
		// the vocal-separated feature (IsSongParts, LimitedVocalSeparated*...)
		// ---------------------------------------------------------------
		void DumpClassFieldsOnce() {
			if (g_classDumped) return;
			g_classDumped = true;
			Log("=== v24 class field dump (read-only) ===");
			RunwayDump::DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstSong"),
				"MstSong", ToSoloLog);
			RunwayDump::DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstSongPartsCharacter"),
				"MstSongPartsCharacter", ToSoloLog);
			RunwayDump::DumpClassFields(il2cpp_symbols_logged::get_class("PRISM.Legacy.dll", "PRISM.Live", "MusicData"),
				"MusicData", ToSoloLog);
			Log("=== end of class field dump ===");
		}

		void* TryMasterData() {
			static auto method_get_Instance = il2cpp_symbols_logged::get_method(
				"PRISM.Adapters.dll", "PRISM.Adapters", "IAdapterLocator", "get_Instance", 0);
			if (!method_get_Instance || !method_get_Instance->methodPointer) return nullptr;
			Il2CppObject* locator = nullptr;
			try { locator = method_get_Instance->Invoke<Il2CppObject*>(nullptr, {}); }
			catch (...) { return nullptr; }
			if (!locator) return nullptr;
			auto locatorKlass = KlassOf(locator);
			auto getMasterData = locatorKlass ? il2cpp_class_get_method_from_name(locatorKlass, "get_MasterData", 0) : nullptr;
			if (!getMasterData || !getMasterData->methodPointer) return nullptr;
			try { return getMasterData->Invoke<Il2CppObject*>(locator, {}); }
			catch (...) { return nullptr; }
		}

		// ---------------------------------------------------------------
		// [DIAG] v32 - solo index mapping helpers
		// ---------------------------------------------------------------
		int FindIndex(const std::vector<int>& list, int value) {
			for (size_t i = 0; i < list.size(); ++i)
				if (list[i] == value) return (int)i;
			return -1;
		}

		std::string JoinIds(const std::vector<int>& list) {
			std::string out;
			for (size_t i = 0; i < list.size() && i < 32; ++i) {
				if (!out.empty()) out += ",";
				out += std::to_string(list[i]);
			}
			return out;
		}

		int ReadSongIdFromMvStage(void* mvStage) {
			if (!mvStage) return -1;
			auto k = KlassOf(mvStage);
			auto fi = FieldOf(k, "<Id>k__BackingField");
			if (!fi) fi = FieldOf(k, "Id");
			if (!fi) return -1;
			try { return il2cpp_symbols::read_field<int>(mvStage, fi); }
			catch (...) { return -1; }
		}

		std::string ReadMvSceneFromMvStage(void* mvStage) {
			if (!mvStage) return "";
			auto fi = FieldOf(KlassOf(mvStage), "<MvScene>k__BackingField");
			if (!fi) return "";
			try {
				return ViewDiag::il2cpp_to_utf8(
					il2cpp_symbols::read_field<Il2CppString*>(mvStage, fi));
			}
			catch (...) { return ""; }
		}

		// HashSet<int> iteration order without invoking the managed enumerator
		// (HashSet<T>.Enumerator is a struct, so a generic IEnumerable walk is
		// unsafe here).  Read _entries and try both plausible Entry<int>
		// strides; keep the sequence whose values look like character ids.
		void ReadHashSetIntOrder(void* set, std::vector<int>& out) {
			out.clear();
			if (!set || !RunwayDump::PlausiblePtr((uintptr_t)set)) return;
			auto k = KlassOf(set);
			auto fe = FieldOf(k, "_entries");
			auto fc = FieldOf(k, "_count");
			if (!fe || !fc) return;
			void* entries = nullptr;
			int count = -1;
			try {
				entries = il2cpp_symbols::read_field<void*>(set, fe);
				count = il2cpp_symbols::read_field<int>(set, fc);
			}
			catch (...) { return; }
			const char* ecn = entries ? RunwayDump::ClassNameOf(entries) : nullptr;
			if (!entries || !ecn || strstr(ecn, "[]") == nullptr || count <= 0 || count > 1000)
				return;
			int cap = (int)il2cpp_array_length(entries);
			if (cap <= 0 || cap > 512) return;
			std::vector<int> a, b;
			for (int i = 0; i < cap; ++i) {
				uintptr_t e12 = (uintptr_t)entries + 0x20 + (size_t)i * 12;
				if (*(int*)e12 >= 0 && (int)a.size() < count) a.push_back(*(int*)(e12 + 8));
				// only read the 16-byte variant while it still stays inside the
				// array allocation even if the real Entry<int> stride is 12
				if (i + 1 < cap) {
					uintptr_t e16 = (uintptr_t)entries + 0x20 + (size_t)i * 16;
					if (*(int*)e16 >= 0 && (int)b.size() < count) b.push_back(*(int*)(e16 + 8));
				}
			}
			auto plausible = [](const std::vector<int>& v) {
				if (v.empty()) return false;
				for (int x : v)
					if (x < 0 || x > 1000) return false;
				return true;
			};
			if (plausible(a)) out = a;
			else if (plausible(b)) out = b;
			Log(std::format("[v32] voice-ids-raw count={} cap={} s12=[{}] s16=[{}]",
				count, cap, JoinIds(a), JoinIds(b)));
		}

		bool DecodePartRow(void* row, int songId, int source) {
			if (!row) return false;
			auto fList = FieldOf(KlassOf(row), "<MstCharacterIdList>k__BackingField");
			if (!fList) {
				Log(std::format("[v34] part-row song={} source={} list-field-missing", songId, source));
				return false;
			}
			void* list = nullptr;
			try { list = il2cpp_symbols::read_field<void*>(row, fList); }
			catch (...) { list = nullptr; }
			if (!list) {
				Log(std::format("[v34] part-row song={} source={} list=null", songId, source));
				return false;
			}
			auto fSize = FieldOf(KlassOf(list), "_size");
			auto fItems = FieldOf(KlassOf(list), "_items");
			int size = -1;
			void* items = nullptr;
			if (fSize) try { size = il2cpp_symbols::read_field<int>(list, fSize); } catch (...) { size = -1; }
			if (fItems) try { items = il2cpp_symbols::read_field<void*>(list, fItems); } catch (...) { items = nullptr; }
			const char* icn = items ? RunwayDump::ClassNameOf(items) : nullptr;
			if (size < 0 || size > 64 || !items || !icn || !strstr(icn, "[]")) {
				Log(std::format("[v34] part-row song={} source={} bad-list size={} items={}",
					songId, source, size, RunwayDump::PtrStr(items)));
				return false;
			}
			g_songPartsIds.clear();
			for (int j = 0; j < size; ++j)
				g_songPartsIds.push_back(*(int*)((uintptr_t)items + 0x20 + (size_t)j * 4));
			g_songPartsSongId = songId;
			Log(std::format("[v34] part-row song={} source={} size={} ids=[{}]",
				songId, source, size, JoinIds(g_songPartsIds)));
			return true;
		}

		void* LookupPartRow(void* table, int songId) {
			auto k = KlassOf(table);
			if (!k) return nullptr;
			const char* names[] = { "get_Item", "Get", "GetValue" };
			for (const char* name : names) {
				auto mi = il2cpp_class_get_method_from_name(k, name, 1);
				if (!mi || !mi->methodPointer) continue;
				try {
					auto row = mi->Invoke<Il2CppObject*>((Il2CppObject*)table, { (Il2CppObject*)&songId });
					Log(std::format("[v34] part-lookup {} song={} -> {}", name, songId, RunwayDump::PtrStr(row)));
					if (row) return row;
				}
				catch (...) {
					Log(std::format("[v34] part-lookup {} song={} threw", name, songId));
				}
			}
			if (!g_partMethodsDumped) {
				g_partMethodsDumped = true;
				void* iter = nullptr;
				int n = 0;
				while (auto m = il2cpp_class_get_methods(k, &iter)) {
					if (n++ > 80) break;
					Log(std::format("[v34] table-method {} argc={}",
						m->name ? m->name : "?", (int)m->parameters_count));
				}
			}
			return nullptr;
		}

		// One line per newly seen song: the MstSongPartsCharacter row and the
		// ordered MstCharacterIdList (the part order used by the song data).
		void DumpSongPartsForSong(int songId) {
			if (songId <= 0 || songId == g_songPartsSongId) return;
			static int triedSong = -1;
			static int tries = 0;
			if (songId != triedSong) { triedSong = songId; tries = 0; }
			if (tries++ >= 3) return;
			g_songPartsIds.clear();
			auto masterData = TryMasterData();
			if (!masterData) {
				Log(std::format("[v32] part-list song={} master=null", songId));
				return;
			}
			auto fi = FieldOf(KlassOf(masterData), "SongPartsCharacters");
			if (!fi) {
				Log(std::format("[v32] part-list song={} field-missing", songId));
				return;
			}
			void* table = nullptr;
			try { table = il2cpp_symbols::read_field<void*>(masterData, fi); }
			catch (...) { table = nullptr; }
			void* arr = nullptr;
			if (table) {
				auto fd = FieldOf(KlassOf(table), "data");
				if (fd) try { arr = il2cpp_symbols::read_field<void*>(table, fd); } catch (...) { arr = nullptr; }
			}
			const char* acn = arr ? RunwayDump::ClassNameOf(arr) : nullptr;
			const int len = (arr && acn && strstr(acn, "[]")) ? (int)il2cpp_array_length(arr) : -1;
			Log(std::format("[v32] part-list song={} table={} arr={} len={}",
				songId, RunwayDump::PtrStr(table), RunwayDump::PtrStr(arr), len));
			if (len <= 0 || len > 512) return;
			for (int i = 0; i < len; ++i) {
				void* row = nullptr;
				try { row = il2cpp_symbols::array_get_value(arr, i); }
				catch (...) { row = nullptr; }
				if (!row) continue;
				auto fId = FieldOf(KlassOf(row), "<MstSongId>k__BackingField");
				if (!fId) continue;
				int rowSong = -1;
				try { rowSong = il2cpp_symbols::read_field<int>(row, fId); }
				catch (...) { continue; }
				if (rowSong != songId) continue;
				if (DecodePartRow(row, songId, i)) return;
				return;
			}
			void* looked = LookupPartRow(table, songId);
			if (looked && DecodePartRow(looked, songId, -1)) return;
			Log(std::format("[v32] part-list song={} row-not-loaded", songId));
		}

		std::string ReadSoloMapMode() {
			char buf[64]{};
			FILE* f = fopen("solo-map.txt", "r");
			if (f) {
				if (!fgets(buf, sizeof(buf), f)) buf[0] = '\0';
				fclose(f);
			}
			std::string s = buf;
			auto trim = [](std::string& v) {
				while (!v.empty() && (v.back() == '\r' || v.back() == '\n' || v.back() == ' ' || v.back() == '\t'))
					v.pop_back();
				size_t p = v.find_first_not_of(" \t");
				if (p == std::string::npos) v.clear();
				else v = v.substr(p);
			};
			trim(s);
			auto eq = s.find('=');
			if (eq != std::string::npos) { s = s.substr(eq + 1); trim(s); }
			const char* env = getenv("SCSP_SOLO_MAP");
			if (env && *env) s = env;
			if (s.empty()) s = "post";
			return s;
		}

		void ApplySoloIndexMap(void* _this, void* onStageIdols, int origIndex, int charaId, int songId) {
			if (g_lastSoloVocalMode != 2) return;
			if (g_soloMapLogs++ > 60) return;
			const std::string mode = ReadSoloMapMode();
			auto k = KlassOf(_this);
			if (!k) return;
			auto fiArr = FieldOf(k, "<OnStageIdols>k__BackingField");
			if (!fiArr) fiArr = FieldOf(k, "OnStageIdols");
			void* postArr = nullptr;
			if (fiArr) try { postArr = il2cpp_symbols::read_field<void*>(_this, fiArr); } catch (...) { postArr = nullptr; }
			if (!postArr) postArr = onStageIdols;
			int postIdx = -1;
			std::vector<int> postIds;
			if (postArr) {
				int len = (int)il2cpp_array_length(postArr);
				for (int i = 0; i < len && i < 32; ++i) {
					auto idol = (managed::UnitIdol*)il2cpp_symbols::array_get_value(postArr, i);
					int id = idol ? UnitIdol::GetCharaId(idol) : -1;
					postIds.push_back(id);
					if (id == charaId && postIdx < 0) postIdx = i;
				}
			}
			const int partIdx = (g_songPartsSongId == songId) ? FindIndex(g_songPartsIds, charaId) : -1;
			const int hashIdx = FindIndex(g_soloVoiceIds, charaId);
			int newIndex = origIndex;
			if (mode == "post" && postIdx >= 0) newIndex = postIdx;
			else if (mode == "part" && partIdx >= 0) newIndex = partIdx;
			else if (mode == "hash" && hashIdx >= 0) newIndex = hashIdx;
			else if (mode == "prev") newIndex = origIndex > 0 ? origIndex - 1 : 0;
			else if (mode == "next" && origIndex + 1 < (int)postIds.size()) newIndex = origIndex + 1;
			auto fiIdx = FieldOf(k, "<VocalSeparatedSoloIndex>k__BackingField");
			if (!fiIdx) fiIdx = FieldOf(k, "VocalSeparatedSoloIndex");
			// [v81] "center": the cut-scene special performance only ever plays for
			// the character in stage slot 0, so put the actual singer there instead of
			// forcing a lip table onto someone else's slot.
			if (mode == "center" && postArr && postIdx > 0) {
				try {
					const int n = (int)il2cpp_array_length(postArr);
					if (postIdx < n) {
						auto slots = (uintptr_t*)((uint8_t*)postArr + 32);   // SZARRAY data
						const uintptr_t a = slots[0];
						const uintptr_t b = slots[postIdx];
						if (a && b) {
							slots[0] = b;
							slots[postIdx] = a;
							newIndex = 0;
							if ((int)postIds.size() > postIdx) {
								const int tmp = postIds[0];
								postIds[0] = postIds[postIdx];
								postIds[postIdx] = tmp;
								g_lastPostIds = postIds;
							}
							Log(std::format("[v81] center: stage slot 0 <-> {} (chara={} moved to front)", postIdx, charaId));
						}
					}
				}
				catch (...) {}
			}
			int fieldBefore = -999, fieldAfter = -999;
			if (fiIdx) try { fieldBefore = il2cpp_symbols::read_field<int>(_this, fiIdx); } catch (...) { fieldBefore = -999; }
			if (fiIdx && newIndex != origIndex && newIndex >= 0 &&
				(postIds.empty() || newIndex < (int)postIds.size())) {
				int value = newIndex;
				il2cpp_field_set_value(_this, fiIdx, &value);
			}
			if (fiIdx) try { fieldAfter = il2cpp_symbols::read_field<int>(_this, fiIdx); } catch (...) { fieldAfter = -999; }
			if (fieldAfter >= 0) g_lastSoloPostIndex = fieldAfter;
			g_lastPostIds = postIds;
			Log(std::format("[v32] solo-map mode={} song={} chara={} orig={} post={} part={} hash={} new={} field={}->{} post=[{}] hashIds=[{}]",
				mode, songId, charaId, origIndex, postIdx, partIdx, hashIdx, newIndex,
				fieldBefore, fieldAfter, JoinIds(postIds), JoinIds(g_soloVoiceIds)));
		}

		void ResetLipDriveSession();
		void ResetSwitchDiagnostics();
		void RememberStartData(void* data, int origIndex, int charaId, int songId) {
			ResetSwitchDiagnostics();
			ResetLipDriveSession();
			g_nightParadiseHideCoatProp = false;
			g_lastStartData = data;
			g_lastOrigSoloIndex = origIndex;
			g_lastSelectedCharaId = charaId;
			g_lastMvSongId = songId;
		}

		// [v32] second chance: by PreLoadAsync the SongParts row and the
		// post-sort lineup should both be available.  Recompute from the
		// original (pre-map) index captured in the ctor.
		void RemapAtPreLoad(void* data, void* onStageIdols) {
			if (!data || data != g_lastStartData) return;
			DumpSongPartsForSong(g_lastMvSongId);
			int idx = g_lastOrigSoloIndex;
			int chara = g_lastSelectedCharaId;
			if (chara < 0 && onStageIdols && idx >= 0) {
				int len = (int)il2cpp_array_length(onStageIdols);
				if (idx < len) {
					auto idol = (managed::UnitIdol*)il2cpp_symbols::array_get_value(onStageIdols, idx);
					if (idol) chara = UnitIdol::GetCharaId(idol);
				}
			}
			ApplySoloIndexMap(data, onStageIdols, idx, chara, g_lastMvSongId);
		}

		// ---------------------------------------------------------------
		// one-shot: every row of MasterData.SongPartsCharacters - the master
		// table that maps a song to the characters taking part in 分唱.
		// Rows are written through the v21 read-only table walker.
		// ---------------------------------------------------------------
		void DumpPartsCharactersOnce() {
			if (g_tablesDumped) return;
			auto masterData = TryMasterData();
			if (!masterData) return;
			g_tablesDumped = true;
			auto fi = FieldOf(KlassOf(masterData), "SongPartsCharacters");
			if (!fi) { Log("[v24] MasterData.SongPartsCharacters field not found"); return; }
			void* table = nullptr;
			try { table = il2cpp_symbols::read_field<void*>(masterData, fi); }
			catch (...) { table = nullptr; }
			Log("[v24] dumping MasterData.SongPartsCharacters rows into runway-master-dump.txt");
			try { RunwayDump::DumpTableRows(table, "MstSongPartsCharacter(v24)", 1000); }
			catch (...) { Log("[v24] SongPartsCharacters dump threw"); }
		}

		// ---------------------------------------------------------------
		// dump the full field set of the MstSong row that was asked about
		// ---------------------------------------------------------------
		bool ReadBoolF(void* obj, const char* fieldName) {
			auto fi = FieldOf(KlassOf(obj), fieldName);
			if (!fi) return false;
			try { return il2cpp_symbols::read_field<bool>(obj, fi); }
			catch (...) { return false; }
		}

		int ReadIntF(void* obj, const char* fieldName, int def = -1) {
			auto fi = FieldOf(KlassOf(obj), fieldName);
			if (!fi) return def;
			try { return il2cpp_symbols::read_field<int>(obj, fi); }
			catch (...) { return def; }
		}

		void DumpSongRow(void* musicData, int callNo) {
			if (g_songDumps >= 10) return;
			auto fi = FieldOf(KlassOf(musicData), "<Master>k__BackingField");
			if (!fi) {
				if (callNo == 1) Log("  (MusicData.<Master>k__BackingField not found)");
				return;
			}
			void* row = nullptr;
			try { row = il2cpp_symbols::read_field<void*>(musicData, fi); }
			catch (...) { return; }
			if (!row || !RunwayDump::PlausiblePtr((uintptr_t)row)) return;
			++g_songDumps;
			g_lastSongId = ReadIntF(row, "<Id>k__BackingField");
			std::string name = StrOf(row, "<Name>k__BackingField");
			if (name.empty()) name = StrOf(row, "<SongName>k__BackingField");
			if (name.empty()) name = StrOf(row, "<Title>k__BackingField");
			if (name.empty()) name = "(name field unknown)";
			Log(std::format("  song row #{} id={} name=\"{}\" isSongParts={} isSongPartsSolo={}",
				g_songDumps, g_lastSongId, name,
				ReadBoolF(row, "<IsSongParts>k__BackingField") ? 1 : 0,
				ReadBoolF(row, "<IsSongPartsSolo>k__BackingField") ? 1 : 0));
			auto unlockListField = FieldOf(KlassOf(row), "<LimitedSongPartsUnlockProductList>k__BackingField");
			if (unlockListField) {
				void* lst = nullptr;
				try { lst = il2cpp_symbols::read_field<void*>(row, unlockListField); }
				catch (...) { lst = nullptr; }
				const char* cn = (lst && RunwayDump::PlausiblePtr((uintptr_t)lst)) ? RunwayDump::ClassNameOf(lst) : nullptr;
				int cnt = -1;
				if (lst && RunwayDump::PlausiblePtr((uintptr_t)lst)) {
					auto lstKlass = il2cpp_symbols::get_class_from_instance(lst);
					auto sizeField = lstKlass ? il2cpp_class_get_field_from_name(lstKlass, "_size") : nullptr;
					if (sizeField) { try { cnt = il2cpp_symbols::read_field<int>(lst, sizeField); } catch (...) { cnt = -1; } }
				}
				Log(std::format("  LimitedSongPartsUnlockProductList = {} ({}) size={}",
					lst ? RunwayDump::PtrStr(lst) : "(null)", cn ? cn : "?", cnt));
			}
			else {
				Log("  (no <LimitedSongPartsUnlockProductList> field on this row)");
			}
			Log("  (full field dump follows in runway-master-dump.txt)");
			try { RunwayDump::ReflectDump(row, 1, "MstSong(v24)", false); }
			catch (...) { Log("  (ReflectDump threw)"); }
		}

		// ---------------------------------------------------------------
		// detours - constant returns, arguments are never touched.
		//
		// Name forms verified against global-metadata.dat:
		//   MusicData.get_IsLimitedVocalSeparatedLocked  (property, 0 args)
		//   MusicData.IsLimitedVocalSeparatedLocked      (1 arg, if present)
		//   MusicData.CheckLimitedVocalSeparatedSatisfy  (1 arg)
		//   MstSong.CheckLimitedVocalSeparatedSatisfy    (0 args, if present)
		//   MusicData.get_IsAllCharacterVocalSeparated   (property, 0 args)
		// None of them calls the original, so the ABI cannot be disturbed
		// even if an argument is typed differently than expected.
		// ---------------------------------------------------------------
		// [v26] field writer (defined below) - declared here for the detours
		bool PatchSongRow(void* row, const char* why);
		// [v28] song-status writer + solo-voice ownership probe
		void PatchSongStatus(void* musicData, const char* why);
		void LogOwnedSoloVoices(void* musicData, const char* why);

		HOOK_ORIG_TYPE SoloLocked_get_orig;
		bool SoloLocked_get_hook(void* _this, void* mtd) {
			// [v26] the MusicData being asked about == the song being looked
			// at, so write its master flag before the UI reads it again
			auto masterFi = FieldOf(KlassOf(_this), "<Master>k__BackingField");
			if (masterFi) {
				void* row = nullptr;
				try { row = il2cpp_symbols::read_field<void*>(_this, masterFi); }
				catch (...) { row = nullptr; }
				PatchSongRow(row, "get_IsLimitedVocalSeparatedLocked");
			}
			// [v28] pretend the "limited song parts" product was bought and
			// record which solo voices the client thinks we own
			PatchSongStatus(_this, "get_IsLimitedVocalSeparatedLocked");
			LogOwnedSoloVoices(_this, "get_IsLimitedVocalSeparatedLocked");
			const int n = ++g_lockedCalls;
			if (n <= 40) {
				Log(std::format("[v24] MusicData.get_IsLimitedVocalSeparatedLocked -> false (#{})", n));
				DumpSongRow(_this, n);
			}
			return false;
		}

		// [v26] trigger + passthrough: if the panel asks MusicData for the
		// valid vocal-separated modes, patch the master row first and then
		// let the original compute the answer from the patched field.
		HOOK_ORIG_TYPE MusicData_GetValidVocalSeparatedMode_orig;
		void* MusicData_GetValidVocalSeparatedMode_hook(void* _this, void* mtd) {
			auto masterFi = FieldOf(KlassOf(_this), "<Master>k__BackingField");
			if (masterFi) {
				void* row = nullptr;
				try { row = il2cpp_symbols::read_field<void*>(_this, masterFi); }
				catch (...) { row = nullptr; }
				PatchSongRow(row, "GetValidVocalSeparatedMode");
			}
			PatchSongStatus(_this, "GetValidVocalSeparatedMode");
			LogOwnedSoloVoices(_this, "GetValidVocalSeparatedMode");
			// pointer-sized return covers enum (eax), pointer and object alike
			void* ret = HOOK_CAST_CALL(void*, MusicData_GetValidVocalSeparatedMode)(_this, mtd);
			if (++g_validModeCalls <= 40) {
				std::string extra;
				if (ret && RunwayDump::PlausiblePtr((uintptr_t)ret)) {
					const char* cn = RunwayDump::ClassNameOf(ret);
					if (cn) extra = std::string(" class=") + cn;
				}
				Log(std::format("[v26] MusicData.GetValidVocalSeparatedMode -> {} (as int {}){}",
					ViewDiag::ptr_str(ret), (int)(intptr_t)ret, extra));
			}
			return ret;
		}

		HOOK_ORIG_TYPE SoloLocked_arg_orig;
		bool SoloLocked_arg_hook(void* _this, void* arg, void* mtd) {
			const int n = ++g_lockedArgCalls;
			if (n <= 40)
				Log(std::format("[v24] MusicData.IsLimitedVocalSeparatedLocked(arg={}) -> false (#{})",
					ViewDiag::ptr_str(arg), n));
			return false;
		}

		HOOK_ORIG_TYPE SoloSatisfy_music_orig;
		bool SoloSatisfy_music_hook(void* _this, void* arg, void* mtd) {
			if (++g_satisfyCalls <= 40)
				Log(std::format("[v24] MusicData.CheckLimitedVocalSeparatedSatisfy(arg={}) -> true (#{})",
					ViewDiag::ptr_str(arg), g_satisfyCalls));
			return true;
		}

		HOOK_ORIG_TYPE SoloSatisfy_mst_orig;
		bool SoloSatisfy_mst_hook(void* _this, void* mtd) {
			if (++g_satisfyMstCalls <= 40)
				Log(std::format("[v24] MstSong.CheckLimitedVocalSeparatedSatisfy -> true (#{})", g_satisfyMstCalls));
			return true;
		}

		HOOK_ORIG_TYPE SoloAllCharas_orig;
		bool SoloAllCharas_hook(void* _this, void* mtd) {
			if (++g_allCalls <= 40)
				Log(std::format("[v24] MusicData.get_IsAllCharacterVocalSeparated -> true (#{})", g_allCalls));
			return true;
		}

		// ---------------------------------------------------------------
		// [v25] the real gate for songs like "Dye the sky." (#37, 037_DyeSky):
		//   MstSong #37  IsSongParts = true,  IsSongPartsSolo = false
		// so the 歌唱設定 panel greys out ソロ with
		//   "この楽曲では対応していません�?
		// The master row is immutable, so only the *getter* is overridden:
		// songs that already report IsSongParts=true are told solo is
		// supported; songs without the part feature keep their value.
		// ---------------------------------------------------------------
		HOOK_ORIG_TYPE MstSong_get_IsSongPartsSolo_orig;
		bool MstSong_get_IsSongPartsSolo_hook(void* _this, void* mtd) {
			const bool parts = ReadBoolF(_this, "<IsSongParts>k__BackingField");
			const int n = ++g_soloFlagCalls;
			if (n <= 40)
				Log(std::format("[v25] MstSong#{} get_IsSongPartsSolo: isSongParts={} -> {}",
					ReadIntF(_this, "<Id>k__BackingField"), parts ? 1 : 0, parts ? "true" : "false(native)"));
			if (!parts) return false;
			return true;
		}

		// ---------------------------------------------------------------
		// [v26] one byte, one row: write <IsSongPartsSolo> = true on master
		// rows that already report <IsSongParts> = true.  The v25 run proved
		// the UI never calls the property getter (zero call lines), so the
		// flag has to be written where every reader looks: the field itself.
		// Same technique as the v14/v15 Shiny Runway EndDate patch.
		// ---------------------------------------------------------------
		int g_rowsPatched = 0;
		int g_patchLogs = 0;

		bool PatchSongRow(void* row, const char* why) {
			if (!row || !RunwayDump::PlausiblePtr((uintptr_t)row)) return false;
			auto klass = KlassOf(row);
			auto fiSolo = FieldOf(klass, "<IsSongPartsSolo>k__BackingField");
			auto fiParts = FieldOf(klass, "<IsSongParts>k__BackingField");
			if (!fiSolo || !fiParts) return false;                     // not an MstSong row
			if (fiSolo->offset < 0x10 || fiSolo->offset > 0x8000) return false;
			if (fiParts->offset < 0x10 || fiParts->offset > 0x8000) return false;
			const bool solo = ReadBoolF(row, "<IsSongPartsSolo>k__BackingField");
			const bool parts = ReadBoolF(row, "<IsSongParts>k__BackingField");
			const bool wantParts = g_allSongs ? true : parts;
			if (!wantParts && !solo) return false;
			int wrote = 0;
			if (wantParts && !parts) {
				*(reinterpret_cast<uint8_t*>((uintptr_t)row + (size_t)fiParts->offset)) = 1;
				++wrote;
			}
			if (!solo) {
				*(reinterpret_cast<uint8_t*>((uintptr_t)row + (size_t)fiSolo->offset)) = 1;
				++wrote;
			}
			if (!wrote) return false;
			++g_rowsPatched;
			if (g_patchLogs++ < 60)
				Log(std::format("[v27] patched MstSong#{} parts {}->1 solo {}->1 ({}) total={}",
					ReadIntF(row, "<Id>k__BackingField"), parts ? 1 : 0, solo ? 1 : 0, why, g_rowsPatched));
			return true;
		}

		// ---------------------------------------------------------------
		// [v28] a character's solo voice is a separate PRODUCT
		//   LimitedVoiceSeparate_{charId}.usm
		// bought through LimitedVoiceSeparatePurchaseOverlayViewModel
		// (fields Price / CharacterIds / SongName / MusicId).  The client
		// trusts ISongStatus.IsLimitedSongPartsUnlocked for "already owned";
		// force that one byte so the audio + lip-sync path (the one that knows
		// who sings) is taken instead of the "not acquired" path, which is
		// exactly what produced "nobody opens their mouth / wrong singer".
		// ---------------------------------------------------------------
		void PatchSongStatus(void* musicData, const char* why) {
			auto songFi = FieldOf(KlassOf(musicData), "<Song>k__BackingField");
			if (!songFi) return;
			void* st = nullptr;
			try { st = il2cpp_symbols::read_field<void*>(musicData, songFi); }
			catch (...) { st = nullptr; }
			if (!st || !RunwayDump::PlausiblePtr((uintptr_t)st)) return;
			auto klass = KlassOf(st);
			if (!klass) return;
			for (const char* nm : { "<IsLimitedSongPartsUnlocked>k__BackingField",
				"<isLimitedSongPartsUnlocked>k__BackingField",
				"isLimitedSongPartsUnlocked" }) {
				auto fi = FieldOf(klass, nm);
				if (!fi || fi->offset < 0x10 || fi->offset > 0x8000) continue;
				bool cur = false;
				try { cur = il2cpp_symbols::read_field<bool>(st, fi); }
				catch (...) { continue; }
				if (cur) return;                                     // already unlocked
				*(reinterpret_cast<uint8_t*>((uintptr_t)st + (size_t)fi->offset)) = 1;
				Log(std::format("[v28] patched SongStatus {} = true ({})", nm, why));
				return;
			}
		}

		// read-only probe: which solo voices does the client think we own?
		void LogOwnedSoloVoices(void* musicData, const char* why) {
			auto fi = FieldOf(KlassOf(musicData), "limitedVocalSeparatedCharacterIds");
			if (!fi) {
				Log(std::format("[v28] no limitedVocalSeparatedCharacterIds field ({})", why));
				return;
			}
			void* set = nullptr;
			try { set = il2cpp_symbols::read_field<void*>(musicData, fi); }
			catch (...) { set = nullptr; }
			if (!set || !RunwayDump::PlausiblePtr((uintptr_t)set)) {
				Log(std::format("[v28] limitedVocalSeparatedCharacterIds = null ({})", why));
				return;
			}
			int cnt = -1;
			auto cntFi = FieldOf(KlassOf(set), "_count");
			if (cntFi) {
				try { cnt = il2cpp_symbols::read_field<int>(set, cntFi); }
				catch (...) { cnt = -1; }
			}
			// [v32] capture the HashSet iteration order once per MusicData
			// instance.  HashSet<T>.Enumerator is a struct, so the generic
			// IEnumerable helper is not safe; ReadHashSetIntOrder walks the
			// _entries array instead.
			if (set != g_soloVoiceSet) {
				g_soloVoiceSet = set;
				ReadHashSetIntOrder(set, g_soloVoiceIds);
				Log(std::format("[v32] voice-ids stored count={} ids=[{}] ({})",
					cnt, JoinIds(g_soloVoiceIds), why));
			}
			const std::string ids = g_soloVoiceIds.empty() ? "(raw-empty)" : JoinIds(g_soloVoiceIds);
			const char* cn = RunwayDump::ClassNameOf(set);
			Log(std::format("[v32] limitedVocalSeparatedCharacterIds count={} class={} ids=[{}] ({})",
				cnt, cn ? cn : "?", ids, why));
		}

		// walk MasterData.Songs once and patch every part-capable song
		namespace ExtraSpreadVocals { void AddPartsCharacters(void* master); }
		void PatchAllSongs() {
			auto masterData = TryMasterData();
			if (!masterData) return;
			auto fi = FieldOf(KlassOf(masterData), "Songs");
			if (!fi) { Log("[v26] MasterData.Songs not found"); return; }
			void* table = nullptr;
			try { table = il2cpp_symbols::read_field<void*>(masterData, fi); }
			catch (...) { table = nullptr; }
			if (!table) { Log("[v26] MasterData.Songs = null"); return; }
			void* arr = RunwayDump::ReadPtr(table, "data");
			int n = RunwayDump::ArrayLength(arr);
			if (n <= 0) {
				auto items = RunwayDump::ReadPtr(arr, "_items");
				int size = RunwayDump::ReadInt(arr, "_size");
				if (items && size > 0) { arr = items; n = size; }
			}
			if (n <= 0) return;
			ExtraSpreadVocals::AddPartsCharacters(masterData);
			g_songsPatched = true;
			Log(std::format("[v26] MasterData.Songs rows = {}", n));
			int parts = 0, solo = 0;
			for (int i = 0; i < n && i < 2000; ++i) {
				void* row = (void*)(*(uintptr_t*)RunwayDump::ArrayElem(arr, i, 8));
				if (!row) continue;
				if (ReadBoolF(row, "<IsSongParts>k__BackingField")) ++parts;
				if (ReadBoolF(row, "<IsSongPartsSolo>k__BackingField")) ++solo;
				PatchSongRow(row, "Songs table");
			}
			Log(std::format("[v27] songs: total={} parts(native)={} solo(native)={} patched={} allSongs={}",
				n, parts, solo, g_rowsPatched, g_allSongs ? 1 : 0));
		}


		void* MethodAddr(const char* assembly, const char* ns, const char* klass, const char* name, int argc) {
			auto k = il2cpp_symbols_logged::get_class(assembly, ns, klass);
			if (!k) { Log(std::format("[v24] class {}.{} not found in {}", ns, klass, assembly)); return nullptr; }
			auto mi = il2cpp_class_get_method_from_name(k, name, argc);
			if (!mi || !mi->methodPointer) {
				Log(std::format("[v24] {}.{}::{}({}) not found", ns, klass, name, argc));
				return nullptr;
			}
			std::string params;
			const uint32_t pc = il2cpp_method_get_param_count(mi);
			for (uint32_t i = 0; i < pc && i < 8; ++i) {
				if (i) params += ", ";
				const char* tn = il2cpp_symbols::il2cpp_method_get_param_type_name(mi, i);
				params += tn ? tn : "?";
			}
			auto rt = il2cpp_method_get_return_type(mi);
			const char* rtn = rt ? il2cpp_type_get_name(rt) : "?";
			Log(std::format("[v24] {}.{}::{}({}) : {} @ {}", ns, klass, name, params,
				rtn ? rtn : "?", ViewDiag::ptr_str((void*)mi->methodPointer)));
			return (void*)mi->methodPointer;
		}

		bool HookAt(const char* label, void* target, void* detour, HOOK_ORIG_TYPE& orig) {
			if (!target) return false;
#ifdef __SAFETYHOOK
			AddSafetyHook(label, target, detour, orig);
#else
			MH_STATUS cs = MH_CreateHook(target, detour, &orig);
			if (cs != MH_OK) {
				Log(std::format("[hook] {} create failed status={}", label, (int)cs));
				return false;
			}
			MH_STATUS es = MH_EnableHook(target);
			if (es != MH_OK) {
				Log(std::format("[hook] {} enable failed status={}", label, (int)es));
				return false;
			}
#endif
			return true;
		}


		// ---------------------------------------------------------------
		// [v33] minimal, file-gated lip fallback.
		//
		//   `lip.txt` (game root):
		//     diag   - install the detour, log only (no table dereference)
		//     on     - also cache the last non-solo lip table for the current
		//              song and reuse it when solo setup receives null
		//     off / missing - do not install at all
		//
		//   The v30 crash likely came from the reflection dumps on an
		//   unverified table pointer.  This version never calls ClassOf /
		//   ReflectDump / DumpClassFields from the detour.
		// ---------------------------------------------------------------
		std::string ReadLipMode() {
			char buf[32]{};
			FILE* f = fopen("lip.txt", "r");
			if (f) {
				if (!fgets(buf, sizeof(buf), f)) buf[0] = '\0';
				fclose(f);
			}
			std::string s = buf;
			while (!s.empty() && (s.back() == '\r' || s.back() == '\n' || s.back() == ' ' || s.back() == '\t'))
				s.pop_back();
			size_t p = s.find_first_not_of(" \t");
			if (p == std::string::npos) s.clear(); else s = s.substr(p);
			return s;
		}

		int g_lipHookCalls = 0;
		int g_lipFlagLogs = 0;
		MethodInfo* g_lipUpdateMethod = nullptr;
		MethodInfo* g_lipSetOverwriteMi = nullptr;   // [v87] LipSyncController.SetOverwrite(bool)
		int g_lipSoloOverwrite = 0;                  // lip-solo.txt: overwrite=1
		int g_lipSoloLockExp = 0;                    // lip-solo.txt: lockexpik=1
		// [v100] merge=0 (default): give the soloist her own full-length table and
		// leave it alone.  The v99 timeline dump proved every table already holds
		// lip motion for the WHOLE song (quiet frames average a 0.6 mouth), so
		// "helping" by copying other idols' frames only makes the mouth wrong.
		// merge=1 restores the old per-frame db merge for experiments.
		int g_lipSoloMerge = 0;
		// [v102] drivecs=1 (default): keep driving the soloist inside a cut scene.
		// A session log proved the game never calls UpdateLip while a cut scene
		// is enabled ([22955.9] CutScene.OnEnable endFrame=1216 -> nothing until
		// [22976.2]), so song time 78.3..102.4 s had no lip motion at all even
		// though four lyric lines fall inside it.  The cut-scene table only holds
		// 1216 frames (it cannot cover song time), so the driver swaps the full
		// song table back in and drives that.
		int g_lipSoloDriveCs = 1;
		std::mutex g_lipMutex;
		std::vector<void*> g_lipCharacters;

		bool LipReadBool(void* obj, const char* name) {
			if (!obj) return false;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return false;
			try { return il2cpp_symbols::read_field<bool>(obj, fi); }
			catch (...) { return false; }
		}

		void* LipReadPtr(void* obj, const char* name) {
			if (!obj) return nullptr;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return nullptr;
			try { return il2cpp_symbols::read_field<void*>(obj, fi); }
			catch (...) { return nullptr; }
		}

		int LipCharaId(void* ch) {
			if (!ch) return -1;
			auto fi = FieldOf(KlassOf(ch), "<CharacterID>k__BackingField");
			if (!fi) return -1;
			try { return il2cpp_symbols::read_field<int>(ch, fi); }
			catch (...) { return -1; }
		}

		void* LipControllerOf(void* ch) {
			if (!ch) return nullptr;
			auto fi = FieldOf(KlassOf(ch), "_lipSyncController");
			if (!fi) return nullptr;
			try { return il2cpp_symbols::read_field<void*>(ch, fi); }
			catch (...) { return nullptr; }
		}

		void* LipTableOf(void* controller) {
			if (!controller) return nullptr;
			auto fi = FieldOf(KlassOf(controller), "_lipSyncTable");
			if (!fi) return nullptr;
			try { return il2cpp_symbols::read_field<void*>(controller, fi); }
			catch (...) { return nullptr; }
		}

		HOOK_ORIG_TYPE Character_SetupLip_orig;

		HOOK_ORIG_TYPE Character_UpdateLip_orig;
		HOOK_ORIG_TYPE LipSyncController_UpdateLip_orig;
		int g_lipUpdateCalls = 0;
		int g_lipStateLogs = 0;

		std::string Il2CppStrOf(void* s);
		std::string LipTableInfo(void* table);
		std::string LipListInfo(void* lips);
		std::string LipValues(void* lips);
		std::string LipControllerState(void* controller);
		void LipTryInjectMvTable(void* character);   // [v82] normal-part lips for the soloist

		bool LipPatchController(void* controller, const char* source) {
			if (!controller) return false;
			auto k = KlassOf(controller);
			if (!k) return false;
			auto fi = FieldOf(k, "_lipSyncTable");
			if (!fi) return false;
			void* table = nullptr;
			try { table = il2cpp_symbols::read_field<void*>(controller, fi); }
			catch (...) { table = nullptr; }
			auto fiLips = FieldOf(k, "_lips");
			void* lips = nullptr;
			if (fiLips) try { lips = il2cpp_symbols::read_field<void*>(controller, fiLips); }
			catch (...) { lips = nullptr; }

			const int call = ++g_lipUpdateCalls;
			if (call <= 40 || (call % 240) == 0) {
				if (g_lipStateLogs++ < 500)
					Log(std::format("[v71] LipUpdate src={} mode={} song={} ctrl={} table={} lips={}",
						source, g_lastSoloVocalMode, g_lastSongId,
						ViewDiag::ptr_str(controller), LipTableInfo(table), LipListInfo(lips)));
			}
			return table != nullptr;
		}

		void Character_UpdateLip_hook(void* _this, float dt, void* mtd) {
			try {
				if (_this && g_lastSoloVocalMode == 2) LipTryInjectMvTable(_this);
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, Character_UpdateLip)(_this, dt, mtd);
		}

		void LipSyncController_UpdateLip_hook(void* _this, float dt, void* mtd) {
			try {
				const int n = g_lipUpdateCalls++;
				if (n < 10 || n % 4000 == 0)
					Log(std::format("[v84] ctrl-update #{} {}", n, LipControllerState(_this)));
			} catch (...) {}
			return HOOK_CAST_CALL(void, LipSyncController_UpdateLip)(_this, dt, mtd);
		}

		HOOK_ORIG_TYPE Character_SetAutoUpdateStop_orig;
		void Character_SetAutoUpdateStop_hook(void* _this, bool stop, void* mtd) {
			if (g_lipFlagLogs++ < 160) {
				Log(std::format("[v68] native SetAutoUpdateStop ch={} stop={} field={}",
					LipCharaId(_this), stop ? 1 : 0,
					LipReadBool(_this, "isStopUpdate") ? 1 : 0));
			}
			return HOOK_CAST_CALL(void, Character_SetAutoUpdateStop)(_this, stop, mtd);
		}

		HOOK_ORIG_TYPE Character_SetOverwriteFlag_orig;
		void Character_SetOverwriteFlag_hook(void* _this, bool flag, void* mtd) {
			if (g_lipFlagLogs++ < 160) {
				Log(std::format("[v68] native SetOverwriteFlag ch={} flag={} field={}",
					LipCharaId(_this), flag ? 1 : 0,
					LipReadBool(_this, "animationOverwrite") ? 1 : 0));
			}
			return HOOK_CAST_CALL(void, Character_SetOverwriteFlag)(_this, flag, mtd);
		}

		HOOK_ORIG_TYPE LipSyncController_SetSerious_orig;
		void LipSyncController_SetSerious_hook(void* _this, bool serious, void* mtd) {
			if (g_lipFlagLogs++ < 160) {
				Log(std::format("[v68] native SetSerious value={} field={}",
					serious ? 1 : 0,
					LipReadBool(_this, "isSerious") ? 1 : 0));
			}
			return HOOK_CAST_CALL(void, LipSyncController_SetSerious)(_this, serious, mtd);
		}

		HOOK_ORIG_TYPE LipSyncController_SetOverwrite_orig;
		void LipSyncController_SetOverwrite_hook(void* _this, bool overwrite, void* mtd) {
			if (g_lipFlagLogs++ < 160) {
				Log(std::format("[v68] native SetOverwrite value={} field={}",
					overwrite ? 1 : 0,
					LipReadBool(_this, "isOverwrite") ? 1 : 0));
			}
			return HOOK_CAST_CALL(void, LipSyncController_SetOverwrite)(_this, overwrite, mtd);
		}

		HOOK_ORIG_TYPE Character_ResetLipSync_orig;
		void Character_ResetLipSync_hook(void* _this, void* mtd) {
			if (g_lipFlagLogs++ < 160)
				Log(std::format("[v35] Character.ResetLipSync ch={} table={}",
					LipCharaId(_this), ViewDiag::ptr_str(LipTableOf(LipControllerOf(_this)))));
			return HOOK_CAST_CALL(void, Character_ResetLipSync)(_this, mtd);
		}

		HOOK_ORIG_TYPE LiveCharacterController_ResetLipSync_orig;
		void LiveCharacterController_ResetLipSync_hook(void* _this, void* mtd) {
			if (g_lipFlagLogs++ < 160)
				Log("[v35] LiveCharacterController.ResetLipSync");
			return HOOK_CAST_CALL(void, LiveCharacterController_ResetLipSync)(_this, mtd);
		}

		HOOK_ORIG_TYPE Character_Update_orig;
		void Character_Update_hook(void* _this, void* mtd) {
			static int lastMode = -2, n = 0;
			static std::unordered_set<uintptr_t> setupAttempted;
			if (_this) {
				std::lock_guard<std::mutex> lock(g_lipMutex);
				bool known = false;
				for (void* p : g_lipCharacters) if (p == _this) { known = true; break; }
				if (!known) g_lipCharacters.push_back(_this);
			}
			if (g_lastSoloVocalMode != lastMode) {
				lastMode = g_lastSoloVocalMode;
				n = 0;
				setupAttempted.clear();
			}
			const int cid = LipCharaId(_this);
			void* controller = nullptr;
			if (++n <= 10) {
				Log(std::format("[v38] Character.Update ch={} vmMode={} stop={} recorded={} overwrite={} controller={} table={}",
					cid, g_lastSoloVocalMode,
					LipReadBool(_this, "isStopUpdate") ? 1 : 0,
					LipReadBool(_this, "isRecordedAnimation") ? 1 : 0,
					LipReadBool(_this, "animationOverwrite") ? 1 : 0,
					ViewDiag::ptr_str(controller),
					ViewDiag::ptr_str(LipTableOf(controller))));
			}
			HOOK_CAST_CALL(void, Character_Update)(_this, mtd);
		}

		HOOK_ORIG_TYPE Character_LateUpdate_orig;
		void Character_LateUpdate_hook(void* _this, void* mtd) {
			static int n = 0, lastMode = -2;
			if (g_lastSoloVocalMode != lastMode) { lastMode = g_lastSoloVocalMode; n = 0; }
			HOOK_CAST_CALL(void, Character_LateUpdate)(_this, mtd);
		}

		// ---------------------------------------------------------------
		// [v71] lip diagnostics (read-only) + optional native-table fallback.
		//
		//   lip.txt = diag : log what the game itself does, change nothing.
		//   lip.txt = on   : diag + when a character's solo setup receives a
		//                    missing/empty LipSyncTable, hand it the last
		//                    usable native table cached for the same
		//                    CharacterID (the game's own data drives the
		//                    mouth - nothing is forced open/closed).
		//
		// Field names below were verified against global-metadata.dat:
		//   PRISM.Character  _lipSyncController lipSyncOffsetTime lipSyncAddTime
		//                    isStopUpdate isRecordedAnimation animationOverwrite
		//   PRISM.LipSyncController  _lipSyncTable _lips _charaID isSerious
		//                    isAlwaysSerious isSeriousCloseReverse isOverwrite
		//   PRISM.LipSyncTable  frameRate offsetFrame lastFrame datas curveData
		//   PRISM.LipData  tongue a i u e o
		//   <AllocateAsync>d__20 / <_setupAsync>d__33 / <_setupCutSceneAsync>d__37
		//                    soloLipSyncName vocalSeparatedMode
		//                    vocalSeparatedSoloIndex
		// ---------------------------------------------------------------
		int g_lipSetupLogs = 0;
		std::string g_lipMode = "off";
		// hook groups - lip.txt may name a subset so a crash can be bisected
		// without rebuilding:   diag,setup   diag,update   on,expik   ...
		bool g_lipGroupSetup = true;
		bool g_lipGroupUpdate = true;   // [v82] Character.UpdateLip drives the soloist's normal-part lips
		// [v76] the three LiveSubSequence.<*Async>d__*.MoveNext detours are the
		// proven crasher for cut-scene MVs: with only those three installed (and
		// not a single one of them ever firing) song 118 dies during MV load.
		// They stay available for bisecting but are OFF by default now.
		bool g_lipGroupAsync = false;
		bool g_lipGroupExpIk = true;   // [v87] log / optionally neutralise expression lips
		// LipSyncController.Setup(table, id, _faceAnimator) - the third argument is an
		// Animator object, and the real type of `id` is still unknown, so this group
		// stays OFF unless lip.txt names it explicitly.
		bool g_lipGroupCtrlSetup = false;
		// [v75] the cut-scene hook group is split per method: hooking all four at
		// once made MV load crash with no hook ever firing (an inline patch next
		// to another function is the classic cause), so each one is opt-in and
		// only SetLipSync - the one that carries the real information - is on.
		bool g_lipGroupCutScene = false;
		bool g_lipCsSetup = false;
		// [v76] OnEnable is now proven safe (installed together with SetLipSync it
		// never crashed), and it is where the cut scene hands out sceneCreateData -
		// the Data object that carries sharedLipSyncName / soloLipSyncName.
		bool g_lipCsEnable = true;
		bool g_lipCsReset = false;
		bool g_lipCsSet = true;

		void ParseLipGroups(const std::string& raw) {
			if (raw.find(',') == std::string::npos) return;   // no group list -> default set
			g_lipGroupSetup = g_lipGroupUpdate = g_lipGroupAsync = g_lipGroupExpIk = false;
			g_lipGroupCtrlSetup = false;
			g_lipGroupCutScene = false;
			g_lipCsSetup = g_lipCsEnable = g_lipCsReset = g_lipCsSet = false;
			size_t pos = 0;
			for (;;) {
				const size_t comma = raw.find(',', pos);
				const std::string tok = raw.substr(pos, comma == std::string::npos ? std::string::npos : comma - pos);
				if (tok == "setup") g_lipGroupSetup = true;
				else if (tok == "update") g_lipGroupUpdate = true;
				else if (tok == "async") g_lipGroupAsync = true;
				else if (tok == "expik") g_lipGroupExpIk = true;
				else if (tok == "ctrlsetup") g_lipGroupCtrlSetup = true;
				else if (tok == "cutscene") { g_lipGroupCutScene = true; g_lipCsSetup = g_lipCsEnable = g_lipCsReset = g_lipCsSet = true; }
				else if (tok == "cs-setup") g_lipCsSetup = true;
				else if (tok == "cs-enable") g_lipCsEnable = true;
				else if (tok == "cs-reset") g_lipCsReset = true;
				else if (tok == "cs-setslip") g_lipCsSet = true;
				else if (tok == "diag" || tok == "on") g_lipCsSet = true;   // safe default: SetLipSync only
				else if (tok == "nocutscene") { g_lipCsSetup = g_lipCsEnable = g_lipCsReset = g_lipCsSet = false; }
				if (comma == std::string::npos) break;
				pos = comma + 1;
			}
			g_lipGroupCutScene = g_lipCsSetup || g_lipCsEnable || g_lipCsReset || g_lipCsSet;
		}
		std::unordered_map<std::string, void*> g_lipTableBySongChara;
		std::unordered_map<std::string, std::string> g_lipNameBySongChara;
		std::unordered_map<std::string, std::string> g_lipGoodNameBySongChara;
		std::unordered_map<int, std::string> g_lipGoodNameBySong;

		// cache key: one entry per (song, character) pair so a fallback can never
		// borrow another song's lip table
		std::string LipKey(int charaId) {
			return std::format("{}|{}", g_lastSongId, charaId);
		}

		std::string Il2CppStrOf(void* s) {
			if (!s || !RunwayDump::PlausiblePtr((uintptr_t)s)) return "(null)";
			try { return reinterpret_cast<Il2CppString*>(s)->ToUtf8String(); }
			catch (...) { return "(err)"; }
		}

		std::string LipTableInfo(void* table) {
			if (!table) return "null";
			if (!RunwayDump::PlausiblePtr((uintptr_t)table)) return "badptr";
			const char* cn = RunwayDump::ClassNameOf(table);
			std::string s = std::string(cn ? cn : "?") + "@" + ViewDiag::ptr_str(table);
			if (!cn || std::string(cn) != "LipSyncTable") return s;
			int fr = RunwayDump::ReadInt(table, "frameRate");
			int off = RunwayDump::ReadInt(table, "offsetFrame");
			int last = RunwayDump::ReadInt(table, "lastFrame");
			void* datas = RunwayDump::ReadPtr(table, "datas");
			void* curve = RunwayDump::ReadPtr(table, "curveData");
			s += std::format(" fr={} off={} last={} datas={} curve={}",
				fr, off, last, RunwayDump::ArrayLength(datas), RunwayDump::ArrayLength(curve));
			return s;
		}

		// LipSyncTable usable == it is the real class and carries frame data
		bool LipTableUsable(void* table) {
			if (!table || !RunwayDump::PlausiblePtr((uintptr_t)table)) return false;
			const char* cn = RunwayDump::ClassNameOf(table);
			if (!cn || std::string(cn) != "LipSyncTable") return false;
			void* datas = RunwayDump::ReadPtr(table, "datas");
			void* curve = RunwayDump::ReadPtr(table, "curveData");
			return RunwayDump::ArrayLength(datas) > 0 || RunwayDump::ArrayLength(curve) > 0;
		}

		// [v100] frame count of a table (0 when it is not a usable table).
		int LipTableFrameCount(void* table) {
			if (!LipTableUsable(table)) return 0;
			void* datas = nullptr;
			try { datas = RunwayDump::ReadPtr(table, "datas"); } catch (...) { return 0; }
			return RunwayDump::ArrayLength(datas);
		}

		// [v100] THE bug behind "the C-centre only lips-syncs during the special
		// performance".  When a cut scene ends the game hands the soloist a
		// 1-frame placeholder table; LipTableUsable() reports that as usable
		// (ArrayLength > 0), so the injection branch below never ran and the
		// mouth stayed shut for the whole song.  A real MV table holds every
		// frame of the song (Summer/summer_fuyuko: 9634 frames = 160.6 s), so
		// demand at least two seconds of data before believing it.
		bool LipTableRich(void* table) {
			return LipTableFrameCount(table) >= 120;
		}

		// true only when the argument really is a LipSyncTable that carries no
		// frame data - never for a string/other overload's argument.
		bool LipArgIsEmptyTable(void* table) {
			if (!table) return true;
			if (!RunwayDump::PlausiblePtr((uintptr_t)table)) return false;
			const char* cn = RunwayDump::ClassNameOf(table);
			if (!cn || std::string(cn) != "LipSyncTable") return false;
			return !LipTableUsable(table);
		}

		float LipReadFloat(void* obj, const char* name) {
			const int v = obj ? RunwayDump::ReadInt(obj, name) : 0;
			union { int i; float f; } u;
			u.i = v;
			return u.f;
		}

		// current viseme values actually held in _lips (proves whether the native
		// update loop is driving the mouth at all)
		std::string LipValues(void* lips) {
			if (!lips || !RunwayDump::PlausiblePtr((uintptr_t)lips)) return "null";
			void* items = lips;
			int n = RunwayDump::ArrayLength(items);
			if (n <= 0) {
				items = RunwayDump::ReadPtr(lips, "_items");
				n = RunwayDump::ArrayLength(items);
			}
			if (!items || n <= 0) return "len=0";
			void* e0 = *(void**)(uintptr_t)RunwayDump::ArrayElem(items, 0, (int)sizeof(void*));
			if (!e0 || !RunwayDump::PlausiblePtr((uintptr_t)e0)) return std::format("len={} e0=null", n);
			return std::format("len={} a={:.2f} i={:.2f} u={:.2f} e={:.2f} o={:.2f}",
				n, LipReadFloat(e0, "a"), LipReadFloat(e0, "i"), LipReadFloat(e0, "u"),
				LipReadFloat(e0, "e"), LipReadFloat(e0, "o"));
		}

		std::string LipListInfo(void* lips) {
			if (!lips) return "null";
			if (!RunwayDump::PlausiblePtr((uintptr_t)lips)) return "badptr";
			const char* cn = RunwayDump::ClassNameOf(lips);
			int n = RunwayDump::ArrayLength(lips);
			int size = RunwayDump::ReadInt(lips, "_size");
			if (n <= 0) {
				void* items = RunwayDump::ReadPtr(lips, "_items");
				if (items) n = RunwayDump::ArrayLength(items);
			}
			return std::format("{}@{} len={} size={}", cn ? cn : "?", ViewDiag::ptr_str(lips), n, size);
		}

		std::string LipControllerState(void* controller) {
			if (!controller || !RunwayDump::PlausiblePtr((uintptr_t)controller)) return "ctrl=null";
			return std::format("charaId={} table={} lips={} serious={} alwaysSerious={} closeReverse={} overwrite={}",
				RunwayDump::ReadInt(controller, "_charaID"),
				LipTableInfo(RunwayDump::ReadPtr(controller, "_lipSyncTable")),
				LipListInfo(RunwayDump::ReadPtr(controller, "_lips")),
				LipReadBool(controller, "isSerious") ? 1 : 0,
				LipReadBool(controller, "isAlwaysSerious") ? 1 : 0,
				LipReadBool(controller, "isSeriousCloseReverse") ? 1 : 0,
				LipReadBool(controller, "isOverwrite") ? 1 : 0);
		}

		HOOK_ORIG_TYPE Character_SetupLipDiag_orig;
		void Character_SetupLipDiag_hook(void* _this, void* table, float offsetTime, float addTime, void* mtd) {
			if (g_lastSoloVocalMode != 2) return HOOK_CAST_CALL(void, Character_SetupLipDiag)(_this, table, offsetTime, addTime, mtd);
			void* use = table;
			try {
				const int cid = LipCharaId(_this);
				if (LipTableUsable(table)) {
					std::lock_guard<std::mutex> lock(g_lipMutex);
					g_lipTableBySongChara[LipKey(cid)] = table;
				} else if (g_lipMode == "on" && LipArgIsEmptyTable(table)) {
					std::lock_guard<std::mutex> lock(g_lipMutex);
					auto it = g_lipTableBySongChara.find(LipKey(cid));
					if (it != g_lipTableBySongChara.end() && LipTableUsable(it->second)) use = it->second;
				}
				if (g_lipSetupLogs++ < 120) {
					Log(std::format("[v71] SetupLip ch={} mode={} song={} in={} use={} offset={:.3f} add={:.3f}",
						cid, g_lastSoloVocalMode, g_lastSongId, LipTableInfo(table), LipTableInfo(use),
						offsetTime, addTime));
				}
			}
			catch (...) { use = table; }
			return HOOK_CAST_CALL(void, Character_SetupLipDiag)(_this, use, offsetTime, addTime, mtd);
		}

		HOOK_ORIG_TYPE LipSyncController_SetupDiag_orig;
		// real signature: Setup(LipSyncTable table, <id>, Animator _faceAnimator)
		void LipSyncController_SetupDiag_hook(void* _this, void* table, int id, void* faceAnimator, void* mtd) {
			try {
				if (g_lipSetupLogs++ < 120) {
					Log(std::format("[v71] Controller.Setup mode={} song={} in={} id={} animator={}",
						g_lastSoloVocalMode, g_lastSongId, LipTableInfo(table), id,
						ViewDiag::ptr_str(faceAnimator)));
				}
			}
			catch (...) {}
			HOOK_CAST_CALL(void, LipSyncController_SetupDiag)(_this, table, id, faceAnimator, mtd);
			try {
				if (g_lipSetupLogs <= 121)
					Log(std::format("[v71] Controller.Setup done -> {}", LipControllerState(_this)));
			}
			catch (...) {}
		}

		std::mutex g_lipSmMutex;
		std::unordered_set<std::string> g_lipSmSeen;

		void LogSoloLipName(void* sm, const char* who) {
			try {
				if (!sm || !RunwayDump::PlausiblePtr((uintptr_t)sm)) return;
				auto fName = FieldOf(KlassOf(sm), "soloLipSyncName");
				if (!fName) return;
				void* s = nullptr;
				try { s = il2cpp_symbols::read_field<void*>(sm, fName); } catch (...) { return; }
				const int mode = RunwayDump::ReadInt(sm, "vocalSeparatedMode");
				const int idx = RunwayDump::ReadInt(sm, "vocalSeparatedSoloIndex");
				const std::string name = Il2CppStrOf(s);
				const std::string key = std::format("{}|{}|{}|{}", who, name, mode, idx);
				{
					std::lock_guard<std::mutex> lock(g_lipSmMutex);
					if (!g_lipSmSeen.insert(key).second) return;
				}
				Log(std::format("[v71] {} soloLipSyncName=\"{}\" mode={} soloIndex={} song={}",
					who, name, mode, idx, g_lastSongId));
			}
			catch (...) {}
		}

		HOOK_ORIG_TYPE AllocateAsync_MoveNext_orig;
		void AllocateAsync_MoveNext_hook(void* _this, void* mtd) {
			LogSoloLipName(_this, "AllocateAsync");
			return HOOK_CAST_CALL(void, AllocateAsync_MoveNext)(_this, mtd);
		}

		HOOK_ORIG_TYPE SetupAsync_MoveNext_orig;
		void SetupAsync_MoveNext_hook(void* _this, void* mtd) {
			LogSoloLipName(_this, "_setupAsync");
			return HOOK_CAST_CALL(void, SetupAsync_MoveNext)(_this, mtd);
		}

		HOOK_ORIG_TYPE SetupCutSceneAsync_MoveNext_orig;
		void SetupCutSceneAsync_MoveNext_hook(void* _this, void* mtd) {
			LogSoloLipName(_this, "_setupCutSceneAsync");
			return HOOK_CAST_CALL(void, SetupCutSceneAsync_MoveNext)(_this, mtd);
		}

		int LipCharacterOf(void* expressionAndIkController) {
			void* ch = RunwayDump::ReadPtr(expressionAndIkController, "_character");
			return ch ? LipCharaId(ch) : -1;
		}

		HOOK_ORIG_TYPE ExpIk_SetOverwriteLip_orig;
		void ExpIk_SetOverwriteLip_hook(void* _this, int idx, float rate, void* mtd) {
			float use = rate;
			try {
				// [v87] keep the expression system from stealing the mouth
				if (g_lipSoloLockExp && g_lastSoloVocalMode == 2) use = 0.0f;
				if (g_lipStateLogs++ < 80)
					Log(std::format("[v71] SetOverwriteLip ch={} idx={} rate={:.3f}->{:.3f} mode={}",
						LipCharacterOf(_this), idx, rate, use, g_lastSoloVocalMode));
			}
			catch (...) { use = rate; }
			return HOOK_CAST_CALL(void, ExpIk_SetOverwriteLip)(_this, idx, use, mtd);
		}

		HOOK_ORIG_TYPE ExpIk_SetResetLip_orig;
		void ExpIk_SetResetLip_hook(void* _this, int idx, float rate, void* mtd) {
			try {
				if (g_lipStateLogs++ < 80)
					Log(std::format("[v71] SetResetLip ch={} idx={} rate={:.3f} mode={}",
						LipCharacterOf(_this), idx, rate, g_lastSoloVocalMode));
			}
			catch (...) {}
			return HOOK_CAST_CALL(void, ExpIk_SetResetLip)(_this, idx, rate, mtd);
		}

		// find one specific SetupLip overload by the type name of its first parameter
		void* g_setupLipStringMi = nullptr;   // [v79] MethodInfo of SetupLip(String, float, float)
		void* FindSetupLipOverload(const char* wantFirstParam) {
			auto* k = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "Character");
			if (!k) { Log("[v71] PRISM.Character not found"); return nullptr; }
			void* iter = nullptr;
			while (auto* mi = il2cpp_class_get_methods(k, &iter)) {
				const char* mn = il2cpp_method_get_name(mi);
				if (!mn || strcmp(mn, "SetupLip") != 0) continue;
				if (il2cpp_method_get_param_count(mi) != 3) continue;
				const char* t0 = il2cpp_symbols::il2cpp_method_get_param_type_name(mi, 0);
				Log(std::format("[v71] SetupLip overload param0='{}' @ {}",
					t0 ? t0 : "?", ViewDiag::ptr_str((void*)mi->methodPointer)));
				if (t0 && strstr(t0, wantFirstParam)) {
					if (strcmp(wantFirstParam, "String") == 0) g_setupLipStringMi = mi;
					return (void*)mi->methodPointer;
				}
			}
			return nullptr;
		}

		// [v78] cut-scene lip tables are stored per character:
		//   Summer/CS_118Summer_UCS_01_03meguru_01
		//                 ^scene ^cutScene  ^^charaId(3=meguru) ^take
		// The game always loads the "first slot" one, so swap that segment for the
		// character that actually sings.  If the swapped table does not exist the
		// caller reverts to the original name.
		std::string LipIdolToken(int cid) {
			if (cid <= 0) return "";
			std::string nm;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				auto it = g_lipNameBySongChara.find(LipKey(cid));
				if (it != g_lipNameBySongChara.end()) nm = it->second;
			}
			if (nm.empty()) return "";
			const size_t slash = nm.rfind('/');
			std::string base = (slash == std::string::npos) ? nm : nm.substr(slash + 1);
			const size_t us = base.rfind('_');
			if (us != std::string::npos) base = base.substr(us + 1);
			return base;
		}

		std::string SwapCsLipName(const std::string& nm, int cid, const std::string& token) {
			if (nm.empty() || token.empty() || cid <= 0) return "";
			const size_t slash = nm.rfind('/');
			const std::string dir = (slash == std::string::npos) ? std::string() : nm.substr(0, slash + 1);
			std::string base = (slash == std::string::npos) ? nm : nm.substr(slash + 1);
			std::string tail;
			const size_t us = base.rfind('_');
			if (us != std::string::npos && base.size() - us == 3) {
				tail = base.substr(us);
				base = base.substr(0, us);
			}
			auto isAlpha = [](char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); };
			auto isDigit = [](char c) { return c >= '0' && c <= '9'; };
			size_t p = base.size();
			while (p > 0 && isAlpha(base[p - 1])) --p;
			if (p == base.size()) return "";
			size_t q = p;
			while (q > 0 && isDigit(base[q - 1])) --q;
			return dir + base.substr(0, q) + std::format("{:02d}", cid) + token + tail;
		}

		// character that is currently singing (slot -> charaId via the lineup)
		int LipSingerChara() {
			std::lock_guard<std::mutex> lock(g_lipMutex);
			const int idx = g_lastSoloPostIndex;
			if (idx >= 0 && idx < (int)g_lastPostIds.size()) return g_lastPostIds[idx];
			return -1;
		}

		// [v82] normal-part lips for the soloist.
		// The MV table for one character is  "<Alias>/<alias_lower>_<token>"
		// (Summer/summer_fuyuko, NightP/nightp_mikoto).  The token is learned from
		// the game's own table names and cached in lip-idols.txt so a solo-only run
		// can use it too.
		void LipLoadTokens() {
			g_lipTokensLoaded = true;
			FILE* f = fopen("lip-idols.txt", "r");
			if (!f) return;
			int got = 0;
			char line[128]{};
			while (fgets(line, sizeof(line), f)) {
				std::string s = line;
				const size_t eq = s.find('=');
				if (eq == std::string::npos) continue;
				std::string cidStr = s.substr(0, eq);
				std::string token = s.substr(eq + 1);
				while (!token.empty() && (token.back() == '\n' || token.back() == '\r' || token.back() == ' ')) token.pop_back();
				if (token.empty() || cidStr.empty()) continue;
				bool alpha = true;
				for (char c : token) if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'))) { alpha = false; break; }
				if (!alpha) continue;
				try { g_lipTokenByChara[std::stoi(cidStr)] = token; ++got; } catch (...) {}
			}
			fclose(f);
			// [v100] a failed/partial read must not latch - otherwise a cache
			// that is restored while the game is already running is never read.
			if (got == 0) g_lipTokensLoaded = false;
		}

		// [v100] merge the authoritative (cut-scene derived) tokens into
		// lip-idols.txt instead of overwriting the file with whatever an MV
		// happened to reveal.  Hand-added lines survive, and a wrong slot-based
		// guess can no longer wipe 18=fuyuko out of the cache.
		void LipSaveTokens() {
			std::set<std::pair<int, std::string>> merged;
			{
				FILE* f = fopen("lip-idols.txt", "r");
				if (f) {
					char line[128]{};
					while (fgets(line, sizeof(line), f)) {
						std::string s = line;
						const size_t eq = s.find('=');
						if (eq == std::string::npos) continue;
						std::string tok = s.substr(eq + 1);
						while (!tok.empty() && (tok.back() == '\n' || tok.back() == '\r' || tok.back() == ' ')) tok.pop_back();
						if (tok.empty()) continue;
						try { merged.insert({ std::stoi(s.substr(0, eq)), tok }); } catch (...) {}
					}
					fclose(f);
				}
			}
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				for (auto& kv : g_lipTokenAuthoritative) {
					std::set<std::pair<int, std::string>> rebuilt;
					for (auto& m : merged) if (m.first != kv.first) rebuilt.insert(m);
					rebuilt.insert(kv);
					merged.swap(rebuilt);
				}
			}
			std::string all;
			for (auto& kv : merged) all += std::format("{}={}\n", kv.first, kv.second);
			FILE* f = nullptr;
			if (fopen_s(&f, "lip-idols.txt", "w") == 0 && f) { fwrite(all.data(), 1, all.size(), f); fclose(f); }
		}

		void LipLearnToken(int cid, const std::string& nm) {
			if (cid <= 0 || nm.empty()) return;
			const size_t slash = nm.rfind('/');
			std::string base = (slash == std::string::npos) ? nm : nm.substr(slash + 1);
			std::string token;
			bool authoritative = false;
			if (base.rfind("CS_", 0) == 0) {
				// CS_118Summer_UCS_01_18fuyuko_01 -> drop "_01", then the digits.
				// The digits are the charaId, so this pair is trustworthy.
				const size_t us = base.rfind('_');
				if (us != std::string::npos && base.size() - us <= 3) base = base.substr(0, us);
				size_t p = base.size();
				while (p > 0 && !(base[p - 1] >= '0' && base[p - 1] <= '9')) --p;
				token = base.substr(p);
				size_t q = p;
				while (q > 0 && base[q - 1] >= '0' && base[q - 1] <= '9') --q;
				int digits = 0;
				try { digits = p > q ? std::stoi(base.substr(q, p - q)) : 0; } catch (...) { digits = 0; }
				if (digits <= 0 || token.empty()) return;
				// [v89] the digits in "CS_..._03meguru_01" are the charaId itself, so
				// this name is authoritative regardless of what <CharacterID> holds.
				cid = digits;
				authoritative = true;
			}
			else {
				// [v89] <CharacterID> on an MV character is its stage *slot*, not the
				// idol id (the game hands out summer_yuika for slot 1, summer_fuyuko for
				// slot 3, ...).  Map it through the lineup before caching, otherwise the
				// cache ends up with 1=yuika 2=kaho 3=fuyuko and every look up misses.
				int mapped = -1;
				{
					std::lock_guard<std::mutex> lock(g_lipMutex);
					if (cid < (int)g_lastPostIds.size()) mapped = g_lastPostIds[cid];
				}
				if (mapped > 0 && mapped != cid) {
					Log(std::format("[v89] lip token slot {} -> chara {} (from \"{}\")", cid, mapped, nm));
					cid = mapped;
				}
				// MV tables are "<Alias>/<alias>_<token>".  Only learn real names:
				// short stems like dyesky_c / dyesky_all are per-MV placeholders.
				const size_t us = base.rfind('_');
				if (us == std::string::npos) return;
				token = base.substr(us + 1);
				if (token.size() < 4) return;
			}
			if (token.empty() || token.size() > 24) return;
			for (char c : token) if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'))) return;
			bool changed = false;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				auto it = g_lipTokenByChara.find(cid);
				if (it == g_lipTokenByChara.end() || (it->second != token && (authoritative || it->second.size() < 4))) {
					g_lipTokenByChara[cid] = token;
					if (authoritative) g_lipTokenAuthoritative.insert({ cid, token });
					changed = true;
				}
			}
			if (changed) {
				Log(std::format("[v82] idol token chara={} = \"{}\" (from \"{}\")", cid, token, nm));
				// [v100] only cut-scene derived names are trustworthy enough to
				// persist; MV names stay in memory (see g_lipTokenAuthoritative)
				if (authoritative) LipSaveTokens();
			}
		}


		struct AdditionalLipPlan {
			int song, count, frames, offset;
			const char* asset;
			const char* const* roles;
			const int* ids;
		};
		const AdditionalLipPlan* AdditionalPlan(int song) {
			static const char* const a[] = { "asahi", "mei", "fuyuko" };
			static const int ai[] = { 17, 19, 18 };
			static const char* const c[] = { "amana", "rinze", "nichika", "hinana" };
			static const int ci[] = { 14, 12, 24, 23 };
			static const char* const n[] = { "mikoto", "hana", "mamimi", "madoka", "mano", "chiyuki", "mei", "natsuha" };
			static const int ni[] = { 25, 27, 5, 21, 1, 16, 19, 13 };
			static const AdditionalLipPlan plans[] = {
				{ 41, 3, 6357, 0, "anramp_asahi", a, ai },
				{ 148, 4, 9991, 8, "clover_amana", c, ci },
				{ 167, 8, 9406, 10, "nightp_mikoto", n, ni },
			};
			for (const auto& p : plans) if (p.song == song) return &p;
			return nullptr;
		}
		bool IsAdditionalSongSinger(int song, int cid) {
			const auto* p = AdditionalPlan(song);
			if (!p) return false;
			for (int i = 0; i < p->count; ++i) if (p->ids[i] == cid) return true;
			return false;
		}
		std::string AdditionalSongToken(int song, int cid) {
			const auto* p = AdditionalPlan(song);
			if (p) for (int i = 0; i < p->count; ++i) if (p->ids[i] == cid) return p->roles[i];
			return "";
		}

		std::string LipMvTableNameFor(int cid) {
			if (cid <= 0 || g_lastMvSceneName.empty()) return "";
			std::string token;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				if (!g_lipTokensLoaded) LipLoadTokens();
				auto it = g_lipTokenByChara.find(cid);
				if (it != g_lipTokenByChara.end()) token = it->second;
			}
			const auto additionalToken = AdditionalSongToken(g_lastMvSongId, cid);
			if (!additionalToken.empty()) token = additionalToken;
			if (token.empty()) return "";
			std::string alias = g_lastMvSceneName;
			const size_t us = alias.find('_');
			if (us != std::string::npos) alias = alias.substr(us + 1);
			if (alias.empty()) return "";
			std::string lower = alias;
			for (auto& c : lower) if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
			return alias + "/" + lower + "_" + token;
		}

		std::unordered_set<void*> g_csCharacters;   // cut-scene cast: never inject MV tables
		std::unordered_map<void*, int> g_mvInjectTries;

		// <CharacterID> on the component can hold the *slot* number, so the
		// controller's own _charaID is the trustworthy idol id.
		int LipCtlCharaId(void* controller) {
			if (!controller) return -1;
			try { return RunwayDump::ReadInt(controller, "_charaID"); } catch (...) { return -1; }
		}

		void LipTryInjectMvTable(void* character) {
			if (!character) return;
			int tries = 0;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				tries = ++g_mvInjectTries[character];
			}
			const bool verbose = (tries <= 3);
			void* controller = LipControllerOf(character);
			void* table = controller ? LipTableOf(controller) : nullptr;
			const bool usable = LipTableUsable(table);
			const int cidSlot = LipCharaId(character);
			const int cidCtl = LipCtlCharaId(controller);
			const int cid = cidCtl > 0 ? cidCtl : cidSlot;
			const int singer = LipSingerChara();
			std::string token;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				auto it = g_lipTokenByChara.find(cid);
				if (it != g_lipTokenByChara.end()) token = it->second;
			}
			const std::string name = LipMvTableNameFor(cid);
			if (verbose) {
				auto ps = [](void* p) { return p ? std::format("0x{:x}", (uintptr_t)p) : std::string("null"); };
				Log(std::format("[v84] eval slot={} cid={} ctrl={} table={} usable={} singer={} scene=\"{}\" token=\"{}\" name=\"{}\" mode={} mi={}",
					cidSlot, cid, ps(controller), ps(table), usable ? 1 : 0, singer,
					g_lastMvSceneName, token, name, g_lipMode, g_setupLipStringMi ? 1 : 0));
			}
			if (!g_setupLipStringMi || g_lipMode != "on") return;
			if (!controller || usable) return;
			if (cid <= 0 || singer <= 0 || cid != singer) return;
			if (name.empty()) return;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				if (g_csCharacters.count(character)) return;
			}
			if (tries > 46 || (tries > 1 && (tries - 1) % 15 != 0)) return;   // throttled retries
			Log(std::format("[v83] normal-part lip table \"{}\" -> chara={} (try {})", name, cid, tries));
			// call through the MethodInfo so this does not depend on where the
			// string-overload detour happens to be declared in this file
			auto* mi = (MethodInfo*)g_setupLipStringMi;
			if (mi && mi->methodPointer) {
				auto fn = (void(*)(void*, void*, float, float, void*))mi->methodPointer;
				fn(character, il2cpp_string_new(name.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
			}
			try {
				void* t = LipTableOf(LipControllerOf(character));
				Log(std::format("[v83]   result {} usable={}", LipControllerState(LipControllerOf(character)),
					LipTableUsable(t) ? 1 : 0));
			}
			catch (...) {}
		}

		// ---------------------------------------------------------------
		// [v85] solo MVs have no lip update at all.
		//
		//   In vocal-separated solo mode the game never calls
		//   Character.UpdateLip and never hands the MV characters a lip
		//   table, so nothing moves outside the special performance.
		//   So we (a) give the soloist her own MV table and (b) run
		//   LipSyncController.UpdateLip ourselves once per frame, using the
		//   timeline delta that LiveSubSequence.ProcessTime receives.
		void* g_lccInstance = nullptr;          // PRISM.LiveCharacterController
		void* g_lipDriveChars = nullptr;        // last seen _characters array
		std::unordered_set<void*> g_lipInjectTried;
		std::unordered_set<void*> g_lipDriving;
		float g_lipLastTime = -1.0f;
		int g_lipDriveLogs = 0;
		int g_lipDriveTicks = 0;
		int g_lipLiveWrites = 0;                // [v101] lip-live.csv row counter
		int g_csActive = 0;                     // >0 while a cut scene is enabled
		void LipSoloDrive(float time);

		// Ordinary MVs update their owning LiveScene every frame; ProcessTime
		// may be reserved for sub-sequences and is not sufficient by itself.
		int g_sceneLipDiag = 0;
		HOOK_ORIG_TYPE LiveScene_Update_orig;
		void LiveScene_Update_hook(void* scene, void* mtd) {
			HOOK_CAST_CALL(void, LiveScene_Update)(scene, mtd);
			try {
				if (!scene || !g_lastStartData || g_lastSoloVocalMode != 2 ||
					(g_lastMvSongId != 41 && g_lastMvSongId != 148)) return;
				void* data = RunwayDump::ReadPtr(scene, "liveMVStartData");
				if (!(g_sceneLipDiag & 1)) {
					g_sceneLipDiag |= 1;
					Log(std::format("[scene-lips] update song={} dataPresent={} dataMatches={}",
						g_lastMvSongId, data ? 1 : 0, data == g_lastStartData ? 1 : 0));
				}
				if (data != g_lastStartData) return;
				void* lcc = RunwayDump::ReadPtr(scene, "liveCharacterController");
				void* timeline = RunwayDump::ReadPtr(scene, "_timelineController");
				if (!lcc || !timeline || !RunwayDump::PlausiblePtr((uintptr_t)lcc) ||
					!RunwayDump::PlausiblePtr((uintptr_t)timeline)) return;
				static MethodInfo* timeMi = nullptr;
				static int timeKind = 0;
				if (!timeMi) {
					auto* klass = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "TimelineController");
					timeMi = klass ? il2cpp_class_get_method_from_name(klass, "get_time", 0) : nullptr;
					if (timeMi && timeMi->methodPointer) {
						auto type = il2cpp_method_get_return_type(timeMi);
						const char* name = type ? il2cpp_type_get_name(type) : nullptr;
						if (name && strcmp(name, "System.Single") == 0) timeKind = 1;
						else if (name && strcmp(name, "System.Double") == 0) timeKind = 2;
						Log(std::format("[scene-lips] timeline return={}", name ? name : "unknown"));
					}
				}
				if (!timeMi || !timeMi->methodPointer || !timeKind) return;
				float time = timeKind == 1
					? ((float(*)(void*, void*))timeMi->methodPointer)(timeline, timeMi)
					: (float)((double(*)(void*, void*))timeMi->methodPointer)(timeline, timeMi);
				if (!(time >= 0.0f && time < 6000.0f)) return;
				if (!(g_sceneLipDiag & 2)) {
					g_sceneLipDiag |= 2;
					Log(std::format("[scene-lips] controller acquired song={} time={:.3f}", g_lastMvSongId, time));
				}
				g_lccInstance = lcc;
				LipSoloDrive(time);
			} catch (...) {}
		}
		HOOK_ORIG_TYPE LiveSubSequence_ProcessTime_orig;
		void LiveSubSequence_ProcessTime_hook(void* _this, float time, void* mtd) {
			// During the special insert, apply solo mouth after the game updates the scene.
			if (g_lastMvSongId == 118 && g_lastSoloVocalMode == 2 && time >= 80.8f && time <= 103.0f) {
				HOOK_CAST_CALL(void, LiveSubSequence_ProcessTime)(_this, time, mtd);
				try { LipSoloDrive(time); } catch (...) {}
				return;
			}
			if (g_lastMvSongId != 41 && g_lastMvSongId != 148) {
				try { LipSoloDrive(time); } catch (...) {}
			}
			return HOOK_CAST_CALL(void, LiveSubSequence_ProcessTime)(_this, time, mtd);
		}

		HOOK_ORIG_TYPE LiveCharacterController_get_characters_orig;
		void* LiveCharacterController_get_characters_hook(void* _this, void* mtd) {
			try {
				if (_this && RunwayDump::PlausiblePtr((uintptr_t)_this)) g_lccInstance = _this;
			} catch (...) {}
			return HOOK_CAST_CALL(void*, LiveCharacterController_get_characters)(_this, mtd);
		}

		// idol id for a stage slot, using the lineup the solo-map hook stored
		int LipCharaFromSlot(int slot) {
			std::lock_guard<std::mutex> lock(g_lipMutex);
			if (slot >= 0 && slot < (int)g_lastPostIds.size()) return g_lastPostIds[slot];
			return -1;
		}

		int g_lipNextInjectTick = 0;
		int g_lipInjectCount = 0;
		std::unordered_map<void*, void*> g_lipInjectedTable;   // character -> table we installed

		void LipSoloConfig() {
			int ow = 0, lk = 0, mg = 0, dc = 1;
			FILE* f = fopen("lip-solo.txt", "r");
			if (f) {
				char line[160]{};
				while (fgets(line, sizeof(line), f)) {
					std::string s = line;
					const size_t eq = s.find('=');
					if (eq == std::string::npos) continue;
					std::string k = s.substr(0, eq), v = s.substr(eq + 1);
					while (!k.empty() && (k.back() == ' ' || k.back() == '\t')) k.pop_back();
					while (!v.empty() && (v.back() == ' ' || v.back() == '\t' || v.back() == '\r' || v.back() == '\n')) v.pop_back();
					if (k == "overwrite") ow = (v == "1" || v == "true") ? 1 : 0;
					else if (k == "lockexpik") lk = (v == "1" || v == "true") ? 1 : 0;
					else if (k == "merge") mg = (v == "1" || v == "true") ? 1 : 0;
					else if (k == "drivecs") dc = (v == "1" || v == "true") ? 1 : 0;
				}
				fclose(f);
			}
			g_lipSoloOverwrite = ow;
			g_lipSoloLockExp = lk;
			g_lipSoloMerge = mg;
			g_lipSoloDriveCs = dc;
		}

		std::string LipTok(int cid) {
			std::lock_guard<std::mutex> lock(g_lipMutex);
			auto it = g_lipTokenByChara.find(cid);
			return it == g_lipTokenByChara.end() ? std::string() : it->second;
		}

		// ---------------------------------------------------------------
		// [v88] the MV table ("Summer/summer_fuyuko") is authored for the
		// *divided* arrangement, so it only has mouth data for the lines that
		// character sings there.  A solo run needs the whole song, so probe
		// for a solo / all-singer variant and report which ones exist.
		int g_lipProbeDone = 0;
		// [v100] character -> the table whose data we already merged into it.
		// Keyed by table pointer so a table swapped in by a cut scene is
		// merged again, while the same table is never merged twice.
		std::unordered_map<void*, void*> g_lipMergedTable;
		// [v100] set while a special performance owns the lips; the tick after
		// it ends rebuilds the soloist's table from scratch.
		int g_lipCsSeen = 0;

		void LipProbeTables(void* character, int cid) {
			if (!character || cid <= 0) return;
			const std::string base = LipMvTableNameFor(cid);
			std::string alias = g_lastMvSceneName;
			const size_t us = alias.find('_');
			if (us != std::string::npos) alias = alias.substr(us + 1);
			if (alias.empty()) return;
			std::string lower = alias;
			for (auto& c : lower) if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
			const std::string token = LipTok(cid);
			const std::string dir = alias + "/";
			std::vector<std::string> cands;
			if (!base.empty()) {
				cands.push_back(base + "_solo");
				cands.push_back(base + "_all");
				cands.push_back(base + "_full");
				cands.push_back(base + "_vocal");
				cands.push_back(base + "_01");
				cands.push_back(base + "_1");
			}
			cands.push_back(dir + lower + "_solo");
			cands.push_back(dir + lower + "_all");
			cands.push_back(dir + lower + "_full");
			cands.push_back(dir + lower + "_solo_01");
			cands.push_back(dir + lower + "_all_01");
			if (!token.empty()) {
				cands.push_back(dir + lower + "_solo_" + token);
				cands.push_back(dir + lower + "_" + token + "_solo");
				cands.push_back(dir + lower + "_all_" + token);
				cands.push_back(dir + lower + "_vocal_" + token);
				cands.push_back(dir + lower + "_" + token + "_vocal");
				cands.push_back(dir + g_lastMvSceneName + "_" + token);
				cands.push_back(dir + g_lastMvSceneName + "_solo_" + token);
			}
			auto* smi = (MethodInfo*)g_setupLipStringMi;
			if (!smi || !smi->methodPointer) return;
			auto fn = (void(*)(void*, void*, float, float, void*))smi->methodPointer;
			Log(std::format("[v90] probing solo/all lip tables for chara={} (base \"{}\")", cid, base));
			int found = 0;
			for (auto& n : cands) {
				// A missing table makes Character.SetupLip throw a managed
				// exception, so every attempt needs its own guard - otherwise the
				// first miss aborts the whole probe.
				bool threw = false;
				try {
					fn(character, il2cpp_string_new(n.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
				}
				catch (...) { threw = true; }
				std::string info;
				if (threw) info = "missing (threw)";
				else {
					try {
						void* pctrl = LipControllerOf(character);
						void* ptable = pctrl ? LipTableOf(pctrl) : nullptr;
						const bool ok = LipTableUsable(ptable);
						if (ok) ++found;
						info = std::format("usable={} {}", ok ? 1 : 0, LipTableInfo(ptable));
					}
					catch (...) { info = "eval-threw"; }
				}
				Log(std::format("[v90]   \"{}\" -> {}", n, info));
				// a failed load must not leave the singer without her table
				if (threw && !base.empty()) {
					try { fn(character, il2cpp_string_new(base.c_str()), 0.0f, 0.0f, g_setupLipStringMi); } catch (...) {}
				}
			}
			Log(std::format("[v90] probe summary: {} candidate(s) usable", found));
			if (!base.empty()) {
				bool restored = false;
				try {
					fn(character, il2cpp_string_new(base.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
					restored = true;
				}
				catch (...) { restored = false; }
				void* ctrl = nullptr;
				try { ctrl = LipControllerOf(character); } catch (...) {}
				Log(std::format("[v90]   restored \"{}\" ok={} usable={} {}", base, restored ? 1 : 0,
					(ctrl && LipTableUsable(LipTableOf(ctrl))) ? 1 : 0, LipTableInfo(ctrl ? LipTableOf(ctrl) : nullptr)));
			}
		}


		// ---------------------------------------------------------------
		// [v91] data scout: the solo arrangement has no lip table at all
		// (v90 probe: 18 candidates, all "missing"), so the only way to give
		// the soloist real lips is to synthesise one.  The divided-arrangement
		// tables of the *same song* together cover the whole timeline (whoever
		// sings a line owns the data for that line), so merging them frame by
		// frame should approximate a "everybody sings" table.
		// This step only inspects - it never writes.
		int g_lipScoutDone = 0;

		std::vector<int> LipLineupIds() {
			std::lock_guard<std::mutex> lock(g_lipMutex);
			return g_lastPostIds;
		}

		std::string LipScoutSample(void* datas, int from, int count, int stride) {
			std::string s;
			for (int i = from; i < from + count; ++i) {
				const uintptr_t p = RunwayDump::ArrayElem(datas, i, stride);
				float f = 0.0f;
				try { f = *reinterpret_cast<float*>(p); } catch (...) {}
				s += std::format("{:.2f} ", f);
			}
			return s;
		}

		void LipScoutTables(void* character, int singerCid) {
			if (!character) return;
			auto* mi = (MethodInfo*)g_setupLipStringMi;
			if (!mi || !mi->methodPointer) return;
			auto fn = (void(*)(void*, void*, float, float, void*))mi->methodPointer;
			const std::string base = LipMvTableNameFor(singerCid);
			const std::vector<int> ids = LipLineupIds();
			Log(std::format("[v91] scout start singer={} lineup={} base=\"{}\"", singerCid, (int)ids.size(), base));
			for (int id : ids) {
				const std::string name = LipMvTableNameFor(id);
				if (name.empty()) { Log(std::format("[v91]   chara={} -> no name (token missing)", id)); continue; }
				bool threw = false;
				try { fn(character, il2cpp_string_new(name.c_str()), 0.0f, 0.0f, g_setupLipStringMi); }
				catch (...) { threw = true; }
				if (threw) { Log(std::format("[v91]   chara={} \"{}\" -> missing (threw)", id, name)); continue; }
				void* ctrl = nullptr;
				void* table = nullptr;
				try { ctrl = LipControllerOf(character); table = ctrl ? LipTableOf(ctrl) : nullptr; } catch (...) {}
				if (!LipTableUsable(table)) {
					Log(std::format("[v91]   chara={} \"{}\" -> no data {}", id, name, LipTableInfo(table)));
					continue;
				}
				void* datas = nullptr;
				void* curve = nullptr;
				try { datas = RunwayDump::ReadPtr(table, "datas"); } catch (...) {}
				try { curve = RunwayDump::ReadPtr(table, "curveData"); } catch (...) {}
				const int n = RunwayDump::ArrayLength(datas);
				const int nc = RunwayDump::ArrayLength(curve);
				const char* dc = datas ? RunwayDump::ClassNameOf(datas) : nullptr;
				const char* cc = curve ? RunwayDump::ClassNameOf(curve) : nullptr;
				Log(std::format("[v91]   chara={} \"{}\" datasClass={} len={} curveClass={} curveLen={} {}",
					id, name, dc ? dc : "?", n, cc ? cc : "?", nc, LipTableInfo(table)));
				const int stride = 4;      // float[] - confirmed by datasClass
				if (n > 64) {
					Log("[v91]     head    : " + LipScoutSample(datas, 0, 24, stride));
					Log("[v91]     mid3000 : " + LipScoutSample(datas, 3000, 24, stride));
					Log("[v91]     tail    : " + LipScoutSample(datas, n - 16, 16, stride));
				}
			}
			if (!base.empty()) {
				try { fn(character, il2cpp_string_new(base.c_str()), 0.0f, 0.0f, g_setupLipStringMi); } catch (...) {}
			}
			void* ctrl = nullptr;
			void* table = nullptr;
			try { ctrl = LipControllerOf(character); table = ctrl ? LipTableOf(ctrl) : nullptr; } catch (...) {}
			Log(std::format("[v91] scout done, restored usable={} {}", LipTableUsable(table) ? 1 : 0, LipTableInfo(table)));
		}

		// ---------------------------------------------------------------
		// [v92/v93] merge the divided-arrangement tables into one "everybody sings"
		// table and write it back into the soloist's own table.
		//
		//   PRISM.LipData = 7 float fields (tongue, a, i, u, e, o, db)
		//   LipData is a *class*, so "LipData[]" is a reference array: 8 bytes per
		//   element, each pointing at a heap object whose fields start at +0x10
		//   (klass + monitor).  Writing 28 contiguous bytes per element straight
		//   into the array (v92) overran the array and crashed the game.
		const int kLipFloats = 7;
		const int kLipArrayDataOffset = 0x20;   // first element slot
		const int kLipRefStride = 8;            // reference array element size
		const int kLipObjFieldOffset = 0x10;    // klass + monitor

		// every element of "datas" must be a pointer to a real LipData object;
		// if that does not hold we refuse to touch anything (no blind writes).
		bool LipDatasIsRefArray(void* datas, std::string* why) {
			if (!datas) { if (why) *why = "datas null"; return false; }
			for (int i = 0; i < 3; ++i) {
				const uintptr_t slot = (uintptr_t)datas + kLipArrayDataOffset + (size_t)i * kLipRefStride;
				void* obj = *(void**)slot;
				if (!obj || !RunwayDump::PlausiblePtr((uintptr_t)obj)) {
					if (why) *why = std::format("element {} is not a pointer", i);
					return false;
				}
				const char* cn = RunwayDump::ClassNameOf(obj);
				if (!cn || std::string(cn) != "LipData") {
					if (why) *why = std::format("element {} class={}", i, cn ? cn : "?");
					return false;
				}
			}
			return true;
		}

		float* LipElem(void* datas, int i) {
			const uintptr_t slot = (uintptr_t)datas + kLipArrayDataOffset + (size_t)i * kLipRefStride;
			void* obj = *(void**)slot;
			if (!obj || !RunwayDump::PlausiblePtr((uintptr_t)obj)) return nullptr;
			return (float*)((char*)obj + kLipObjFieldOffset);
		}

		std::string LipFrameText(const float* f) {
			if (!f) return "(null)";
			std::string s;
			for (int i = 0; i < kLipFloats; ++i) s += std::format("{:.3f} ", f[i]);
			return s;
		}


		void LipMergeTables(void* character, int singerCid) {
			if (!character) return;
			auto* mi = (MethodInfo*)g_setupLipStringMi;
			if (!mi || !mi->methodPointer) return;
			auto fn = (void(*)(void*, void*, float, float, void*))mi->methodPointer;
			const std::string base = LipMvTableNameFor(singerCid);
			if (base.empty()) { Log("[v92] abort: singer has no MV table name"); return; }
			const std::vector<int> ids = LipLineupIds();
			std::vector<std::vector<float>> frames;
			std::vector<std::string> names;
			int ownIdx = -1;
			int frameCount = 0;
			for (int id : ids) {
				const std::string name = LipMvTableNameFor(id);
				if (name.empty()) continue;
				bool threw = false;
				try { fn(character, il2cpp_string_new(name.c_str()), 0.0f, 0.0f, g_setupLipStringMi); }
				catch (...) { threw = true; }
				if (threw) { Log(std::format("[v92]   \"{}\" -> missing", name)); continue; }
				void* ctrl = nullptr;
				void* table = nullptr;
				try { ctrl = LipControllerOf(character); table = ctrl ? LipTableOf(ctrl) : nullptr; } catch (...) {}
				if (!LipTableUsable(table)) { Log(std::format("[v92]   \"{}\" -> no data", name)); continue; }
				void* datas = nullptr;
				try { datas = RunwayDump::ReadPtr(table, "datas"); } catch (...) {}
				const int n = RunwayDump::ArrayLength(datas);
				if (n <= 0) { Log(std::format("[v92]   \"{}\" -> empty datas", name)); continue; }
				if (frameCount == 0) frameCount = n;
				if (n != frameCount) {
					Log(std::format("[v92]   \"{}\" len={} != {} -> skip", name, n, frameCount));
					continue;
				}
				std::vector<float> buf((size_t)n * kLipFloats, 0.0f);
				bool readAll = true;
				for (int i = 0; i < n; ++i) {
					const float* e = LipElem(datas, i);
					if (!e) { readAll = false; break; }
					for (int k = 0; k < kLipFloats; ++k) buf[(size_t)i * kLipFloats + k] = e[k];
				}
				if (!readAll) { Log(std::format("[v93]   \"{}\" -> element read failed", name)); continue; }
				frames.push_back(std::move(buf));
				names.push_back(name);
				if (name == base && ownIdx < 0) ownIdx = (int)frames.size() - 1;
				Log(std::format("[v92]   cached \"{}\" len={}{}", name, n, name == base ? "  <- singer" : ""));
			}
			// the singer's own table is the write target
			bool restored = false;
			try { fn(character, il2cpp_string_new(base.c_str()), 0.0f, 0.0f, g_setupLipStringMi); restored = true; }
			catch (...) { restored = false; }
			void* ctrl = nullptr;
			void* table = nullptr;
			void* datas = nullptr;
			try {
				ctrl = LipControllerOf(character);
				table = ctrl ? LipTableOf(ctrl) : nullptr;
				datas = table ? RunwayDump::ReadPtr(table, "datas") : nullptr;
			}
			catch (...) {}
			const int n = RunwayDump::ArrayLength(datas);
			if (!restored || !LipTableUsable(table) || n <= 0 || n != frameCount) {
				Log(std::format("[v92] abort: restored={} usable={} len={} frames={} cached={}",
					restored ? 1 : 0, LipTableUsable(table) ? 1 : 0, n, frameCount, (int)frames.size()));
				return;
			}
			std::string why;
			if (!LipDatasIsRefArray(datas, &why)) {
				Log(std::format("[v94] abort: datas layout unexpected ({})", why));
				return;
			}
			if (ownIdx < 0) {
				Log(std::format("[v94] abort: singer table \"{}\" not in the cached set", base));
				return;
			}
			const int tableCount = (int)frames.size();
			// 1) per-frame winner, the singer's own table included: in the divided
			//    arrangement she wins every frame she actually sings, so those frames
			//    stay untouched instead of being overwritten by somebody else's row.
			std::vector<int> winner((size_t)frameCount, ownIdx);
			std::vector<float> winScore((size_t)frameCount, 0.0f);
			for (int i = 0; i < frameCount; ++i) {
				int best = ownIdx;
				float bestScore = -1.0f;
				for (int t = 0; t < tableCount; ++t) {
					const float* p = frames[t].data() + (size_t)i * kLipFloats;
					float score = 0.0f;
					for (int k = 1; k <= 5; ++k) score += p[k];        // a i u e o
					if (score > bestScore) { bestScore = score; best = t; }
				}
				winner[i] = best;
				winScore[i] = bestScore;
			}
			// 2) majority filter: one frame flickering between two idols is exactly
			//    what made the mouth alternate between singing and expression.
			const int kWin = 7;
			std::vector<int> smooth(winner);
			for (int i = 0; i < frameCount; ++i) {
				const int lo = (i - kWin < 0) ? 0 : i - kWin;
				const int hi = (i + kWin >= frameCount) ? frameCount - 1 : i + kWin;
				int votes[16] = {0};
				for (int j = lo; j <= hi; ++j) {
					const int w = winner[(size_t)j];
					if (w >= 0 && w < 16) ++votes[w];
				}
				int pick = ownIdx;
				int bestVotes = -1;
				for (int t = 0; t < tableCount && t < 16; ++t) {
					if (votes[t] > bestVotes) { bestVotes = votes[t]; pick = t; }
				}
				smooth[(size_t)i] = pick;
			}
			// 3) only frames whose winner is somebody else get written
			Log(std::format("[v94] merging {} table(s) into \"{}\" ({} frames, singer idx={})",
				tableCount, base, frameCount, ownIdx));
			if (frameCount > 3000) Log(std::format("[v94]   before frame 3000: {}", LipFrameText(LipElem(datas, 3000))));
			int copied = 0;
			int kept = 0;
			int missing = 0;
			int switched = 0;
			for (int i = 0; i < frameCount; ++i) {
				if (smooth[(size_t)i] == ownIdx || winScore[(size_t)i] <= 0.02f) { ++kept; continue; }
				float* d = LipElem(datas, i);
				if (!d) { ++missing; continue; }
				const float* src = frames[smooth[(size_t)i]].data() + (size_t)i * kLipFloats;
				for (int k = 0; k < kLipFloats; ++k) d[k] = src[k];
				++copied;
				if (i > 0 && smooth[(size_t)(i - 1)] != smooth[(size_t)i]) ++switched;
			}
			Log(std::format("[v94] merged: frames={} filled={} kept={} missing={} switchPoints={}",
				frameCount, copied, kept, missing, switched));
			if (frameCount > 3000) Log(std::format("[v94]   after  frame 3000: {}", LipFrameText(LipElem(datas, 3000))));
			if (frameCount > 6000) Log(std::format("[v94]   after  frame 6000: {}", LipFrameText(LipElem(datas, 6000))));
		}

		// ---------------------------------------------------------------
		// [v95] diagnostics: print what every table actually looks like over the
		// whole timeline, so we can tell "singing lip data" apart from the
		// "expression lip data" the same table carries for the lines its owner
		// does not sing.
		void LipAnalyzeTables(void* character, int singerCid) {
			if (!character) return;
			auto* mi = (MethodInfo*)g_setupLipStringMi;
			if (!mi || !mi->methodPointer) return;
			auto fn = (void(*)(void*, void*, float, float, void*))mi->methodPointer;
			const std::string base = LipMvTableNameFor(singerCid);
			if (base.empty()) { Log("[v95] abort: no table name"); return; }
			const std::vector<int> ids = LipLineupIds();
			std::vector<std::vector<float>> frames;
			std::vector<std::string> names;
			int frameCount = 0;
			for (int id : ids) {
				const std::string name = LipMvTableNameFor(id);
				if (name.empty()) continue;
				bool threw = false;
				try { fn(character, il2cpp_string_new(name.c_str()), 0.0f, 0.0f, g_setupLipStringMi); }
				catch (...) { threw = true; }
				if (threw) { Log(std::format("[v95]   \"{}\" -> missing", name)); continue; }
				void* ctrl = nullptr;
				void* table = nullptr;
				try { ctrl = LipControllerOf(character); table = ctrl ? LipTableOf(ctrl) : nullptr; } catch (...) {}
				if (!LipTableUsable(table)) { Log(std::format("[v95]   \"{}\" -> no data", name)); continue; }
				void* datas = nullptr;
				try { datas = RunwayDump::ReadPtr(table, "datas"); } catch (...) {}
				const int n = RunwayDump::ArrayLength(datas);
				if (n <= 0) continue;
				if (frameCount == 0) frameCount = n;
				if (n != frameCount) { Log(std::format("[v95]   \"{}\" len={} != {}", name, n, frameCount)); continue; }
				std::vector<float> buf((size_t)n * kLipFloats, 0.0f);
				bool readAll = true;
				for (int i = 0; i < n; ++i) {
					const float* e = LipElem(datas, i);
					if (!e) { readAll = false; break; }
					for (int k = 0; k < kLipFloats; ++k) buf[(size_t)i * kLipFloats + k] = e[k];
				}
				if (!readAll) continue;
				frames.push_back(std::move(buf));
				names.push_back(name);
				Log(std::format("[v95]   cached \"{}\"{}", name, name == base ? "  <- singer" : ""));
			}
			if (frames.empty() || frameCount <= 0) { Log("[v95] abort: nothing cached"); return; }
			const int tc = (int)frames.size();
			// per-table statistics: how much of the timeline is "strong" (real singing)
			for (int t = 0; t < tc; ++t) {
				int strong = 0, weak = 0, silent = 0;
				float mx = 0.0f;
				double sum = 0.0;
				double dbMax = -1e9;
				double dbMin = 1e9;
				int dbUnique = 0;
				float lastDb = 1e9f;
				bool dbSorted = true;
				for (int i = 0; i < frameCount; ++i) {
					const float* p = frames[t].data() + (size_t)i * kLipFloats;
					float sc = 0.0f;
					for (int k = 1; k <= 5; ++k) sc += p[k];
					sum += sc;
					if (sc > mx) mx = sc;
					if (sc >= 0.5f) ++strong;
					else if (sc > 0.02f) ++weak;
					else ++silent;
					const float db = p[6];
					if (db > dbMax) dbMax = db;
					if (db < dbMin) dbMin = db;
					if (db != lastDb) { ++dbUnique; lastDb = db; }
					if (i > 0) {
						const float prevDb = frames[t][(size_t)(i - 1) * kLipFloats + 6];
						if (db < prevDb - 0.001f) dbSorted = false;
					}
				}
				Log(std::format("[v95] stat \"{}\" strong(>=0.5)={} weak={} silent={} max={:.2f} avg={:.3f} db[{:.1f}..{:.1f}] dbUnique={} mono={}",
					names[t], strong, weak, silent, mx, sum / frameCount, dbMin, dbMax, dbUnique, dbSorted ? 1 : 0));
			}
			// timeline matrix, one row per second of song
			const int step = 60;
			std::string hdr = "[v95] frame ";
			for (int t = 0; t < tc; ++t) hdr += std::format("{:>8}", names[t].substr(names[t].rfind('_') + 1).substr(0, 7));
			Log(hdr);
			for (int i = 0; i < frameCount; i += step) {
				std::string row = std::format("[v95] {:>6} ", i);
				for (int t = 0; t < tc; ++t) {
					const float* p = frames[t].data() + (size_t)i * kLipFloats;
					float sc = 0.0f;
					for (int k = 1; k <= 5; ++k) sc += p[k];
					row += std::format("{:>8.2f}", sc);
				}
				Log(row);
			}
		}

		// [v96] collect every lineup table's raw LipData into memory.
		bool LipCollectTables(void* character, const std::string& base,
			std::vector<std::vector<float>>& frames, std::vector<std::string>& names,
			int& ownIdx, int& frameCount) {
			ownIdx = -1;
			frameCount = 0;
			auto* mi = (MethodInfo*)g_setupLipStringMi;
			if (!mi || !mi->methodPointer || base.empty()) return false;
			auto fn = (void(*)(void*, void*, float, float, void*))mi->methodPointer;
			const std::vector<int> ids = LipLineupIds();
			for (int id : ids) {
				const std::string name = LipMvTableNameFor(id);
				if (name.empty()) {
					// [v99] a lineup idol without a cached token is simply skipped,
					// and every line that idol sings keeps the singer's own table -
					// that is exactly how lip-idols.txt missing "3=meguru" looked.
					Log(std::format("[v99] lineup id {} has no table token (skipped)", id));
					continue;
				}
				bool threw = false;
				try { fn(character, il2cpp_string_new(name.c_str()), 0.0f, 0.0f, g_setupLipStringMi); }
				catch (...) { threw = true; }
				if (threw) { Log(std::format("[v96]   \"{}\" -> missing", name)); continue; }
				void* ctrl = nullptr;
				void* table = nullptr;
				try { ctrl = LipControllerOf(character); table = ctrl ? LipTableOf(ctrl) : nullptr; } catch (...) {}
				if (!LipTableUsable(table)) { Log(std::format("[v96]   \"{}\" -> no data", name)); continue; }
				void* datas = nullptr;
				try { datas = RunwayDump::ReadPtr(table, "datas"); } catch (...) {}
				const int n = RunwayDump::ArrayLength(datas);
				if (n <= 0) continue;
				if (frameCount == 0) frameCount = n;
				if (n != frameCount) { Log(std::format("[v96]   \"{}\" len={} != {}", name, n, frameCount)); continue; }
				std::vector<float> buf((size_t)n * kLipFloats, 0.0f);
				bool readAll = true;
				for (int i = 0; i < n; ++i) {
					const float* e = LipElem(datas, i);
					if (!e) { readAll = false; break; }
					for (int k = 0; k < kLipFloats; ++k) buf[(size_t)i * kLipFloats + k] = e[k];
				}
				if (!readAll) { Log(std::format("[v96]   \"{}\" read failed", name)); continue; }
				frames.push_back(std::move(buf));
				names.push_back(name);
				if (name == base && ownIdx < 0) ownIdx = (int)frames.size() - 1;
			}
			return !frames.empty() && frameCount > 0 && ownIdx >= 0;
		}

		// ---------------------------------------------------------------
		// [v96] every table carries lip motion for the whole song (v95: each one is
		// "strong" for 65-82% of all frames), so vowel weights cannot tell who is
		// actually singing.  LipData.db can: it is that idol's track level
		// (-96 = silent, about -9 = loud).  Per frame we therefore take the table
		// with the loudest track - that is the "who sings this line" information
		// the game itself uses - and ignore the expression-only lips of the others.
		void LipMergeByDb(void* character, int singerCid) {
			if (!character) return;
			const std::string base = LipMvTableNameFor(singerCid);
			if (base.empty()) { Log("[v96] abort: no table name"); return; }
			std::vector<std::vector<float>> frames;
			std::vector<std::string> names;
			int ownIdx = -1;
			int frameCount = 0;
			if (!LipCollectTables(character, base, frames, names, ownIdx, frameCount)) {
				Log(std::format("[v96] abort: cached={} frames={} own={}", (int)frames.size(), frameCount, ownIdx));
				return;
			}
			const int tc = (int)frames.size();
			const float kSingDb = -80.0f;          // above this the track carries voice
			// 1) loudest track per frame, with hysteresis: switching to another idol
			//    needs a clear 6 dB advantage, so two equally loud tracks cannot make
			//    the mouth flicker back and forth.
			std::vector<int> winner((size_t)frameCount, ownIdx);
			std::vector<float> winnerDb((size_t)frameCount, -1000.0f);
			std::vector<int> picked((size_t)tc, 0);
			int cur = ownIdx;
			for (int i = 0; i < frameCount; ++i) {
				int best = 0;
				float bestDb = -1000.0f;
				for (int t = 0; t < tc; ++t) {
					const float db = frames[(size_t)t][(size_t)i * kLipFloats + 6];
					if (db > bestDb) { bestDb = db; best = t; }
				}
				const float curDb = frames[(size_t)cur][(size_t)i * kLipFloats + 6];
				if (curDb <= kSingDb || bestDb > curDb + 6.0f) cur = best;
				winner[(size_t)i] = cur;
				winnerDb[(size_t)i] = frames[(size_t)cur][(size_t)i * kLipFloats + 6];
				++picked[(size_t)cur];
			}
			// 2) majority filter - in a chorus the loudest track can swap frame by frame
			const int kWin = 11;
			std::vector<int> smoothv(winner);
			for (int i = 0; i < frameCount; ++i) {
				const int lo = (i - kWin < 0) ? 0 : i - kWin;
				const int hi = (i + kWin >= frameCount) ? frameCount - 1 : i + kWin;
				int votes[16] = {0};
				for (int j = lo; j <= hi; ++j) {
					const int w = winner[(size_t)j];
					if (w >= 0 && w < 16) ++votes[w];
				}
				int pick = ownIdx;
				int bestVotes = -1;
				for (int t = 0; t < tc && t < 16; ++t) {
					if (votes[t] > bestVotes) { bestVotes = votes[t]; pick = t; }
				}
				smoothv[(size_t)i] = pick;
			}
			std::string pickLog = "[v96] picked frames:";
			for (int t = 0; t < tc; ++t) pickLog += std::format(" {}={}", names[(size_t)t].substr(names[(size_t)t].rfind('_') + 1), picked[(size_t)t]);
			Log(pickLog);
			std::string hdr = "[v96] db/frame";
			for (int t = 0; t < tc; ++t) hdr += std::format("{:>8}", names[(size_t)t].substr(names[(size_t)t].rfind('_') + 1).substr(0, 7));
			Log(hdr);
			for (int i = 0; i < frameCount; i += 300) {
				std::string row = std::format("[v96] {:>6} ", i);
				for (int t = 0; t < tc; ++t) row += std::format("{:>8.1f}", frames[(size_t)t][(size_t)i * kLipFloats + 6]);
				Log(row);
			}
			// [v99] timeline export.  "mouth" = how far the lips actually open
			// (max of a/i/u/e/o): a table that sings this line opens wide, an
			// expression-only table stays near zero - that is the discriminator
			// the vowel weights alone could not give us (v95).
			auto shortName = [](const std::string& n) {
				const size_t p = n.find_last_of('/');
				std::string s = (p == std::string::npos) ? n : n.substr(p + 1);
				if (s.rfind("summer_", 0) == 0) s = s.substr(7);
				return s;
			};
			auto mouthOf = [&](int t, int i) {
				const float* e = frames[(size_t)t].data() + (size_t)i * kLipFloats;
				float m = e[1];
				for (int k = 2; k <= 5; ++k) if (e[k] > m) m = e[k];
				return m;
			};
			std::vector<int> mouthPicked((size_t)tc, 0);
			for (int i = 0; i < frameCount; ++i) {
				int best = 0;
				float bestM = -1.0f;
				for (int t = 0; t < tc; ++t) {
					const float m = mouthOf(t, i);
					if (m > bestM) { bestM = m; best = t; }
				}
				++mouthPicked[(size_t)best];
			}
			std::string mouthLog = "[v99] mouth-widest frames:";
			for (int t = 0; t < tc; ++t) mouthLog += std::format(" {}={}", shortName(names[(size_t)t]), mouthPicked[(size_t)t]);
			Log(mouthLog);
			{
				FILE* f = nullptr;
				if (fopen_s(&f, "lip-timeline.csv", "w") == 0 && f) {
					fputs("frame,time", f);
					for (int t = 0; t < tc; ++t) {
						const std::string s = shortName(names[(size_t)t]);
						fprintf(f, ",%s_db,%s_mouth", s.c_str(), s.c_str());
					}
					fputs(",used,used_db,used_mouth\n", f);
					for (int i = 0; i < frameCount; ++i) {
						fprintf(f, "%d,%.3f", i, (double)i / 60.0);
						for (int t = 0; t < tc; ++t) {
							fprintf(f, ",%.1f,%.3f",
								(double)frames[(size_t)t][(size_t)i * kLipFloats + 6], (double)mouthOf(t, i));
						}
						const int u = smoothv[(size_t)i];
						fprintf(f, ",%s,%.1f,%.3f\n", shortName(names[(size_t)u]).c_str(),
							(double)winnerDb[(size_t)i], (double)mouthOf(u, i));
					}
					fclose(f);
					Log("[v99] wrote lip-timeline.csv");
				}
				else {
					Log("[v99] cannot write lip-timeline.csv");
				}
			}
			// segment summary - one line per steady stretch of the same source table
			{
				int segStart = 0;
				auto flushSeg = [&](int segEnd) {
					const int u = smoothv[(size_t)segStart];
					double dbSum = 0.0, mSum = 0.0;
					for (int i = segStart; i < segEnd; ++i) { dbSum += winnerDb[(size_t)i]; mSum += mouthOf(u, i); }
					const double n = (double)(segEnd - segStart);
					Log(std::format("[v99] seg {:6.2f}-{:6.2f}s {:>5.2f}s {:<8} db={:6.1f} mouth={:.3f}",
						(double)segStart / 60.0, (double)segEnd / 60.0, n / 60.0,
						shortName(names[(size_t)u]), dbSum / n, mSum / n));
				};
				for (int i = 1; i <= frameCount; ++i) {
					if (i == frameCount || smoothv[(size_t)i] != smoothv[(size_t)segStart]) {
						if (i - segStart >= 6) flushSeg(i);
						segStart = i;
					}
				}
			}
			// [v100] merge=0 (default): everything above is diagnostic only.
			// Copying the loudest track's frames into the soloist's table made her
			// mouth follow somebody else's syllables.  The v99 timeline dump shows
			// that is pointless: her own table already animates the whole song
			// (frames with db=-96 still average a 0.6 mouth), so in a vocal
			// separated solo run the right answer is simply her own table.
			if (!g_lipSoloMerge) {
				Log("[v100] merge disabled (lip-solo.txt merge=0) - soloist keeps her own table");
				return;
			}
			// 3) write the loudest track's data into the singer's table
			auto* mi = (MethodInfo*)g_setupLipStringMi;
			auto fn = (void(*)(void*, void*, float, float, void*))mi->methodPointer;
			bool restored = false;
			try { fn(character, il2cpp_string_new(base.c_str()), 0.0f, 0.0f, g_setupLipStringMi); restored = true; }
			catch (...) { restored = false; }
			void* datas = nullptr;
			void* table = nullptr;
			try {
				void* ctrl = LipControllerOf(character);
				table = ctrl ? LipTableOf(ctrl) : nullptr;
				datas = table ? RunwayDump::ReadPtr(table, "datas") : nullptr;
			}
			catch (...) {}
			std::string why;
			if (!restored || !LipTableUsable(table) || !LipDatasIsRefArray(datas, &why) || RunwayDump::ArrayLength(datas) != frameCount) {
				Log(std::format("[v96] abort write: restored={} usable={} layout={}", restored ? 1 : 0, LipTableUsable(table) ? 1 : 0, why));
				return;
			}
			const float kSilentDb = -80.0f;
			int filled = 0;
			int kept = 0;
			int silent = 0;
			int switched = 0;
			for (int i = 0; i < frameCount; ++i) {
				const int w = smoothv[(size_t)i];
				if (w == ownIdx) { ++kept; continue; }
				if (winnerDb[(size_t)i] <= kSilentDb) { ++silent; continue; }
				float* d = LipElem(datas, i);
				if (!d) continue;
				const float* src = frames[(size_t)w].data() + (size_t)i * kLipFloats;
				for (int k = 0; k < kLipFloats; ++k) d[k] = src[k];
				++filled;
				if (i > 0 && smoothv[(size_t)(i - 1)] != w) ++switched;
			}
			Log(std::format("[v96] merged by db: frames={} filled={} own={} silent={} switchPoints={}",
				frameCount, filled, kept, silent, switched));
		}

		// Only the eight singers with song-118 separated tracks use this composite.
		bool IsSummer118Singer(int cid) {
			switch (cid) { case 3: case 7: case 9: case 15: case 18: case 22: case 25: case 28: return true; default: return false; }
		}
		// Experimental song-118 table is a separate AssetBundle; never mutate native tables.
		int LipUseSummerComposite(void* character, void* controller, void* original, int cid, int slot) {
			if (g_lastMvSongId != 118 || !IsSummer118Singer(cid) || !character || !controller || !original) return false;
			if (slot < 0 || slot >= 8) return false;
			const std::string path = std::format("lip-118-main-slot-{}.bundle", slot);
			if (!std::filesystem::exists(path)) return false;
			try {
				auto klass = KlassOf(original);
				if (!klass) return false;
				auto type = il2cpp_type_get_object(il2cpp_class_get_type(klass));
				if (!type) return false;
				void* composite = LoadExternAsset(path + "::summer_fuyuko.asset", type);
				if (!composite || LipTableFrameCount(composite) != 9634 ||
					RunwayDump::ReadInt(composite, "frameRate") != 60 ||
					RunwayDump::ReadInt(composite, "offsetFrame") != 8) {
					Log("[vocal-composite] experimental table missing or invalid"); return false;
				}
				auto field = FieldOf(KlassOf(controller), "_lipSyncTable");
				if (!field) return false;
				// For reference fields il2cpp_field_set_value takes the object itself,
				// not the address of a native pointer variable (which corrupts the field).
				il2cpp_field_set_value(controller, field, composite);
				if (LipTableOf(controller) != composite) {
					il2cpp_field_set_value(controller, field, original);
					const bool restored = LipTableOf(controller) == original;
					Log(std::format("[vocal-composite] binding failed, restored={}", restored ? 1 : 0));
					return restored ? 0 : -1;
				}
				Log(std::format("[vocal-main] slot={} actor={} bound=1 {}", slot, cid, LipTableInfo(composite)));
				return 1;
			} catch (...) { Log("[vocal-composite] failed; using existing method"); return false; }
		}

		// Use the original SetupLip trampoline for background roles: bypass token
		// learning, since the table name identifies the original stage role, not
		// necessarily the idol currently occupying that role.
		extern HOOK_ORIG_TYPE Character_SetupLipName_orig;
		void Character_SetupLipName_hook(void* _this, void* name, float offsetTime, float addTime, void* mtd);
		struct SummerExpressionSlot { void* character = nullptr; void* controller = nullptr; void* table = nullptr; int retryAt = 0; };
		SummerExpressionSlot g_summerExpressionSlots[8];
		void* g_summerExpressionArray = nullptr;
		// Restore the centre's native special table when the last lyric ends.
		void* g_summerNativeHead = nullptr;
		std::string g_summerNativeHeadName;
		float g_summerNativeHeadOffset = 0.0f, g_summerNativeHeadAdd = 0.0f;
		bool g_summerNativeHeadRestored = false;
		// Song 118: CutScene.SetLipSync starts UCS_01 at 81.1 s. Fuyuko's
		// original Cri Atom voice clip starts 1030 frames into that scene.
		constexpr float kFuyukoUcsStart = 81.1f;
		constexpr float kFuyukoUcsVoiceStart = kFuyukoUcsStart + 1030.0f / 60.0f;
		constexpr float kFuyukoUcsEnd = kFuyukoUcsStart + 1216.0f / 60.0f;
		constexpr const char* kFuyukoUcsLip = "Summer/CS_118Summer_UCS_01_18fuyuko_01";
		bool g_fuyukoUcsMouthLogged = false;
		void LipSummerBackgroundExpressions(void* arr, int count, int singer, float time, int tick) {
			if (g_lastMvSongId != 118 || g_lastSoloVocalMode != 2 || g_lipMode != "on" ||
				!arr || singer <= 0 || !g_lipUpdateMethod || !g_setupLipStringMi) return;
			static const char* names[8] = { "meguru", "yuika", "kaho", "fuyuko", "tenka", "haruki", "koito", "mikoto" };
			const bool special118 = g_csActive > 0 && time >= 79.0f && time <= 103.0f;
			static bool prevSpecial118 = false;
			if (arr != g_summerExpressionArray || special118 != prevSpecial118) {
				prevSpecial118 = special118;
				g_summerExpressionArray = arr;
				for (auto& x : g_summerExpressionSlots) x = SummerExpressionSlot{};
			}
			for (int slot = 0; slot < count && slot < 8; ++slot) {
				// The centre uses its separate special-performance expression table.
				if (special118 && slot == 0) continue;
				const int actor = LipCharaFromSlot(slot);
				if (actor <= 0 || (actor == singer && (!special118 || time < 98.8f))) continue;
				void* ch = nullptr;
				try { ch = il2cpp_symbols::array_get_value(arr, slot); } catch (...) { continue; }
				if (!ch) continue;
				auto& entry = g_summerExpressionSlots[slot];
				if (entry.character != ch) { entry = SummerExpressionSlot{}; entry.character = ch; }
				void* ctrl = LipControllerOf(ch);
				void* current = ctrl ? LipTableOf(ctrl) : nullptr;
				if (!ctrl || !entry.table || ctrl != entry.controller || current != entry.table) {
					if (tick < entry.retryAt) continue;
					entry.retryAt = tick + 120;
					const std::string path = special118 ? std::format("lip-118-expr-slot-{}.bundle", slot) : std::format("lip-118-cross-slot-{}.bundle", slot);
					if (!std::filesystem::exists(path)) continue;
					if (!ctrl || !current) {
						if (!HOOK_GET_ORIG(Character_SetupLipName)) continue;
						const std::string nativeName = std::format("Summer/summer_{}", names[slot]);
						HOOK_CAST_CALL(void, Character_SetupLipName)(ch, il2cpp_string_new(nativeName.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
						ctrl = LipControllerOf(ch); current = ctrl ? LipTableOf(ctrl) : nullptr;
					}
					if (!ctrl || !current || LipCtlCharaId(ctrl) != actor) continue;
					auto klass = KlassOf(current); auto type = klass ? il2cpp_type_get_object(il2cpp_class_get_type(klass)) : nullptr;
					const std::string asset = std::format("summer_{}.asset", names[slot]);
					void* expression = type ? LoadExternAsset(path + "::" + asset, type) : nullptr;
					auto field = FieldOf(KlassOf(ctrl), "_lipSyncTable");
					if (!field || !expression || LipTableFrameCount(expression) != 9634 ||
						RunwayDump::ReadInt(expression, "frameRate") != 60 || RunwayDump::ReadInt(expression, "offsetFrame") != 8) continue;
					il2cpp_field_set_value(ctrl, field, expression);
					if (LipTableOf(ctrl) != expression) { il2cpp_field_set_value(ctrl, field, current); continue; }
					entry.controller = ctrl; entry.table = expression; entry.retryAt = 0;
					Log(std::format("[vocal-cross] slot={} actor={} singer={} bound=1", slot, actor, singer));
				}
				if (entry.controller && entry.table && LipTableOf(entry.controller) == entry.table)
					HOOK_CAST_CALL(void, LipSyncController_UpdateLip)(entry.controller, time, g_lipUpdateMethod);
			}
		}


		int LipUseAdditionalComposite(void* character, void* controller, void* original, int cid, int slot) {
			const auto* p = AdditionalPlan(g_lastMvSongId);
			if (!p || !IsAdditionalSongSinger(p->song, cid) || !character || !controller || !original || slot < 0 || slot >= p->count) return 0;
			try {
				const std::string path = std::format("lip-{}-main-slot-{}.bundle", p->song, slot);
				if (!std::filesystem::exists(path)) return 0;
				auto klass = KlassOf(original); auto type = klass ? il2cpp_type_get_object(il2cpp_class_get_type(klass)) : nullptr;
				void* table = type ? LoadExternAsset(path + "::" + p->asset + ".asset", type) : nullptr;
				auto field = FieldOf(KlassOf(controller), "_lipSyncTable");
				if (!field || !table || LipTableFrameCount(table) != p->frames || RunwayDump::ReadInt(table, "frameRate") != 60 || RunwayDump::ReadInt(table, "offsetFrame") != p->offset) return 0;
				il2cpp_field_set_value(controller, field, table);
				if (LipTableOf(controller) != table) { il2cpp_field_set_value(controller, field, original); return LipTableOf(controller) == original ? 0 : -1; }
				Log(std::format("[extra-vocal-main] song={} slot={} actor={} bound=1", p->song, slot, cid));
				return 1;
			} catch (...) { Log("[extra-vocal-main] load failed"); return 0; }
		}

		struct AdditionalBgSlot { void* character = nullptr; void* controller = nullptr; void* table = nullptr; int retryAt = 0; };
		AdditionalBgSlot g_extraBg[8];
		void* g_extraBgArray = nullptr;
		int g_extraBgSong = 0;
		bool g_extraBgSpecial = false;
		void ResetLipDriveSession() {
			g_sceneLipDiag = 0;
			g_lccInstance = nullptr;
			g_lipDriveChars = nullptr;
			g_lipInjectTried.clear();
			g_lipDriving.clear();
			g_lipInjectedTable.clear();
			g_lipMergedTable.clear();
			g_lipNextInjectTick = 0;
			g_lipDriveTicks = 0;
			g_lipDriveLogs = 0;
			g_lipLastTime = -1.0f;
			g_lipCsSeen = 0;
			g_csActive = 0;
			g_summerExpressionArray = nullptr;
			g_extraBgArray = nullptr;
			g_extraBgSong = 0;
			g_summerNativeHead = nullptr;
			g_summerNativeHeadName.clear();
			g_summerNativeHeadRestored = false;
			g_fuyukoUcsMouthLogged = false;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				g_csCharacters.clear();
				g_mvInjectTries.clear();
			}
		}
		void LipAdditionalBackground(void* arr, int count, int singer, float time, int tick) {
			const auto* p = AdditionalPlan(g_lastMvSongId);
			if (!p || g_lastSoloVocalMode != 2 || g_lipMode != "on" || !arr || singer <= 0 || !g_lipUpdateMethod || !g_setupLipStringMi) return;
			const bool special = g_csActive > 0;
			if (arr != g_extraBgArray || p->song != g_extraBgSong || special != g_extraBgSpecial) {
				g_extraBgArray = arr; g_extraBgSong = p->song; g_extraBgSpecial = special;
				for (auto& entry : g_extraBg) entry = AdditionalBgSlot{};
			}
			const char* prefix = p->song == 41 ? "anramp" : p->song == 148 ? "clover" : "nightp";
			for (int slot = 0; slot < count && slot < p->count; ++slot) {
				if (special && slot == 0) continue;
				const int actor = LipCharaFromSlot(slot);
				if (actor <= 0 || actor == singer) continue;
				void* ch = nullptr; try { ch = il2cpp_symbols::array_get_value(arr, slot); } catch (...) { continue; }
				if (!ch) continue;
				auto& entry = g_extraBg[slot]; if (entry.character != ch) { entry = AdditionalBgSlot{}; entry.character = ch; }
				void* ctrl = LipControllerOf(ch); void* current = ctrl ? LipTableOf(ctrl) : nullptr;
				if (!ctrl || !entry.table || ctrl != entry.controller || current != entry.table) {
					if (tick < entry.retryAt) continue; entry.retryAt = tick + 120;
					const std::string path = special ? std::format("lip-{}-expr-slot-{}.bundle", p->song, slot) : std::format("lip-{}-cross-slot-{}.bundle", p->song, slot);
					if (!std::filesystem::exists(path)) continue;
					if (!ctrl || !current) {
						if (!HOOK_GET_ORIG(Character_SetupLipName)) continue;
						const std::string alias = p->song == 41 ? "AnRamp" : p->song == 148 ? "Clover" : "NightP";
						const std::string nativeName = std::format("{}/{}_{}", alias, prefix, p->roles[slot]);
						HOOK_CAST_CALL(void, Character_SetupLipName)(ch, il2cpp_string_new(nativeName.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
						ctrl = LipControllerOf(ch); current = ctrl ? LipTableOf(ctrl) : nullptr;
					}
					if (!ctrl || !current || LipCtlCharaId(ctrl) != actor) continue;
					auto klass = KlassOf(current); auto type = klass ? il2cpp_type_get_object(il2cpp_class_get_type(klass)) : nullptr;
					const std::string asset = std::format("{}_{}.asset", prefix, p->roles[slot]);
					void* table = type ? LoadExternAsset(path + "::" + asset, type) : nullptr;
					auto field = FieldOf(KlassOf(ctrl), "_lipSyncTable");
					if (!field || !table || LipTableFrameCount(table) != p->frames || RunwayDump::ReadInt(table, "frameRate") != 60 || RunwayDump::ReadInt(table, "offsetFrame") != p->offset) continue;
					il2cpp_field_set_value(ctrl, field, table);
					if (LipTableOf(ctrl) != table) { il2cpp_field_set_value(ctrl, field, current); continue; }
					entry.controller = ctrl; entry.table = table; entry.retryAt = 0;
					Log(std::format("[extra-vocal-bg] song={} slot={} actor={} special={}", p->song, slot, actor, special ? 1 : 0));
				}
				if (entry.controller && entry.table && LipTableOf(entry.controller) == entry.table) HOOK_CAST_CALL(void, LipSyncController_UpdateLip)(entry.controller, time, g_lipUpdateMethod);
			}
		}

		struct DiyLipFallback {
			std::string bundle, asset;
			int frames = 0, rate = 0, offset = 0;
		};

		bool BindDiySoloLips(void* character, int song) {
			static const auto catalog = [] {
				std::unordered_map<int, DiyLipFallback> entries;
				std::ifstream stream("diy-solo-lips/tables.tsv");
				DiyLipFallback entry;
				int id = 0;
				while (stream >> id >> entry.bundle >> entry.asset >> entry.frames >> entry.rate >> entry.offset) {
					if (id == 5 || id == 41 || id == 118 || id == 146 || id == 148 || id == 167 ||
						entry.bundle != std::format("lip-diy-{}.bundle", id) || entry.asset.find_first_of("/\\:") != std::string::npos ||
						entry.frames < 120 || entry.rate <= 0) continue;
					entries.emplace(id, entry);
				}
				return entries;
			}();
			const auto selected = catalog.find(song);
			if (!character || selected == catalog.end()) return false;
			const auto* klass = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "LipSyncTable");
			auto* klassOfCharacter = KlassOf(character);
			const auto* setup = static_cast<const MethodInfo*>(nullptr);
			void* iterator = nullptr;
			while (const auto* method = il2cpp_class_get_methods(klassOfCharacter, &iterator)) {
				if (strcmp(method->name, "SetupLip") != 0 || method->parameters_count != 3) continue;
				const char* type = il2cpp_symbols::il2cpp_method_get_param_type_name(method, 0);
				if (type && (strcmp(type, "PRISM.LipSyncTable") == 0 || strcmp(type, "LipSyncTable") == 0)) {
					setup = method;
					break;
				}
			}
			if (!klass || !setup || !setup->methodPointer) return false;
			const auto& entry = selected->second;
			auto* tableType = il2cpp_type_get_object(il2cpp_class_get_type(const_cast<Il2CppClass*>(klass)));
			auto* table = LoadExternAsset("diy-solo-lips/" + entry.bundle + "::" + entry.asset, tableType);
			if (!table || LipTableFrameCount(table) != entry.frames ||
				RunwayDump::ReadInt(table, "frameRate") != entry.rate ||
				RunwayDump::ReadInt(table, "offsetFrame") != entry.offset) return false;
			float offset = 0.0f, extra = 0.0f;
			setup->InvokeAsVoid((Il2CppObject*)character, {(Il2CppObject*)table,
				reinterpret_cast<Il2CppObject*>(&offset), reinterpret_cast<Il2CppObject*>(&extra)});
			const bool bound = LipTableOf(LipControllerOf(character)) == table;
			Log(std::format("[diy-solo-lips] song={} frames={} table={} bound={}", song, entry.frames, entry.asset, bound));
			return bound;
		}

		void LipSoloDrive(float time) {
			if (g_lipMode != "on" || !g_setupLipStringMi || !g_lipUpdateMethod) return;
			if (g_lastSoloVocalMode != 2) return;    // only solo mode lacks lips
			// [v102] a cut scene used to be skipped outright, but the game never
			// calls UpdateLip inside one (measured: nothing between
			// CutScene.OnEnable endFrame=1216 and the next normal tick), so the
			// soloist's mouth froze for the whole insert while the song played on.
			// drivecs=1 keeps driving her with the full song table instead.
			const bool inCs = g_csActive > 0;
			if (inCs) {
				g_lipCsSeen = 1;
				if (!g_lipSoloDriveCs) return;   // lip-solo.txt drivecs=0 = old behaviour
			}
			// [v100] first tick after a special performance: the game has just
			// rebuilt the soloist's table, so drop both caches and redo the work.
			else if (g_lipCsSeen) {
				g_lipCsSeen = 0;
				g_lipInjectedTable.clear();
				g_lipMergedTable.clear();
				g_lipDriveLogs = 0;
				Log("[v100] special performance ended -> re-injecting the soloist's lip table");
			}
			const int singer = LipSingerChara();
			if (singer <= 0) return;
			void* lcc = g_lccInstance;
			if (!lcc || !RunwayDump::PlausiblePtr((uintptr_t)lcc)) return;
			void* arr = nullptr;
			try { arr = RunwayDump::ReadPtr(lcc, "_characters"); } catch (...) { arr = nullptr; }
			if (!arr || !RunwayDump::PlausiblePtr((uintptr_t)arr)) return;
			const int ticks = ++g_lipDriveTicks;
			if (ticks % 600 == 0) LipSoloConfig();          // pick up lip-solo.txt edits live
			if (ticks == 1 || ticks % 600 == 0) {
				Log(std::format("[v87] tick #{} time={:.2f} cs={} singer={} injected={} overwrite={} lockexp={}",
					ticks, time, g_csActive, singer, g_lipInjectCount,
					g_lipSoloOverwrite, g_lipSoloLockExp));
			}
			g_lipLastTime = time;
			if (arr != g_lipDriveChars) {
				g_lipDriveChars = arr;
				g_lipInjectTried.clear();
				g_lipInjectedTable.clear();
				g_lipMergedTable.clear();
			}
			int n = 0;
			try { n = (int)il2cpp_array_length(arr); } catch (...) { return; }
			const bool fuyukoUcs = inCs && g_lastMvSongId == 118 && singer == 18 &&
				LipCharaFromSlot(0) == 18 && g_summerNativeHeadName == kFuyukoUcsLip;
			const float specialMouthStart = fuyukoUcs ? kFuyukoUcsVoiceStart : 98.8f;
			if (fuyukoUcs && time < specialMouthStart) g_summerNativeHeadRestored = false;
			if (inCs && g_lastMvSongId == 118 && time >= specialMouthStart && time <= 103.0f) {
				if (!g_summerNativeHeadRestored && LipCharaFromSlot(0) == singer &&
					g_summerNativeHead && !g_summerNativeHeadName.empty() && HOOK_GET_ORIG(Character_SetupLipName)) {
					void* head = nullptr;
					try { head = il2cpp_symbols::array_get_value(arr, 0); } catch (...) {}
					if (head == g_summerNativeHead) {
						HOOK_CAST_CALL(void, Character_SetupLipName)(head, il2cpp_string_new(g_summerNativeHeadName.c_str()), g_summerNativeHeadOffset, g_summerNativeHeadAdd, g_setupLipStringMi);
						g_summerNativeHeadRestored = true;
					}
				}
				try { LipSummerBackgroundExpressions(arr, n, singer, time, ticks); } catch (...) {}
				return;
			}
			const bool logEval = (ticks <= 2);
			auto ps = [](void* p) { return p ? std::format("0x{:x}", (uintptr_t)p) : std::string("null"); };
			for (int i = 0; i < n && i < 32; ++i) {
				void* ch = nullptr;
				try { ch = il2cpp_symbols::array_get_value(arr, i); } catch (...) { continue; }
				if (!ch) continue;
				void* ctrl = LipControllerOf(ch);
				const int cidCtl = LipCtlCharaId(ctrl);
				const int cidSlot = LipCharaId(ch);
				const int cidMap = LipCharaFromSlot(cidSlot);
				const int cid = cidCtl > 0 ? cidCtl : (cidMap > 0 ? cidMap : cidSlot);
				if (cid != singer) continue;
				void* table = ctrl ? LipTableOf(ctrl) : nullptr;
				// [v100] a 1-frame placeholder is NOT usable.  After the special
				// performance the game hands the soloist exactly that, so the old
				// "ArrayLength > 0" test declared it fine, skipped the injection
				// and left the mouth shut for the rest of the song.
				const int tableFrames = LipTableFrameCount(table);
				bool usable = (tableFrames >= 120);
				// the game resets lip sync after the cut scene, which wipes our table
				auto inj = g_lipInjectedTable.find(ch);
				const bool lost = usable && inj != g_lipInjectedTable.end() && inj->second && table != inj->second;
				// A valid native table may already be present when the singer occupies
				// a different stage slot. Install the composite once even in that case.
				const bool needsInitialComposite = usable && inj == g_lipInjectedTable.end() &&
					(g_lastMvSongId == 118 && IsSummer118Singer(cid) || IsAdditionalSongSinger(g_lastMvSongId, cid));
				if (logEval)
					Log(std::format("[v86] char {} slot={} ctrl={} cidCtl={} cidMap={} cid={} frames={} rich={} lost={}",
						i, cidSlot, ps(ctrl), cidCtl, cidMap, cid, tableFrames, usable ? 1 : 0, lost ? 1 : 0));
				if ((!usable || lost || needsInitialComposite) && ticks >= g_lipNextInjectTick) {
					g_lipNextInjectTick = ticks + 30;
					const std::string name = LipMvTableNameFor(cid);
					Log(std::format("[v87] soloist index={} chara={} ctrl={} lost={} -> inject \"{}\"",
						i, cid, ps(ctrl), lost ? 1 : 0, name));
					auto* smi = (MethodInfo*)g_setupLipStringMi;
					if (!name.empty() && smi && smi->methodPointer) {
						auto fn = (void(*)(void*, void*, float, float, void*))smi->methodPointer;
						fn(ch, il2cpp_string_new(name.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
					}
					ctrl = LipControllerOf(ch);
					table = ctrl ? LipTableOf(ctrl) : nullptr;
					usable = LipTableRich(table);
					if (!usable && !inCs && BindDiySoloLips(ch, g_lastMvSongId)) {
						ctrl = LipControllerOf(ch);
						table = ctrl ? LipTableOf(ctrl) : nullptr;
						usable = LipTableRich(table);
					}
					Log(std::format("[v100] injected \"{}\" -> frames={} rich={}", name, LipTableFrameCount(table), usable ? 1 : 0));
					// [v100] merge once per loaded table (not once per process):
					// the cut scene swaps in a new table and the merged data has
					// to be rebuilt for that one.
					const bool isAdditional = IsAdditionalSongSinger(g_lastMvSongId, cid);
					const bool isCompositeTest = (g_lastMvSongId == 118 && IsSummer118Singer(cid)) || isAdditional;
					// SetupLip(name) rebinds the original table even when its pointer is
					// unchanged, so the independent composite must be rebound on every injection.
					if (usable && (isCompositeTest || g_lipMergedTable[ch] != table)) {
						g_lipMergedTable[ch] = table;
						// [v96] other songs retain their existing merge behaviour.
						if (isCompositeTest) {
						int compositeResult = 0;
						try { compositeResult = isAdditional ? LipUseAdditionalComposite(ch, ctrl, table, cid, i) : LipUseSummerComposite(ch, ctrl, table, cid, i); } catch (...) {}
						if (compositeResult < 0) {
							Log("[vocal-composite] unsafe table; stopping controller updates");
							continue;
						}
						if (compositeResult == 0) Log("[vocal-composite] keeping original table after load failure");
						} else { try { LipMergeByDb(ch, cid); } catch (...) {} }
						ctrl = LipControllerOf(ch);
						table = ctrl ? LipTableOf(ctrl) : nullptr;
						usable = LipTableRich(table);
					}
					if (usable) { g_lipInjectedTable[ch] = table; ++g_lipInjectCount; }
					Log(std::format("[v87]   after setup ctrl={} usable={} {}", ps(ctrl), usable ? 1 : 0, LipControllerState(ctrl)));
					if (!usable) continue;
				}
				if (!usable || !ctrl) continue;
				if (g_lipSoloOverwrite && g_lipSetOverwriteMi && (ticks % 30 == 0)) {
					auto* omi = (MethodInfo*)g_lipSetOverwriteMi;
					if (omi && omi->methodPointer) {
						auto ofn = (void(*)(void*, bool, void*))omi->methodPointer;
						ofn(ctrl, true, g_lipSetOverwriteMi);
					}
				}
				if (inCs && g_lastMvSongId == 118 && cid == 18 && i == 0 && time >= 80.924f && time < 98.8f && g_lipSetOverwriteMi && LipReadBool(ctrl, "isOverwrite")) {
					auto* mi = (MethodInfo*)g_lipSetOverwriteMi;
					if (mi->methodPointer) ((void(*)(void*, bool, void*))mi->methodPointer)(ctrl, false, mi);
				}
				g_lipDriving.insert(ctrl);
				if (g_lipDriveLogs < 6) {
					++g_lipDriveLogs;
					Log(std::format("[v87] drive #{} chara={} time={:.3f} {}", g_lipDriveLogs, cid, time, LipControllerState(ctrl)));
				}
				// UpdateLip takes the *song time*, not a delta
				HOOK_CAST_CALL(void, LipSyncController_UpdateLip)(ctrl, time, g_lipUpdateMethod);
				// [v101] sample what the controller actually holds right now.
				// This separates "the table is injected" from "the mouth moves":
				// if the viseme values stay at zero the expression system won.
				if ((ticks % 30) == 0) {
					try {
						void* lipsNow = LipReadPtr(ctrl, "_lips");
						FILE* lf = fopen("lip-live.csv", g_lipLiveWrites == 0 ? "wb" : "ab");
						if (lf) {
							const std::string line = std::format("{:.3f}\t{}\t{}\t{}\n",
								time, cid, tableFrames, LipValues(lipsNow));
							fwrite(line.data(), 1, line.size(), lf);
							fclose(lf);
							++g_lipLiveWrites;
						}
					}
					catch (...) {}
				}
			}
			try { LipSummerBackgroundExpressions(arr, n, singer, time, ticks); } catch (...) {}
			try { LipAdditionalBackground(arr, n, singer, time, ticks); } catch (...) {}
		}

		// Apply the centre soloist's mouth after the scene's expression update.
		// UCS_01 uses its own clock once Fuyuko's special voice clip begins.
		HOOK_ORIG_TYPE ExpIk_LateUpdate_orig;
		void ExpIk_LateUpdate_hook(void* self, void* method) {
			HOOK_CAST_CALL(void, ExpIk_LateUpdate)(self, method);
			try {
				if (!self || g_lastMvSongId != 118 || g_lastSoloVocalMode != 2 || g_csActive <= 0 ||
					g_lipLastTime < 80.924f || g_lipLastTime >= kFuyukoUcsEnd || !g_lipUpdateMethod ||
					!HOOK_GET_ORIG(LipSyncController_UpdateLip)) return;
				void* ch = RunwayDump::ReadPtr(self, "_character");
				if (!ch || LipCharaId(ch) != 0) return;
				void* ctrl = LipControllerOf(ch);
				if (!ctrl || LipCtlCharaId(ctrl) != 18) return;
				void* table = LipTableOf(ctrl);
				const bool fuyukoUcs = g_summerNativeHead == ch && g_summerNativeHeadName == kFuyukoUcsLip;
				const float specialMouthStart = fuyukoUcs ? kFuyukoUcsVoiceStart : 98.8f;
				const bool useSpecialTable = g_lipLastTime >= specialMouthStart;
				float lipTime = g_lipLastTime;
				if (useSpecialTable) {
					if (!fuyukoUcs || !g_summerNativeHeadRestored || LipTableFrameCount(table) != 1216 ||
						RunwayDump::ReadInt(table, "frameRate") != 60 || RunwayDump::ReadInt(table, "offsetFrame") != 10) return;
					lipTime -= kFuyukoUcsStart;
				} else {
					auto it = g_lipInjectedTable.find(ch);
					if (it == g_lipInjectedTable.end() || !it->second || table != it->second) return;
				}
				if (g_lipSetOverwriteMi && LipReadBool(ctrl, "isOverwrite")) {
					auto* mi = (MethodInfo*)g_lipSetOverwriteMi;
					if (mi->methodPointer) ((void(*)(void*, bool, void*))mi->methodPointer)(ctrl, false, mi);
				}
				HOOK_CAST_CALL(void, LipSyncController_UpdateLip)(ctrl, lipTime, g_lipUpdateMethod);
				if (useSpecialTable && !g_fuyukoUcsMouthLogged) {
					g_fuyukoUcsMouthLogged = true;
					Log(std::format("[fuyuko-special-mouth] song={:.3f} scene={:.3f} frames={}",
						g_lipLastTime, lipTime, LipTableFrameCount(table)));
				} else if (!useSpecialTable) {
					static int samples = 0;
					if (samples++ < 6) Log(std::format("[fuyuko-late-mouth] time={:.3f} table={}",
						g_lipLastTime, LipTableFrameCount(table)));
				}
			} catch (...) {}
		}

		// Safe fallback for a special-performance asset not cached during packaging.
		// Clone via Unity, prove all 1216 entries are independent, and retain a GC
		// handle. Never touch the source if the engine returns a shallow clone.
		void* LipQuietSpecialClone(void* source, const std::string& assetName) {
			static std::unordered_map<std::string, void*> handles;
			auto hit = handles.find(assetName);
			if (hit != handles.end()) return il2cpp_gchandle_get_target(hit->second);
			auto* mi = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Object", "Internal_CloneSingle", 1);
			if (!mi || !mi->methodPointer) { Log("[vocal-quiet] clone method missing"); return nullptr; }
			auto cloneFn = (void*(*)(void*, void*))mi->methodPointer;
			void* clone = cloneFn(source, mi);
			if (!clone || clone == source) return nullptr;
			void* handle = il2cpp_gchandle_new(clone, false);
			if (!handle) return nullptr;
			auto reject = [&]() -> void* { il2cpp_gchandle_free(handle); return nullptr; };
			if (LipTableFrameCount(clone) != 1216 || RunwayDump::ReadInt(clone, "frameRate") != 60 ||
				RunwayDump::ReadInt(clone, "offsetFrame") != 10) return reject();
			void* originalData = RunwayDump::ReadPtr(source, "datas");
			void* clonedData = RunwayDump::ReadPtr(clone, "datas");
			std::string why;
			if (!originalData || !clonedData || originalData == clonedData ||
				!LipDatasIsRefArray(originalData, &why) || !LipDatasIsRefArray(clonedData, &why)) return reject();
			for (int i = 0; i < 1216; ++i) {
				float* a = LipElem(originalData, i); float* z = LipElem(clonedData, i);
				if (!a || !z || a == z || std::memcmp(a, z, kLipFloats * sizeof(float)) != 0) return reject();
			}
			for (int i = 609; i < 877; ++i) {
				float* values = LipElem(clonedData, i);
				for (int k = 1; k <= 5; ++k) values[k] = 0.0f;
			}
			handles.emplace(assetName, handle);
			Log(std::format("[vocal-quiet] generated validated copy for {}", assetName));
			return clone;
		}

		HOOK_ORIG_TYPE Character_SetupLipName_orig;
		void Character_SetupLipName_hook(void* _this, void* name, float offsetTime, float addTime, void* mtd);
		void Character_SetupLipName_hook(void* _this, void* name, float offsetTime, float addTime, void* mtd) {
			// Full-chorus resources must go to the game unmodified.
			if (g_lastSoloVocalMode != 2) return HOOK_CAST_CALL(void, Character_SetupLipName)(_this, name, offsetTime, addTime, mtd);
			const int cid = _this ? LipCharaId(_this) : -1;
			const std::string nm = Il2CppStrOf(name);
			try { LipLearnToken(cid, nm); } catch (...) {}
			try {
				if (g_lipSetupLogs++ < 120) {
					Log(std::format("[v71] SetupLip(name) ch={} mode={} song={} name=\"{}\" offset={:.3f} add={:.3f}",
						cid, g_lastSoloVocalMode, g_lastSongId, nm, offsetTime, addTime));
				}
				std::lock_guard<std::mutex> lock(g_lipMutex);
				g_lipNameBySongChara[LipKey(cid)] = nm;
			}
			catch (...) {}
			// [v78] a cut-scene table is baked per character; swap it for the singer.
			void* useName = name;
			std::string swapped;
			try {
				const int currentSinger = LipSingerChara();
				const bool keepSummerHead = g_lastMvSongId == 118 && g_lastSoloVocalMode == 2 &&
					currentSinger > 0 && LipCharaId(_this) == 0 && LipCharaFromSlot(0) > 0 &&
					nm.rfind("Summer/CS_118Summer_UCS_01_", 0) == 0;
				const bool keepAdditionalHead = AdditionalPlan(g_lastMvSongId) && g_lastSoloVocalMode == 2 &&
					LipCharaId(_this) == 0 && nm.find("CS_") != std::string::npos;
				if (g_lipMode == "on" && nm.find("CS_") != std::string::npos && !keepSummerHead && !keepAdditionalHead) {
					const int singer = LipSingerChara();
					const std::string token = LipIdolToken(singer);
					swapped = SwapCsLipName(nm, singer, token);
					if (!swapped.empty() && swapped != nm) {
						useName = il2cpp_string_new(swapped.c_str());
						Log(std::format("[v78] cut-scene lip table \"{}\" -> \"{}\" (singer={})",
							nm, swapped, singer));
					}
					else {
						swapped.clear();
						Log(std::format("[v78] cut-scene lip table kept \"{}\" (singer={} token=\"{}\")",
							nm, singer, token));
					}
				}
			}
			catch (...) { useName = name; swapped.clear(); }
			HOOK_CAST_CALL(void, Character_SetupLipName)(_this, useName, offsetTime, addTime, mtd);
			if (g_lastMvSongId == 118 && LipCharaId(_this) == 0 && nm.rfind("Summer/CS_118Summer_UCS_01_", 0) == 0) {
				g_summerNativeHead = _this;
				g_summerNativeHeadName = nm;
				g_summerNativeHeadOffset = offsetTime;
				g_summerNativeHeadAdd = addTime;
				g_summerNativeHeadRestored = false;
			}
			// Retain the centre's own special expressions but neutralise the observed
			// extra lyric only when another idol is singing solo.
			try {
				const std::string prefix = "Summer/CS_118Summer_UCS_01_";
				const int singer = LipSingerChara();
				if (g_lipMode == "on" && g_lastSoloVocalMode == 2 && g_lastMvSongId == 118 &&
					singer > 0 && LipCharaId(_this) == 0 && nm.rfind(prefix, 0) == 0 && nm.size() >= prefix.size() + 2 &&
					nm[prefix.size()] >= '0' && nm[prefix.size()] <= '9' &&
					nm[prefix.size()+1] >= '0' && nm[prefix.size()+1] <= '9') {
					const int actor = (nm[prefix.size()] - '0') * 10 + nm[prefix.size()+1] - '0';
					void* target = LipControllerOf(_this);
					void* original = target ? LipTableOf(target) : nullptr;
					if (actor > 0 && actor != singer && actor == LipCharaFromSlot(0) && target && original &&
						LipCtlCharaId(target) == actor && LipTableFrameCount(original) == 1216 &&
						RunwayDump::ReadInt(original, "frameRate") == 60 && RunwayDump::ReadInt(original, "offsetFrame") == 10) {
						std::string asset = nm.substr(nm.find_last_of('/') + 1);
						for (char& c : asset) if (c >= 'A' && c <= 'Z') c = char(c - 'A' + 'a');
						asset += ".asset";
						std::string path = std::format("lip-118-cs-quiet-{:02}.bundle", actor);
						void* quiet = nullptr;
						if (std::filesystem::exists(path)) {
							auto klass = KlassOf(original);
							auto type = klass ? il2cpp_type_get_object(il2cpp_class_get_type(klass)) : nullptr;
							if (type) quiet = LoadExternAsset(path + "::" + asset, type);
						}
						if (!quiet) quiet = LipQuietSpecialClone(original, nm);
						auto field = FieldOf(KlassOf(target), "_lipSyncTable");
						if (field && quiet && LipTableFrameCount(quiet) == 1216 &&
							RunwayDump::ReadInt(quiet, "frameRate") == 60 && RunwayDump::ReadInt(quiet, "offsetFrame") == 10) {
							il2cpp_field_set_value(target, field, quiet);
							bool bound = LipTableOf(target) == quiet;
							if (!bound) il2cpp_field_set_value(target, field, original);
							Log(std::format("[vocal-quiet] actor={} singer={} bound={}", actor, singer, bound ? 1 : 0));
						} else Log(std::format("[vocal-quiet] actor={} clone/asset unavailable; original retained", actor));
					}
				}
			} catch (...) { Log("[vocal-quiet] could not bind optional table"); }
			if (!swapped.empty()) {
				try {
					void* ctrl = LipControllerOf(_this);
					void* tbl = ctrl ? RunwayDump::ReadPtr(ctrl, "_lipSyncTable") : nullptr;
					if (!LipTableUsable(tbl)) {
						Log(std::format("[v78] swapped table missing -> revert to \"{}\"", nm));
						HOOK_CAST_CALL(void, Character_SetupLipName)(_this, name, offsetTime, addTime, mtd);
					}
				}
				catch (...) {}
			}
			try {
				void* ctrl = LipControllerOf(_this);
				void* table = ctrl ? RunwayDump::ReadPtr(ctrl, "_lipSyncTable") : nullptr;
				if (LipTableUsable(table)) {
					std::lock_guard<std::mutex> lock(g_lipMutex);
					g_lipGoodNameBySongChara[LipKey(cid)] = nm;
					g_lipGoodNameBySong[g_lastSongId] = nm;
				} else if (g_lipMode == "on" && !nm.empty()) {
					std::string good;
					{
						std::lock_guard<std::mutex> lock(g_lipMutex);
						auto it = g_lipGoodNameBySongChara.find(LipKey(cid));
						if (it != g_lipGoodNameBySongChara.end()) good = it->second;
					}
					if (!good.empty() && good != nm) {
						Log(std::format("[v71] SetupLip(name) fallback ch={} '{}' -> '{}'", cid, nm, good));
						HOOK_CAST_CALL(void, Character_SetupLipName)(_this, il2cpp_string_new(good.c_str()),
							offsetTime, addTime, mtd);
					}
				}
				if (g_lipSetupLogs <= 121)
					Log(std::format("[v71] SetupLip(name) done -> {}", LipControllerState(LipControllerOf(_this))));
			}
			catch (...) {}
		}

		// ---------------------------------------------------------------
		// [v73] cut scene (= special performance) lip diagnostics.
		//
		//   Special-performance MVs run their featured segment as a CutScene.
		//   PRISM.CutScene drives lips from its own timeline clips, gated by
		//     forcedCutSceneLipSyncWithSolo (bool, per cut scene asset)
		//   and it can also be handed a table by name:
		//     CutScene.SetLipSync(vocalSeparatedMode, vocalSeparatedSoloIndex,
		//                         soloLipSyncName, startTime)
		//   param types verified from global-metadata.dat:
		//     mode=int, soloIndex=int, name=String, startTime=Single
		// ---------------------------------------------------------------

		bool LipWriteBool(void* obj, const char* name, bool value) {
			if (!obj) return false;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return false;
			try { il2cpp_field_set_value(obj, fi, &value); return true; }
			catch (...) { return false; }
		}

		// [v74] strict string reader: only touch the object when its class really
		// is System.String.  A blind ToUtf8String() on a mistyped argument is an
		// instant crash, and we cannot afford crashes while probing.
		std::string LipStrOf(void* s) {
			if (!s || !RunwayDump::PlausiblePtr((uintptr_t)s)) return "";
			void* k = KlassOf(s);
			if (!k || !RunwayDump::PlausiblePtr((uintptr_t)k)) return "";
			const char* cn = il2cpp_class_get_name(k);
			if (!cn || strcmp(cn, "String") != 0) return "";
			try { return reinterpret_cast<Il2CppString*>(s)->ToUtf8String(); }
			catch (...) { return ""; }
		}

		// [v76] CutScene.sceneCreateData -> Data { sharedLipSyncName, soloLipSyncName,
		// cueSheetList, characterCreateData } - the cut scene asset carries its own
		// lip table names, so nothing has to be invented.
		// [v79] helpers: address a cut scene character directly.
		//   CutScene.liveCharacterController._characters  -> Character[]
		//   CutScene.sceneCreateData.characterCreateData  -> List<CharacterCreateData>
		//     (each entry carries its own lipSyncName / animName)
		int CsNameCharaId(const std::string& nm) {
			if (nm.empty()) return -1;
			const size_t slash = nm.rfind('/');
			std::string base = (slash == std::string::npos) ? nm : nm.substr(slash + 1);
			const size_t us = base.rfind('_');
			if (us != std::string::npos && base.size() - us <= 3) base = base.substr(0, us);
			auto isAlpha = [](char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); };
			auto isDigit = [](char c) { return c >= '0' && c <= '9'; };
			size_t p = base.size();
			while (p > 0 && isAlpha(base[p - 1])) --p;
			size_t q = p;
			while (q > 0 && isDigit(base[q - 1])) --q;
			if (q == p || q == 0) return -1;
			try { return std::stoi(base.substr(q, p - q)); } catch (...) { return -1; }
		}

		std::string CsDataLipNameFor(void* cs, int wantCharaId, bool logAll) {
			if (!cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return "";
			void* data = RunwayDump::ReadPtr(cs, "sceneCreateData");
			if (!data || !RunwayDump::PlausiblePtr((uintptr_t)data)) return "";
			void* list = RunwayDump::ReadPtr(data, "characterCreateData");
			if (!list || !RunwayDump::PlausiblePtr((uintptr_t)list)) return "";
			const int size = RunwayDump::ReadInt(list, "_size");
			void* items = RunwayDump::ReadPtr(list, "_items");
			if (size <= 0 || size > 64 || !items) return "";
			std::string found;
			for (int i = 0; i < size; ++i) {
				void* ccd = nullptr;
				try { ccd = il2cpp_symbols::array_get_value(items, i); } catch (...) { ccd = nullptr; }
				if (!ccd || !RunwayDump::PlausiblePtr((uintptr_t)ccd)) continue;
				const std::string ln = LipStrOf(RunwayDump::ReadPtr(ccd, "lipSyncName"));
				if (logAll)
					Log(std::format("[v79] ccd[{}] lip=\"{}\" anim=\"{}\"", i, ln,
						LipStrOf(RunwayDump::ReadPtr(ccd, "animName"))));
				if (ln.empty()) continue;
				if (CsNameCharaId(ln) == wantCharaId) found = ln;
			}
			return found;
		}

		// [v80] cut-scene characters carry their SLOT number in <CharacterID> (0..7),
		// not the idol id, and the slot order matches the sorted on-stage lineup.
		// `soloIndex` from SetLipSync is exactly such a slot, so this is the singer.
		void* CsCharacterAt(void* cs, int slot) {
			if (!cs || slot < 0 || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return nullptr;
			void* lcc = RunwayDump::ReadPtr(cs, "liveCharacterController");
			if (!lcc || !RunwayDump::PlausiblePtr((uintptr_t)lcc)) return nullptr;
			void* arr = RunwayDump::ReadPtr(lcc, "_characters");
			if (!arr || !RunwayDump::PlausiblePtr((uintptr_t)arr)) return nullptr;
			int n = 0;
			try { n = (int)il2cpp_array_length(arr); } catch (...) { return nullptr; }
			if (slot >= n) return nullptr;
			void* ch = nullptr;
			try { ch = il2cpp_symbols::array_get_value(arr, slot); } catch (...) { ch = nullptr; }
			if (!ch || !RunwayDump::PlausiblePtr((uintptr_t)ch)) return nullptr;
			return ch;
		}

		// remember the cut-scene cast so LipTryInjectMvTable never touches them
		void CsRememberCharacters(void* cs) {
			if (!cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return;
			void* lcc = RunwayDump::ReadPtr(cs, "liveCharacterController");
			if (!lcc || !RunwayDump::PlausiblePtr((uintptr_t)lcc)) return;
			g_lccInstance = lcc;                     // [v85] same controller drives the MV
			void* arr = RunwayDump::ReadPtr(lcc, "_characters");
			if (!arr || !RunwayDump::PlausiblePtr((uintptr_t)arr)) return;
			int n = 0;
			try { n = (int)il2cpp_array_length(arr); } catch (...) { return; }
			std::lock_guard<std::mutex> lock(g_lipMutex);
			for (int i = 0; i < n && i < 32; ++i) {
				void* ch = nullptr;
				try { ch = il2cpp_symbols::array_get_value(arr, i); } catch (...) { ch = nullptr; }
				if (ch) g_csCharacters.insert(ch);
			}
		}

		void* CsCharacterFor(void* cs, int charaId, std::string* dump) {
			if (!cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return nullptr;
			void* lcc = RunwayDump::ReadPtr(cs, "liveCharacterController");
			if (!lcc || !RunwayDump::PlausiblePtr((uintptr_t)lcc)) return nullptr;
			void* arr = RunwayDump::ReadPtr(lcc, "_characters");
			if (!arr || !RunwayDump::PlausiblePtr((uintptr_t)arr)) return nullptr;
			int n = 0;
			try { n = (int)il2cpp_array_length(arr); } catch (...) { return nullptr; }
			void* hit = nullptr;
			for (int i = 0; i < n && i < 32; ++i) {
				void* ch = nullptr;
				try { ch = il2cpp_symbols::array_get_value(arr, i); } catch (...) { ch = nullptr; }
				if (!ch || !RunwayDump::PlausiblePtr((uintptr_t)ch)) continue;
				const int cid = LipCharaId(ch);
				if (dump) *dump += std::format("{}{}:{}", dump->empty() ? "" : ",", i, cid);
				if (cid == charaId && !hit) hit = ch;
			}
			return hit;
		}

		std::string CutSceneDataInfo(void* cs) {
			if (!cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return "data=null";
			void* data = RunwayDump::ReadPtr(cs, "sceneCreateData");
			if (!data || !RunwayDump::PlausiblePtr((uintptr_t)data)) return "data=null";
			const std::string shared = LipStrOf(RunwayDump::ReadPtr(data, "sharedLipSyncName"));
			const std::string solo = LipStrOf(RunwayDump::ReadPtr(data, "soloLipSyncName"));
			int cues = -1;
			void* cue = RunwayDump::ReadPtr(data, "cueSheetList");
			if (cue && RunwayDump::PlausiblePtr((uintptr_t)cue)) {
				cues = RunwayDump::ReadInt(cue, "_size");
				if (cues < 0) { try { cues = (int)il2cpp_array_length(cue); } catch (...) { cues = -1; } }
			}
			return std::format("shared=\"{}\" solo=\"{}\" cues={}", shared, solo, cues);
		}

		// "on" only: a cut scene in solo/part mode is driven by soloLipSyncName.
		// When that one is empty but the shared name is not, hand the shared table
		// over instead - still the game's own data, just reused.
		void CutSceneDataForceSolo(void* cs) {
			if (g_lastSoloVocalMode != 2 || g_lipMode != "on" || !cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return;
			void* data = RunwayDump::ReadPtr(cs, "sceneCreateData");
			if (!data || !RunwayDump::PlausiblePtr((uintptr_t)data)) return;
			if (!LipStrOf(RunwayDump::ReadPtr(data, "soloLipSyncName")).empty()) return;
			const std::string shared = LipStrOf(RunwayDump::ReadPtr(data, "sharedLipSyncName"));
			if (shared.empty()) return;
			auto fi = FieldOf(KlassOf(data), "soloLipSyncName");
			if (!fi) return;
			try {
				il2cpp_field_set_value(data, fi, il2cpp_string_new(shared.c_str()));
				Log(std::format("[v76] cut-scene soloLipSyncName <- shared \"{}\"", shared));
			}
			catch (...) {}
		}

		// best lip table name the cut scene itself carries (solo first, then shared)
		std::string CutSceneDataName(void* cs) {
			if (!cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return "";
			void* data = RunwayDump::ReadPtr(cs, "sceneCreateData");
			if (!data || !RunwayDump::PlausiblePtr((uintptr_t)data)) return "";
			std::string s = LipStrOf(RunwayDump::ReadPtr(data, "soloLipSyncName"));
			if (s.empty()) s = LipStrOf(RunwayDump::ReadPtr(data, "sharedLipSyncName"));
			return s;
		}

		std::string CutSceneInfo(void* cs) {
			if (!cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return "cs=null";
			return std::format("forcedLipSolo={} mode={} movieOnly={} endFrame={}",
				LipReadBool(cs, "forcedCutSceneLipSyncWithSolo") ? 1 : 0,
				RunwayDump::ReadInt(cs, "vocalSeparatedMode"),
				LipReadBool(cs, "movieOnly") ? 1 : 0,
				RunwayDump::ReadInt(cs, "endFrame"));
		}

		// "on" only: let the cut scene use the character lip data the same way a
		// normal MV does.  The data is still the game's own table - nothing is
		// opened/closed by hand.
		void CutSceneForceLip(void* cs) {
			if (g_lastSoloVocalMode != 2 || g_lipMode != "on" || !cs || !RunwayDump::PlausiblePtr((uintptr_t)cs)) return;
			if (LipReadBool(cs, "forcedCutSceneLipSyncWithSolo")) return;
			if (LipWriteBool(cs, "forcedCutSceneLipSyncWithSolo", true))
				Log("[v73] forcedCutSceneLipSyncWithSolo -> true");
			else
				Log("[v73] forcedCutSceneLipSyncWithSolo write failed");
		}

		HOOK_ORIG_TYPE CutScene_SetupControllers_orig;
		void CutScene_SetupControllers_hook(void* _this, void* mtd) {
			try {
				if (g_lipStateLogs++ < 500) {
					Log(std::format("[v73] CutScene.SetupControllers {}", CutSceneInfo(_this)));
					Log(std::format("[v76] CutScene.SetupControllers data {}", CutSceneDataInfo(_this)));
				}
				CutSceneForceLip(_this);
				CutSceneDataForceSolo(_this);
			}
			catch (...) {}
			HOOK_CAST_CALL(void, CutScene_SetupControllers)(_this, mtd);
			Log("[v74] < CutScene.SetupControllers done");
		}

		void* CenterCutSceneTableRows(void* master, const char* name);

		struct MvOriginalOutfitEntry { int song; int setId; int actor; int model; int hairId; };
		constexpr MvOriginalOutfitEntry kMvArchivedOriginalOutfits[] = {
			{1, 201010, 1, 81, 201010},
			{1, 202010, 2, 82, 202010},
			{1, 203010, 3, 83, 203010},
			{1, 204009, 4, 83, 204009},
			{1, 205009, 5, 82, 205009},
			{1, 206009, 6, 83, 206009},
			{1, 207009, 7, 81, 207009},
			{1, 208009, 8, 81, 208009},
			{1, 209010, 9, 82, 209010},
			{1, 210010, 10, 83, 210010},
			{1, 211010, 11, 82, 211010},
			{1, 212010, 12, 81, 212010},
			{1, 213010, 13, 83, 213010},
			{1, 214009, 14, 81, 214009},
			{1, 215009, 15, 81, 215009},
			{1, 216009, 16, 83, 216009},
			{1, 217010, 17, 81, 217010},
			{1, 218009, 18, 82, 218009},
			{1, 219009, 19, 82, 219009},
			{1, 220007, 20, 82, 220007},
			{1, 221007, 21, 82, 221007},
			{1, 222007, 22, 81, 222007},
			{1, 223007, 23, 83, 223007},
			{1, 224006, 24, 81, 224006},
			{1, 225006, 25, 83, 225006},
			{1, 226005, 26, 82, 226005},
			{1, 227005, 27, 81, 227005},
			{1, 228005, 28, 83, 228005},
			{2, 209001, 9, 36, 209001},
			{2, 210001, 10, 37, 210001},
			{2, 211001, 11, 38, 211001},
			{2, 212001, 12, 39, 212001},
			{2, 213001, 13, 40, 213001},
			{3, 201001, 1, 28, 201001},
			{3, 202001, 2, 29, 202001},
			{3, 203001, 3, 30, 203001},
			{4, 204001, 4, 31, 204001},
			{4, 205001, 5, 32, 205001},
			{4, 206001, 6, 33, 206001},
			{4, 207001, 7, 34, 207001},
			{4, 208001, 8, 35, 208001},
			{5, 101001, 1, 1, 101001},
			{5, 102001, 2, 1, 102001},
			{5, 103001, 3, 1, 103001},
			{5, 104001, 4, 1, 104001},
			{5, 105001, 5, 1, 105001},
			{5, 106001, 6, 1, 106001},
			{5, 107001, 7, 1, 107001},
			{5, 108001, 8, 1, 108001},
			{5, 109001, 9, 1, 109001},
			{5, 110001, 10, 1, 110001},
			{5, 111001, 11, 1, 111001},
			{5, 112001, 12, 1, 112001},
			{5, 113001, 13, 1, 113001},
			{5, 114001, 14, 1, 114001},
			{5, 115001, 15, 1, 115001},
			{5, 116001, 16, 1, 116001},
			{5, 117001, 17, 1, 117001},
			{5, 118001, 18, 1, 118001},
			{5, 119001, 19, 1, 119001},
			{5, 120001, 20, 1, 120001},
			{5, 121001, 21, 1, 121001},
			{5, 122001, 22, 1, 122001},
			{5, 123001, 23, 1, 123001},
			{5, 124001, 24, 1, 124001},
			{5, 125001, 25, 1, 125001},
			{5, 126001, 26, 1, 126001},
			{5, 127001, 27, 1, 127001},
			{5, 128001, 28, 1, 128001},
			{6, 101001, 1, 1, 101001},
			{6, 102001, 2, 1, 102001},
			{6, 103001, 3, 1, 103001},
			{6, 104001, 4, 1, 104001},
			{6, 105001, 5, 1, 105001},
			{6, 106001, 6, 1, 106001},
			{6, 107001, 7, 1, 107001},
			{6, 108001, 8, 1, 108001},
			{6, 109001, 9, 1, 109001},
			{6, 110001, 10, 1, 110001},
			{6, 111001, 11, 1, 111001},
			{6, 112001, 12, 1, 112001},
			{6, 113001, 13, 1, 113001},
			{6, 114001, 14, 1, 114001},
			{6, 115001, 15, 1, 115001},
			{6, 116001, 16, 1, 116001},
			{6, 117001, 17, 1, 117001},
			{6, 118001, 18, 1, 118001},
			{6, 119001, 19, 1, 119001},
			{6, 120001, 20, 1, 120001},
			{6, 121001, 21, 1, 121001},
			{6, 122001, 22, 1, 122001},
			{6, 123001, 23, 1, 123001},
			{6, 124001, 24, 1, 124001},
			{6, 125001, 25, 1, 125001},
			{6, 126001, 26, 1, 126001},
			{6, 127001, 27, 1, 127001},
			{6, 128001, 28, 1, 128001},
			{7, 220001, 20, 47, 220001},
			{7, 221001, 21, 48, 221001},
			{7, 222001, 22, 2, 222001},
			{7, 223001, 23, 49, 223001},
			{8, 214001, 14, 41, 214001},
			{8, 215001, 15, 42, 215001},
			{8, 216001, 16, 43, 216001},
			{9, 217001, 17, 44, 217001},
			{9, 218001, 18, 45, 218001},
			{9, 219001, 19, 46, 219001},
			{10, 224001, 24, 75, 224001},
			{10, 225001, 25, 76, 225001},
			{11, 201002, 1, 70, 201002},
			{11, 202002, 2, 71, 202002},
			{11, 203002, 3, 72, 203002},
			{12, 204002, 4, 84, 204002},
			{12, 205002, 5, 85, 205002},
			{12, 206002, 6, 86, 206002},
			{12, 207002, 7, 87, 207002},
			{12, 208002, 8, 88, 208002},
			{13, 217002, 17, 104, 217002},
			{13, 218002, 18, 106, 218002},
			{13, 219002, 19, 107, 219002},
			{14, 209003, 9, 89, 209003},
			{14, 210003, 10, 90, 210003},
			{14, 211003, 11, 91, 211003},
			{14, 212003, 12, 92, 212003},
			{14, 213003, 13, 93, 213003},
			{15, 214003, 14, 94, 214003},
			{15, 215003, 15, 94, 215003},
			{15, 216003, 16, 95, 216003},
			{16, 220003, 20, 77, 220003},
			{16, 221003, 21, 78, 221003},
			{16, 222003, 22, 79, 222003},
			{16, 223003, 23, 80, 223003},
			{17, 204004, 4, 53, 204004},
			{17, 205004, 5, 54, 205004},
			{17, 206004, 6, 55, 206004},
			{17, 207004, 7, 56, 207004},
			{17, 208004, 8, 57, 208004},
			{18, 209004, 9, 59, 209004},
			{18, 210004, 10, 60, 210004},
			{18, 211004, 11, 61, 611001},
			{18, 212004, 12, 62, 212004},
			{18, 213004, 13, 63, 213004},
			{20, 1002, 1, 259, 1002},
			{20, 2002, 2, 259, 2002},
			{20, 3002, 3, 259, 3002},
			{20, 4002, 4, 259, 4002},
			{20, 5002, 5, 259, 5002},
			{20, 6002, 6, 259, 6002},
			{20, 7002, 7, 259, 7002},
			{20, 8002, 8, 259, 8002},
			{20, 9002, 9, 259, 9002},
			{20, 10002, 10, 259, 10002},
			{20, 11002, 11, 259, 11002},
			{20, 12002, 12, 259, 12002},
			{20, 13002, 13, 259, 13002},
			{20, 14002, 14, 259, 14002},
			{20, 15002, 15, 259, 15002},
			{20, 16002, 16, 259, 16002},
			{25, 201010, 1, 81, 201010},
			{25, 202010, 2, 82, 202010},
			{25, 203010, 3, 83, 203010},
			{25, 204009, 4, 83, 204009},
			{25, 205009, 5, 82, 205009},
			{25, 206009, 6, 83, 206009},
			{25, 207009, 7, 81, 207009},
			{25, 208009, 8, 81, 208009},
			{25, 209010, 9, 82, 209010},
			{25, 210010, 10, 83, 210010},
			{25, 211010, 11, 82, 211010},
			{25, 212010, 12, 81, 212010},
			{25, 213010, 13, 83, 213010},
			{25, 214009, 14, 81, 214009},
			{25, 215009, 15, 81, 215009},
			{25, 216009, 16, 83, 216009},
			{25, 217010, 17, 81, 217010},
			{25, 218009, 18, 82, 218009},
			{25, 219009, 19, 82, 219009},
			{25, 220007, 20, 82, 220007},
			{25, 221007, 21, 82, 221007},
			{25, 222007, 22, 81, 222007},
			{25, 223007, 23, 83, 223007},
			{25, 224006, 24, 81, 224006},
			{25, 225006, 25, 83, 225006},
			{25, 226005, 26, 82, 226005},
			{25, 227005, 27, 81, 227005},
			{25, 228005, 28, 83, 228005},
			{26, 201004, 1, 50, 201004},
			{26, 202004, 2, 51, 202004},
			{26, 203004, 3, 52, 203004},
			{27, 214005, 14, 64, 214005},
			{27, 215005, 15, 65, 215005},
			{27, 216005, 16, 66, 216005},
			{36, 201014, 1, 3, 201014},
			{36, 202014, 2, 3, 202014},
			{36, 203014, 3, 3, 203014},
			{36, 204013, 4, 3, 204013},
			{36, 205013, 5, 3, 205013},
			{36, 206013, 6, 3, 206013},
			{36, 207013, 7, 3, 207013},
			{36, 208013, 8, 3, 208013},
			{36, 209014, 9, 3, 209014},
			{36, 210014, 10, 3, 210014},
			{36, 211014, 11, 3, 211014},
			{36, 212014, 12, 3, 212014},
			{36, 213014, 13, 3, 213014},
			{36, 214014, 14, 3, 214014},
			{36, 215014, 15, 3, 215014},
			{36, 216014, 16, 3, 216014},
			{36, 217015, 17, 3, 217015},
			{36, 218015, 18, 3, 218015},
			{36, 219015, 19, 3, 219015},
			{36, 220013, 20, 3, 220013},
			{36, 221013, 21, 3, 221013},
			{36, 222013, 22, 3, 222013},
			{36, 223013, 23, 3, 223013},
			{36, 224012, 24, 3, 224012},
			{36, 225012, 25, 3, 225012},
			{36, 226010, 26, 3, 226010},
			{36, 227010, 27, 3, 227010},
			{36, 228010, 28, 3, 228010},
			{37, 201014, 1, 3, 201014},
			{37, 202014, 2, 3, 202014},
			{37, 203014, 3, 3, 203014},
			{37, 204013, 4, 3, 204013},
			{37, 205013, 5, 3, 205013},
			{37, 206013, 6, 3, 206013},
			{37, 207013, 7, 3, 207013},
			{37, 208013, 8, 3, 208013},
			{37, 209014, 9, 3, 209014},
			{37, 210014, 10, 3, 210014},
			{37, 211014, 11, 3, 211014},
			{37, 212014, 12, 3, 212014},
			{37, 213014, 13, 3, 213014},
			{37, 214014, 14, 3, 214014},
			{37, 215014, 15, 3, 215014},
			{37, 216014, 16, 3, 216014},
			{37, 217015, 17, 3, 217015},
			{37, 218015, 18, 3, 218015},
			{37, 219015, 19, 3, 219015},
			{37, 220013, 20, 3, 220013},
			{37, 221013, 21, 3, 221013},
			{37, 222013, 22, 3, 222013},
			{37, 223013, 23, 3, 223013},
			{37, 224012, 24, 3, 224012},
			{37, 225012, 25, 3, 225012},
			{37, 226010, 26, 3, 226010},
			{37, 227010, 27, 3, 227010},
			{37, 228010, 28, 3, 228010},
			{40, 226001, 26, 207, 226001},
			{40, 227001, 27, 208, 227001},
			{40, 228001, 28, 209, 228001},
			{41, 217004, 17, 171, 217004},
			{41, 218004, 18, 172, 218004},
			{41, 219004, 19, 173, 219004},
			{42, 101002, 1, 200, 101002},
			{42, 102002, 2, 200, 102002},
			{42, 103002, 3, 200, 103002},
			{42, 104002, 4, 200, 104002},
			{42, 105002, 5, 200, 105002},
			{42, 106002, 6, 200, 106002},
			{42, 107002, 7, 200, 107002},
			{42, 108002, 8, 200, 108002},
			{42, 109002, 9, 200, 109002},
			{42, 110002, 10, 200, 110002},
			{42, 111002, 11, 200, 111002},
			{42, 112002, 12, 200, 112002},
			{42, 113002, 13, 200, 113002},
			{42, 114002, 14, 200, 114002},
			{42, 115002, 15, 200, 115002},
			{42, 116002, 16, 200, 116002},
			{42, 117002, 17, 200, 117002},
			{42, 118002, 18, 200, 118002},
			{42, 119002, 19, 200, 119002},
			{42, 120002, 20, 200, 120002},
			{42, 121002, 21, 200, 121002},
			{42, 122002, 22, 200, 122002},
			{42, 123002, 23, 200, 123002},
			{42, 124002, 24, 200, 124002},
			{42, 125002, 25, 200, 125002},
			{42, 126002, 26, 200, 126002},
			{42, 127002, 27, 200, 127002},
			{42, 128002, 28, 200, 128002},
			{53, 220004, 20, 202, 220004},
			{53, 221004, 21, 203, 221004},
			{53, 222004, 22, 204, 222004},
			{53, 223004, 23, 205, 223004},
			{54, 201005, 1, 174, 201005},
			{54, 202005, 2, 175, 202005},
			{54, 203005, 3, 176, 203005},
			{55, 204005, 4, 177, 204005},
			{55, 205005, 5, 178, 205005},
			{55, 206005, 6, 179, 206005},
			{55, 207005, 7, 180, 207005},
			{55, 208005, 8, 181, 208005},
			{56, 209005, 9, 193, 209005},
			{56, 210005, 10, 194, 210005},
			{56, 211005, 11, 195, 211005},
			{56, 212005, 12, 196, 212005},
			{56, 213005, 13, 197, 213005},
			{57, 214006, 14, 182, 214006},
			{57, 215006, 15, 182, 215006},
			{57, 216006, 16, 182, 216006},
			{58, 217005, 17, 215, 217005},
			{58, 218005, 18, 216, 218005},
			{58, 219005, 19, 217, 219005},
			{59, 301017, 1, 234, 301017},
			{59, 302017, 2, 235, 302017},
			{59, 303017, 3, 236, 303017},
			{62, 314017, 14, 237, 314017},
			{62, 315017, 15, 238, 315017},
			{62, 316017, 16, 239, 316017},
			{63, 201024, 1, 67, 201024},
			{63, 202024, 2, 67, 202024},
			{63, 203024, 3, 67, 203024},
			{63, 204023, 4, 67, 204023},
			{63, 205024, 5, 67, 205024},
			{63, 206023, 6, 67, 206023},
			{63, 207023, 7, 67, 207023},
			{63, 208024, 8, 67, 208024},
			{63, 209025, 9, 67, 209025},
			{63, 210024, 10, 67, 210024},
			{63, 211025, 11, 67, 211025},
			{63, 212025, 12, 67, 212025},
			{63, 213024, 13, 67, 213024},
			{63, 214024, 14, 67, 214024},
			{63, 215024, 15, 67, 215024},
			{63, 216024, 16, 67, 216024},
			{63, 217024, 17, 67, 217024},
			{63, 218024, 18, 67, 218024},
			{63, 219024, 19, 67, 219024},
			{63, 220022, 20, 67, 220022},
			{63, 221022, 21, 67, 221022},
			{63, 222022, 22, 67, 222022},
			{63, 223022, 23, 67, 223022},
			{63, 224023, 24, 67, 224023},
			{63, 225023, 25, 67, 225023},
			{63, 226022, 26, 67, 226022},
			{63, 227022, 27, 67, 227022},
			{63, 228022, 28, 67, 228022},
			{96, 209002, 9, 321, 209002},
			{96, 210002, 10, 322, 210002},
			{96, 211002, 11, 323, 211002},
			{96, 212002, 12, 324, 212002},
			{96, 213002, 13, 325, 213002},
			{97, 214002, 14, 380, 214002},
			{97, 215002, 15, 381, 215002},
			{97, 216002, 16, 382, 216002},
			{98, 224003, 24, 213, 224003},
			{98, 225003, 25, 214, 225003},
			{100, 220002, 20, 376, 220002},
			{100, 221002, 21, 377, 221002},
			{100, 222002, 22, 378, 222002},
			{100, 223002, 23, 379, 223002},
			{101, 226002, 26, 437, 226002},
			{101, 227002, 27, 438, 227002},
			{101, 228002, 28, 439, 228002},
			{104, 224002, 24, 441, 224002},
			{104, 225002, 25, 442, 225002},
			{105, 201003, 1, 464, 201003},
			{105, 202003, 2, 465, 202003},
			{105, 203003, 3, 466, 203003},
			{106, 101002, 1, 200, 101002},
			{106, 102002, 2, 200, 102002},
			{106, 103002, 3, 200, 103002},
			{106, 104002, 4, 200, 104002},
			{106, 105002, 5, 200, 105002},
			{106, 106002, 6, 200, 106002},
			{106, 107002, 7, 200, 107002},
			{106, 108002, 8, 200, 108002},
			{106, 109002, 9, 200, 109002},
			{106, 110002, 10, 200, 110002},
			{106, 111002, 11, 200, 111002},
			{106, 112002, 12, 200, 112002},
			{106, 113002, 13, 200, 113002},
			{106, 114002, 14, 200, 114002},
			{106, 115002, 15, 200, 115002},
			{106, 116002, 16, 200, 116002},
			{106, 117002, 17, 200, 117002},
			{106, 118002, 18, 200, 118002},
			{106, 119002, 19, 200, 119002},
			{106, 120002, 20, 200, 120002},
			{106, 121002, 21, 200, 121002},
			{106, 122002, 22, 200, 122002},
			{106, 123002, 23, 200, 123002},
			{106, 124002, 24, 200, 124002},
			{106, 125002, 25, 200, 125002},
			{106, 126002, 26, 200, 126002},
			{106, 127002, 27, 200, 127002},
			{106, 128002, 28, 200, 128002},
			{107, 226003, 26, 339, 226003},
			{107, 227003, 27, 340, 227003},
			{107, 228003, 28, 341, 228003},
			{108, 204003, 4, 473, 204003},
			{108, 205003, 5, 474, 205003},
			{108, 206003, 6, 475, 206003},
			{108, 207003, 7, 476, 207003},
			{108, 208003, 8, 477, 208003},
			{109, 217003, 17, 498, 217003},
			{109, 218003, 18, 499, 218003},
			{109, 219003, 19, 500, 219003},
			{110, 214004, 14, 516, 214004},
			{110, 215004, 15, 517, 215004},
			{110, 216004, 16, 518, 216004},
			{111, 201013, 1, 492, 201013},
			{111, 202013, 2, 490, 202013},
			{111, 203013, 3, 491, 203013},
			{111, 204012, 4, 492, 204012},
			{111, 205012, 5, 490, 205012},
			{111, 206012, 6, 491, 206012},
			{111, 207012, 7, 490, 207012},
			{111, 208012, 8, 490, 208012},
			{111, 209013, 9, 492, 209013},
			{111, 210013, 10, 492, 210013},
			{111, 211013, 11, 491, 211013},
			{111, 212013, 12, 490, 212013},
			{111, 213013, 13, 491, 213013},
			{111, 214013, 14, 492, 214013},
			{111, 215013, 15, 490, 215013},
			{111, 216013, 16, 491, 216013},
			{111, 217014, 17, 492, 217014},
			{111, 218014, 18, 491, 218014},
			{111, 219014, 19, 490, 219014},
			{111, 220012, 20, 491, 220012},
			{111, 221012, 21, 492, 221012},
			{111, 222012, 22, 490, 222012},
			{111, 223012, 23, 491, 223012},
			{111, 224011, 24, 491, 224011},
			{111, 225011, 25, 492, 225011},
			{111, 226009, 26, 490, 226009},
			{111, 227009, 27, 492, 227009},
			{111, 228009, 28, 491, 228009},
			{112, 224005, 24, 514, 224005},
			{112, 225005, 25, 515, 225005},
			{113, 201013, 1, 492, 201013},
			{113, 202013, 2, 490, 202013},
			{113, 203013, 3, 491, 203013},
			{113, 204012, 4, 492, 204012},
			{113, 205012, 5, 490, 205012},
			{113, 206012, 6, 491, 206012},
			{113, 207012, 7, 490, 207012},
			{113, 208012, 8, 490, 208012},
			{113, 209013, 9, 492, 209013},
			{113, 210013, 10, 492, 210013},
			{113, 211013, 11, 491, 211013},
			{113, 212013, 12, 490, 212013},
			{113, 213013, 13, 491, 213013},
			{113, 214013, 14, 492, 214013},
			{113, 215013, 15, 490, 215013},
			{113, 216013, 16, 491, 216013},
			{113, 217014, 17, 492, 217014},
			{113, 218014, 18, 491, 218014},
			{113, 219014, 19, 490, 219014},
			{113, 220012, 20, 491, 220012},
			{113, 221012, 21, 492, 221012},
			{113, 222012, 22, 490, 222012},
			{113, 223012, 23, 491, 223012},
			{113, 224011, 24, 491, 224011},
			{113, 225011, 25, 492, 225011},
			{113, 226009, 26, 490, 226009},
			{113, 227009, 27, 492, 227009},
			{113, 228009, 28, 491, 228009},
			{115, 220006, 20, 676, 220006},
			{115, 221006, 21, 677, 221006},
			{115, 222006, 22, 678, 222006},
			{115, 223006, 23, 679, 223006},
			{116, 226004, 26, 599, 226004},
			{116, 227004, 27, 600, 227004},
			{116, 228004, 28, 601, 228004},
			{118, 201011, 1, 343, 201011},
			{118, 202011, 2, 344, 202011},
			{118, 203011, 3, 345, 203011},
			{118, 204010, 4, 346, 204010},
			{118, 205010, 5, 347, 205010},
			{118, 206010, 6, 348, 206010},
			{118, 207010, 7, 349, 207010},
			{118, 208010, 8, 350, 208010},
			{118, 209011, 9, 351, 209011},
			{118, 210011, 10, 352, 210011},
			{118, 211011, 11, 353, 211011},
			{118, 212011, 12, 354, 212011},
			{118, 213011, 13, 355, 213011},
			{118, 214011, 14, 356, 214011},
			{118, 215011, 15, 357, 215011},
			{118, 216011, 16, 358, 216011},
			{118, 217011, 17, 359, 217011},
			{118, 218010, 18, 360, 218010},
			{118, 219010, 19, 361, 219010},
			{118, 220008, 20, 362, 220008},
			{118, 221008, 21, 363, 221008},
			{118, 222008, 22, 364, 222008},
			{118, 223008, 23, 365, 223008},
			{118, 224007, 24, 366, 224007},
			{118, 225007, 25, 367, 225007},
			{118, 226006, 26, 368, 226006},
			{118, 227006, 27, 369, 227006},
			{118, 228006, 28, 370, 228006},
			{119, 220005, 20, 255, 220005},
			{119, 221005, 21, 256, 221005},
			{119, 222005, 22, 257, 222005},
			{119, 223005, 23, 258, 223005},
			{121, 224004, 24, 280, 224004},
			{121, 225004, 25, 281, 225004},
			{122, 201009, 1, 666, 201009},
			{122, 202009, 2, 667, 202009},
			{122, 203009, 3, 668, 203009},
			{123, 209009, 9, 747, 209009},
			{123, 210009, 10, 748, 210009},
			{123, 211009, 11, 749, 211009},
			{123, 212009, 12, 750, 212009},
			{123, 213009, 13, 751, 213009},
			{125, 217008, 17, 807, 217008},
			{125, 218008, 18, 808, 218008},
			{125, 219008, 19, 809, 219008},
			{126, 204008, 4, 810, 204008},
			{126, 205008, 5, 811, 205008},
			{126, 206008, 6, 813, 206008},
			{126, 207008, 7, 814, 207008},
			{126, 208008, 8, 815, 208008},
			{127, 201022, 1, 2257, 201022},
			{127, 202022, 2, 2257, 202022},
			{127, 203022, 3, 2257, 203022},
			{127, 204021, 4, 2257, 204021},
			{127, 205022, 5, 2257, 205022},
			{127, 206021, 6, 2257, 206021},
			{127, 207021, 7, 2257, 207021},
			{127, 208022, 8, 2257, 208022},
			{127, 209023, 9, 2257, 209023},
			{127, 210022, 10, 2257, 210022},
			{127, 211023, 11, 2257, 211023},
			{127, 212023, 12, 2257, 212023},
			{127, 213022, 13, 2257, 213022},
			{127, 214022, 14, 2257, 214022},
			{127, 215022, 15, 2257, 215022},
			{127, 216022, 16, 2257, 216022},
			{127, 217022, 17, 2257, 217022},
			{127, 218022, 18, 2257, 218022},
			{127, 219022, 19, 2257, 219022},
			{127, 220020, 20, 2257, 220020},
			{127, 221020, 21, 2257, 221020},
			{127, 222020, 22, 2257, 222020},
			{127, 223020, 23, 2257, 223020},
			{127, 224020, 24, 2257, 224020},
			{127, 225020, 25, 2257, 225020},
			{127, 226020, 26, 2257, 226020},
			{127, 227020, 27, 2257, 227020},
			{127, 228020, 28, 2257, 228020},
			{128, 1023, 1, 730, 1023},
			{128, 2023, 2, 730, 2023},
			{128, 3023, 3, 730, 3023},
			{128, 4023, 4, 731, 4023},
			{128, 5023, 5, 732, 5023},
			{128, 6023, 6, 733, 6023},
			{128, 7023, 7, 732, 7023},
			{128, 8023, 8, 731, 8023},
			{128, 9023, 9, 735, 9023},
			{128, 10023, 10, 734, 10023},
			{128, 11024, 11, 735, 11024},
			{128, 12023, 12, 734, 12023},
			{128, 13024, 13, 734, 13024},
			{128, 14023, 14, 736, 14023},
			{128, 15023, 15, 737, 15023},
			{128, 16023, 16, 738, 16023},
			{128, 17023, 17, 740, 17023},
			{128, 18023, 18, 739, 18023},
			{128, 19023, 19, 739, 19023},
			{128, 20023, 20, 742, 20023},
			{128, 21023, 21, 741, 21023},
			{128, 22023, 22, 742, 22023},
			{128, 23025, 23, 741, 23025},
			{128, 24027, 24, 743, 24027},
			{128, 25023, 25, 744, 25023},
			{128, 26023, 26, 746, 26023},
			{128, 27023, 27, 745, 27023},
			{128, 28023, 28, 746, 28023},
			{132, 226008, 26, 614, 226008},
			{132, 227008, 27, 615, 227008},
			{132, 228008, 28, 616, 228008},
			{140, 1014, 1, 602, 1014},
			{140, 2014, 2, 603, 2014},
			{140, 3014, 3, 605, 3014},
			{140, 4014, 4, 603, 4014},
			{140, 5014, 5, 604, 5014},
			{140, 6014, 6, 604, 6014},
			{140, 7014, 7, 605, 7014},
			{140, 8014, 8, 602, 8014},
			{140, 9014, 9, 605, 9014},
			{140, 10014, 10, 602, 10014},
			{140, 11015, 11, 605, 11015},
			{140, 12014, 12, 604, 12014},
			{140, 13014, 13, 603, 13014},
			{140, 14014, 14, 605, 14014},
			{140, 15014, 15, 604, 15014},
			{140, 16014, 16, 602, 16014},
			{140, 17014, 17, 603, 17014},
			{140, 18014, 18, 602, 18014},
			{140, 19014, 19, 604, 19014},
			{140, 20014, 20, 603, 20014},
			{140, 21014, 21, 604, 21014},
			{140, 22014, 22, 605, 22014},
			{140, 23014, 23, 602, 23014},
			{140, 24014, 24, 603, 24014},
			{140, 25014, 25, 604, 25014},
			{140, 26014, 26, 603, 26014},
			{140, 27014, 27, 605, 27014},
			{140, 28014, 28, 602, 28014},
			{141, 1013, 1, 613, 1013},
			{141, 2013, 2, 613, 2013},
			{141, 3013, 3, 613, 3013},
			{141, 4013, 4, 613, 4013},
			{141, 5013, 5, 613, 5013},
			{141, 6013, 6, 613, 6013},
			{141, 7013, 7, 613, 7013},
			{141, 8013, 8, 613, 8013},
			{141, 9013, 9, 613, 9013},
			{141, 10013, 10, 613, 10013},
			{141, 11014, 11, 613, 11014},
			{141, 12013, 12, 613, 12013},
			{141, 13013, 13, 613, 13013},
			{141, 14013, 14, 613, 14013},
			{141, 15013, 15, 613, 15013},
			{141, 16013, 16, 613, 16013},
			{141, 17013, 17, 613, 17013},
			{141, 18013, 18, 613, 18013},
			{141, 19013, 19, 613, 19013},
			{141, 20013, 20, 613, 20013},
			{141, 21013, 21, 613, 21013},
			{141, 22013, 22, 613, 22013},
			{141, 23013, 23, 613, 23013},
			{141, 24013, 24, 613, 24013},
			{141, 25013, 25, 613, 25013},
			{141, 26013, 26, 2078, 26013},
			{141, 27013, 27, 613, 27013},
			{141, 28013, 28, 613, 28013},
			{142, 224009, 24, 919, 224009},
			{142, 225009, 25, 920, 225009},
			{143, 217013, 17, 2018, 217013},
			{143, 218013, 18, 2019, 218013},
			{143, 219013, 19, 2020, 219013},
			{144, 201016, 1, 2055, 201016},
			{144, 202016, 2, 2056, 202016},
			{144, 203016, 3, 2057, 203016},
			{145, 220010, 20, 821, 220010},
			{145, 221010, 21, 822, 221010},
			{145, 222010, 22, 823, 222010},
			{145, 223010, 23, 824, 223010},
			{146, 1020, 1, 791, 1020},
			{146, 2020, 2, 791, 2020},
			{146, 3020, 3, 792, 3020},
			{146, 4020, 4, 792, 4020},
			{146, 5020, 5, 791, 5020},
			{146, 6020, 6, 792, 6020},
			{146, 7020, 7, 791, 7020},
			{146, 8020, 8, 791, 8020},
			{146, 9020, 9, 791, 9020},
			{146, 10020, 10, 792, 10020},
			{146, 11021, 11, 792, 11021},
			{146, 12020, 12, 791, 12020},
			{146, 13020, 13, 791, 13020},
			{146, 14020, 14, 792, 14020},
			{146, 15020, 15, 792, 15020},
			{146, 16020, 16, 791, 16020},
			{146, 17020, 17, 791, 17020},
			{146, 18020, 18, 792, 18020},
			{146, 19020, 19, 792, 19020},
			{146, 20020, 20, 791, 20020},
			{146, 21020, 21, 792, 21020},
			{146, 22020, 22, 791, 22020},
			{146, 23022, 23, 792, 23022},
			{146, 24024, 24, 791, 24024},
			{146, 25020, 25, 792, 25020},
			{146, 26020, 26, 2061, 26020},
			{146, 27020, 27, 791, 27020},
			{146, 28020, 28, 792, 28020},
			{146, 387001, 87, 2082, 387001},
			{146, 388001, 88, 2081, 388001},
			{146, 389001, 89, 2080, 389001},
			{147, 204017, 4, 2103, 204017},
			{147, 205018, 5, 2104, 205018},
			{147, 206017, 6, 2105, 206017},
			{147, 207017, 7, 2106, 207017},
			{147, 208018, 8, 2107, 208018},
			{148, 1029, 1, 921, 1029},
			{148, 2029, 2, 921, 2029},
			{148, 3029, 3, 921, 3029},
			{148, 4029, 4, 921, 4029},
			{148, 5029, 5, 921, 5029},
			{148, 6029, 6, 921, 6029},
			{148, 7029, 7, 921, 7029},
			{148, 8029, 8, 921, 8029},
			{148, 9031, 9, 921, 9031},
			{148, 10031, 10, 921, 10031},
			{148, 11032, 11, 921, 11032},
			{148, 12031, 12, 921, 12031},
			{148, 13032, 13, 921, 13032},
			{148, 14029, 14, 921, 14029},
			{148, 15029, 15, 921, 15029},
			{148, 16029, 16, 921, 16029},
			{148, 17029, 17, 921, 17029},
			{148, 18029, 18, 921, 18029},
			{148, 19029, 19, 921, 19029},
			{148, 20029, 20, 921, 20029},
			{148, 21029, 21, 921, 21029},
			{148, 22029, 22, 921, 22029},
			{148, 23031, 23, 921, 23031},
			{148, 24033, 24, 921, 24033},
			{148, 25029, 25, 921, 25029},
			{148, 26029, 26, 921, 26029},
			{148, 27030, 27, 921, 27030},
			{148, 28030, 28, 921, 28030},
			{149, 226019, 26, 2418, 226019},
			{149, 227019, 27, 2419, 227019},
			{149, 228019, 28, 2420, 228019},
			{167, 201018, 1, 979, 201018},
			{167, 202018, 2, 980, 202018},
			{167, 203018, 3, 981, 203018},
			{167, 204016, 4, 982, 204016},
			{167, 205017, 5, 983, 205017},
			{167, 206016, 6, 984, 206016},
			{167, 207016, 7, 985, 207016},
			{167, 208017, 8, 986, 208017},
			{167, 209017, 9, 987, 209017},
			{167, 210017, 10, 988, 210017},
			{167, 211017, 11, 989, 211017},
			{167, 212017, 12, 990, 212017},
			{167, 213017, 13, 991, 213017},
			{167, 214017, 14, 992, 214017},
			{167, 215017, 15, 993, 215017},
			{167, 216017, 16, 994, 216017},
			{167, 217018, 17, 995, 217018},
			{167, 218018, 18, 996, 218018},
			{167, 219018, 19, 997, 219018},
			{167, 220016, 20, 998, 220016},
			{167, 221016, 21, 999, 221016},
			{167, 222016, 22, 2000, 222016},
			{167, 223016, 23, 2001, 223016},
			{167, 224015, 24, 2002, 224015},
			{167, 225015, 25, 2003, 225015},
			{167, 226013, 26, 2004, 226013},
			{167, 227013, 27, 2005, 227013},
			{167, 228013, 28, 2006, 228013},
			{168, 209018, 9, 2172, 209018},
			{168, 210018, 10, 2173, 210018},
			{168, 211018, 11, 2174, 211018},
			{168, 212018, 12, 2175, 212018},
			{168, 213018, 13, 2176, 213018},
			{169, 224008, 24, 575, 224008},
			{169, 225008, 25, 576, 225008},
			{170, 1039, 1, 796, 1039},
			{170, 2039, 2, 796, 2039},
			{170, 3039, 3, 796, 3039},
			{170, 4039, 4, 796, 4039},
			{170, 5039, 5, 796, 5039},
			{170, 6039, 6, 796, 6039},
			{170, 7039, 7, 796, 7039},
			{170, 8039, 8, 796, 8039},
			{170, 9041, 9, 796, 9041},
			{170, 10041, 10, 796, 10041},
			{170, 11042, 11, 796, 11042},
			{170, 12041, 12, 796, 12041},
			{170, 13042, 13, 796, 13042},
			{170, 14039, 14, 796, 14039},
			{170, 15039, 15, 796, 15039},
			{170, 16039, 16, 796, 16039},
			{170, 17039, 17, 796, 17039},
			{170, 18039, 18, 796, 18039},
			{170, 19039, 19, 796, 19039},
			{170, 20040, 20, 796, 20040},
			{170, 21039, 21, 796, 21039},
			{170, 22039, 22, 796, 22039},
			{170, 23041, 23, 796, 23041},
			{170, 24043, 24, 796, 24043},
			{170, 25039, 25, 796, 25039},
			{170, 26039, 26, 796, 26039},
			{170, 27039, 27, 796, 27039},
			{170, 28039, 28, 796, 28039},
			{170, 378001, 78, 2229, 378001},
			{170, 379001, 79, 2229, 379001},
			{170, 380001, 80, 2229, 380001},
			{170, 381001, 81, 2229, 381001},
			{170, 383001, 83, 2229, 383001},
			{170, 384001, 84, 2229, 384001},
			{170, 385001, 85, 2229, 385001},
			{170, 386001, 86, 2229, 386001},
			{170, 387002, 87, 2229, 387002},
			{170, 388002, 88, 2229, 388002},
			{170, 389002, 89, 2229, 389002},
			{172, 214018, 14, 2207, 214018},
			{172, 215018, 15, 2208, 215018},
			{172, 216018, 16, 2209, 216018},
			{173, 226014, 26, 2235, 226014},
			{173, 227014, 27, 2236, 227014},
			{173, 228014, 28, 2237, 228014},
			{174, 310010, 10, 2223, 310010},
			{174, 315010, 15, 2225, 315010},
			{174, 318010, 18, 2219, 318010},
			{174, 324010, 24, 2221, 324010},
			{174, 327010, 27, 2227, 327010},
			{178, 201019, 1, 2295, 1035},
			{178, 202019, 2, 2296, 2035},
			{178, 203019, 3, 2297, 3035},
			{178, 204018, 4, 2298, 4035},
			{178, 205019, 5, 2299, 5035},
			{178, 206018, 6, 2300, 6035},
			{178, 207018, 7, 2301, 7035},
			{178, 208019, 8, 2302, 8035},
			{178, 209020, 9, 2303, 9037},
			{178, 210019, 10, 2304, 10037},
			{178, 211020, 11, 2305, 11038},
			{178, 212020, 12, 2306, 12037},
			{178, 213019, 13, 2307, 13038},
			{178, 214019, 14, 2308, 14035},
			{178, 215019, 15, 2309, 15035},
			{178, 216019, 16, 2310, 16035},
			{178, 217019, 17, 2311, 17035},
			{178, 218019, 18, 2312, 18035},
			{178, 219019, 19, 2313, 19035},
			{178, 220017, 20, 2314, 20036},
			{178, 221017, 21, 2315, 21035},
			{178, 222017, 22, 2316, 22035},
			{178, 223017, 23, 2317, 23037},
			{178, 224017, 24, 2318, 24039},
			{178, 225017, 25, 2319, 25035},
			{178, 226016, 26, 2320, 26035},
			{178, 227016, 27, 2321, 27035},
			{178, 228016, 28, 2322, 28035},
			{180, 308010, 8, 2246, 308010},
			{180, 320010, 20, 2248, 320010},
			{181, 303010, 3, 2386, 303010},
			{181, 304010, 4, 2388, 304010},
			{181, 309010, 9, 2390, 309010},
			{181, 323010, 23, 2392, 323010},
			{182, 305010, 5, 2431, 305010},
			{182, 311010, 11, 2425, 311010},
			{182, 317010, 17, 2421, 317010},
			{182, 321010, 21, 2423, 321010},
			{182, 325010, 25, 2427, 325010},
			{182, 326010, 26, 2429, 326010},
			{184, 301010, 1, 2405, 301010},
			{184, 328010, 28, 2407, 328010},
			{185, 302010, 2, 2475, 302010},
			{185, 306010, 6, 2477, 306010},
			{185, 313010, 13, 2469, 313010},
			{185, 316010, 16, 2473, 316010},
			{185, 319010, 19, 2471, 319010},
			{186, 304014, 4, 2492, 304014},
			{186, 305014, 5, 2494, 305014},
			{186, 306014, 6, 2496, 306014},
			{186, 307014, 7, 2498, 307014},
			{186, 308014, 8, 2500, 308014},
			{186, 324014, 24, 2502, 324014},
			{186, 325014, 25, 2504, 325014},
			{189, 307010, 7, 2596, 307010},
			{189, 312010, 12, 2592, 312010},
			{189, 314010, 14, 2600, 314010},
			{189, 322010, 22, 2604, 322010},
			{210, 201025, 1, 2682, 201025},
			{210, 202025, 2, 2686, 202025},
			{210, 203025, 3, 2684, 203025},
			{210, 204024, 4, 2682, 204024},
			{210, 205025, 5, 2686, 205025},
			{210, 206024, 6, 2686, 206024},
			{210, 207024, 7, 2684, 207024},
			{210, 208025, 8, 2684, 208025},
			{210, 209026, 9, 2684, 209026},
			{210, 210025, 10, 2686, 210025},
			{210, 211026, 11, 2686, 211026},
			{210, 212026, 12, 2682, 212026},
			{210, 213025, 13, 2682, 213025},
			{210, 214025, 14, 2682, 214025},
			{210, 215025, 15, 2684, 215025},
			{210, 216025, 16, 2686, 216025},
			{210, 217025, 17, 2684, 217025},
			{210, 218025, 18, 2686, 218025},
			{210, 219025, 19, 2682, 219025},
			{210, 220023, 20, 2682, 220023},
			{210, 221023, 21, 2686, 221023},
			{210, 222023, 22, 2684, 222023},
			{210, 223023, 23, 2682, 223023},
			{210, 224024, 24, 2682, 224024},
			{210, 225024, 25, 2684, 225024},
			{210, 226023, 26, 2684, 226023},
			{210, 227023, 27, 2682, 227023},
			{210, 228023, 28, 2686, 228023},
		};

		Il2CppObject* OutfitCall(void* instance, const char* name,
			std::initializer_list<Il2CppObject*> args = {}) {
			auto* klass = instance ? KlassOf(instance) : nullptr;
			for (; klass; klass = (Il2CppClass*)il2cpp_class_get_parent(klass)) {
				const auto* method = il2cpp_class_get_method_from_name(klass, name, static_cast<int>(args.size()));
				if (method && method->methodPointer)
					return method->Invoke<Il2CppObject*>((Il2CppObject*)instance, args);
			}
			const std::string qualifiedSuffix = std::string(".") + name;
			for (klass = instance ? KlassOf(instance) : nullptr; klass; klass = il2cpp_class_get_parent(klass)) {
				void* next = nullptr;
				while (const auto* method = il2cpp_class_get_methods(klass, &next)) {
					if (method->methodPointer && method->parameters_count == args.size() &&
						std::string_view(method->name).ends_with(qualifiedSuffix))
						return method->Invoke<Il2CppObject*>((Il2CppObject*)instance, args);
				}
			}
			return nullptr;
		}

		int OutfitNumber(void* instance, const char* getter) {
			auto* value = OutfitCall(instance, getter);
			return value ? value->unbox_value<int>() : 0;
		}

		const MethodInfo* GetOutfitSetByIdMethod(void* service) {
			for (void* klass = KlassOf(service); klass; klass = il2cpp_class_get_parent(klass)) {
				void* iterator = nullptr;
				while (const auto* method = il2cpp_class_get_methods(klass, &iterator)) {
					if (!method->methodPointer || method->parameters_count != 1) continue;
					const std::string_view name(method->name);
					if (name != "GetCostumeSetData" && !name.ends_with(".GetCostumeSetData")) continue;
					const char* type = il2cpp_symbols::il2cpp_method_get_param_type_name(method, 0);
					if (type && (strcmp(type, "Int32") == 0 || strcmp(type, "System.Int32") == 0)) return method;
				}
			}
			return nullptr;
		}

		struct OutfitArray {
			void* data = nullptr;
			int count = 0;
		};

		OutfitArray OutfitList(void* list) {
			const char* type = list ? RunwayDump::ClassNameOf(list) : nullptr;
			if (!type) return {};
			if (strcmp(type, "List`1") == 0) {
				const int count = RunwayDump::ReadInt(list, "_size");
				void* items = RunwayDump::ReadPtr(list, "_items");
				if (items && count >= 0 && RunwayDump::ArrayLength(items) >= count) return {items, count};
				return {};
			}
			if (std::string_view(type).ends_with("[]")) return {list, RunwayDump::ArrayLength(list)};
			return {};
		}

		bool OutfitIntListContains(void* values, int wanted) {
			const auto list = OutfitList(values);
			const char* type = list.data ? RunwayDump::ClassNameOf(list.data) : nullptr;
			if (!type || strcmp(type, "Int32[]") != 0) return false;
			for (int i = 0; i < list.count; ++i) {
				if (*reinterpret_cast<const int*>(il2cpp_array_addr_with_size(list.data, sizeof(int), i)) == wanted)
					return true;
			}
			return false;
		}

		const std::unordered_set<int>& NightParadiseOriginalCoats();

		bool IsArchivedOriginalOutfit(void* set, void* costume, int song) {
			if (!costume) return false;
			const auto key = std::pair(song, RunwayDump::ReadInt(set, "<Id>k__BackingField"));
			const auto end = std::end(kMvArchivedOriginalOutfits);
			const auto entry = std::lower_bound(std::begin(kMvArchivedOriginalOutfits), end, key,
				[](const MvOriginalOutfitEntry& row, const auto& wanted) {
					return std::pair(row.song, row.setId) < wanted;
				});
			return entry != end && entry->song == key.first && entry->setId == key.second &&
				entry->actor == RunwayDump::ReadInt(costume, "<MstCharacterInfoId>k__BackingField") &&
				entry->model == RunwayDump::ReadInt(costume, "<ResourceId>k__BackingField") &&
				entry->hairId == RunwayDump::ReadInt(set, "<MstHairstyleId>k__BackingField");
		}

		int OriginalOutfitPriority(void* set, int song) {
			if (!set || song <= 0) return 0;
			const int costumeId = RunwayDump::ReadInt(set, "<MstCostumeId>k__BackingField");
			if (song == 167 && costumeId >= 200000 && costumeId < 300000 &&
				NightParadiseOriginalCoats().contains(costumeId)) return 4;
			void* costume = RunwayDump::ReadPtr(set, "<Costume>k__BackingField");
			const bool linked = OutfitIntListContains(RunwayDump::ReadPtr(set, "<MstSongIdList>k__BackingField"), song);
			if (linked && costume && RunwayDump::ReadInt(costume, "<ResourceId>k__BackingField") != 1) return 3;
			if (IsArchivedOriginalOutfit(set, costume, song)) return 2;
			return linked ? 1 : 0;
		}

		void BindNightParadiseOriginalOutfits(void* changer) {
			constexpr int song = 167;
			if (RunwayDump::ReadInt(changer, "mstSongId") != song) return;
			const auto sets = OutfitList(CenterCutSceneTableRows(TryMasterData(), "CostumeSets"));
			static void* boundSets = nullptr;
			if (!sets.data || sets.data == boundSets) return;
			const auto& nativeCoats = NightParadiseOriginalCoats();
			if (nativeCoats.empty()) return;
			auto* intClass = il2cpp_class_from_name(il2cpp_get_corlib(), "System", "Int32");
			if (!intClass) return;
			int linked = 0;
			for (int i = 0; i < sets.count; ++i) {
				void* set = il2cpp_symbols::array_get_value(sets.data, i);
				if (!set) continue;
				const int costume = RunwayDump::ReadInt(set, "<MstCostumeId>k__BackingField");
				if (costume < 200000 || costume >= 300000 || !nativeCoats.contains(costume) ||
					RunwayDump::ReadInt(set, "<Id>k__BackingField") != costume) continue;
				void* old = RunwayDump::ReadPtr(set, "<MstSongIdList>k__BackingField");
				if (OutfitIntListContains(old, song)) continue;
				auto* field = FieldOf(KlassOf(set), "<MstSongIdList>k__BackingField");
				const char* typeName = field && field->type ? il2cpp_type_get_name(field->type) : nullptr;
				if (!typeName || (!strstr(typeName, "IReadOnlyList") && !strstr(typeName, "Int32[]"))) continue;
				const auto ids = OutfitList(old);
				const char* oldType = ids.data ? RunwayDump::ClassNameOf(ids.data) : nullptr;
				if (old && (!oldType || strcmp(oldType, "Int32[]") != 0)) continue;
				auto* songs = il2cpp_array_new(intClass, ids.count + 1);
				if (!songs) continue;
				for (int j = 0; j < ids.count; ++j)
					*reinterpret_cast<int*>(il2cpp_array_addr_with_size(songs, sizeof(int), j)) =
						*reinterpret_cast<const int*>(il2cpp_array_addr_with_size(ids.data, sizeof(int), j));
				*reinterpret_cast<int*>(il2cpp_array_addr_with_size(songs, sizeof(int), ids.count)) = song;
				il2cpp_field_set_value_object(set, field, songs);
				++linked;
			}
			boundSets = sets.data;
			Log(std::format("[original-mv-outfit] song={} registered {} native outfit sets", song, linked));
		}

		HOOK_ORIG_TYPE LiveUnitEasyCostumeChanger_MvOriginalCostumeExists_orig;
		bool LiveUnitEasyCostumeChanger_MvOriginalCostumeExists_hook(void* self, void* method) {
			try { BindNightParadiseOriginalOutfits(self); } catch (...) {}
			if (HOOK_CAST_CALL(bool, LiveUnitEasyCostumeChanger_MvOriginalCostumeExists)(self, method)) return true;
			try {
				const int song = RunwayDump::ReadInt(self, "mstSongId");
				const auto sets = OutfitList(CenterCutSceneTableRows(TryMasterData(), "CostumeSets"));
				for (int i = 0; i < sets.count; ++i)
					if (OriginalOutfitPriority(il2cpp_symbols::array_get_value(sets.data, i), song)) return true;
			} catch (...) {}
			return false;
		}

		void ApplyMissingOriginalOutfit(void* changer, void* idol) {
			const int song = RunwayDump::ReadInt(changer, "mstSongId");
			const int actor = OutfitNumber(idol, "get_CharacterId");
			void* current = OutfitCall(idol, "get_CostumeSet");
			void* service = RunwayDump::ReadPtr(changer, "costumeService");
			if (song <= 0 || actor <= 0 || !current || !service) return;
			const int currentId = OutfitNumber(OutfitCall(current, "get_Costume"), "get_MstCostumeId");
			const auto sets = OutfitList(CenterCutSceneTableRows(TryMasterData(), "CostumeSets"));
			std::vector<std::tuple<int, int, int>> candidates;
			int highestPriority = 0;
			int currentPriority = 0;
			for (int i = 0; i < sets.count; ++i) {
				void* set = il2cpp_symbols::array_get_value(sets.data, i);
				const int priority = OriginalOutfitPriority(set, song);
				if (!priority) continue;
				void* costume = RunwayDump::ReadPtr(set, "<Costume>k__BackingField");
				if (!costume || RunwayDump::ReadInt(costume, "<MstCharacterInfoId>k__BackingField") != actor) continue;
				const int costumeId = RunwayDump::ReadInt(set, "<MstCostumeId>k__BackingField");
				if (costumeId == currentId)
					currentPriority = std::max(currentPriority, priority);
				if (priority < highestPriority) continue;
				if (priority > highestPriority) {
					candidates.clear();
					highestPriority = priority;
				}
				candidates.emplace_back(RunwayDump::ReadInt(set, "<SortId>k__BackingField"),
					RunwayDump::ReadInt(set, "<Id>k__BackingField"), costumeId);
			}
			if (currentPriority >= highestPriority) return;
			const auto* getSet = GetOutfitSetByIdMethod(service);
			if (!getSet) return;
			std::sort(candidates.begin(), candidates.end());
			for (const auto& [sortId, setId, expectedCostume] : candidates) {
				int id = setId;
				void* outfit = getSet->Invoke<Il2CppObject*>((Il2CppObject*)service, {reinterpret_cast<Il2CppObject*>(&id)});
				void* costume = OutfitCall(outfit, "get_Costume");
				if (OutfitNumber(costume, "get_MstCharacterInfoId") != actor) continue;
				const int targetId = OutfitNumber(costume, "get_MstCostumeId");
				if (targetId != expectedCostume || targetId <= 0 || !OutfitCall(outfit, "get_Hairstyle")) continue;
				OutfitCall(current, "CopyFrom", {static_cast<Il2CppObject*>(outfit)});
				if (OutfitNumber(OutfitCall(current, "get_Costume"), "get_MstCostumeId") != targetId) continue;
				Log(std::format("[original-mv-outfit] song={} actor={} costume={} set={}", song, actor, targetId, id));
				return;
			}
		}

		HOOK_ORIG_TYPE LiveUnitEasyCostumeChanger_ChangeLiveIdolCostume_orig;
		void LiveUnitEasyCostumeChanger_ChangeLiveIdolCostume_hook(void* self, int choice, void* idols,
			bool allDressOrdered, void* method) {
			constexpr int mvOriginal = 1;
			if (choice == mvOriginal) {
				try { BindNightParadiseOriginalOutfits(self); } catch (...) {}
			}
			HOOK_CAST_CALL(void, LiveUnitEasyCostumeChanger_ChangeLiveIdolCostume)(self, choice, idols, allDressOrdered, method);
			if (choice != mvOriginal || !self || !idols) return;
			try {
				const auto list = OutfitList(idols);
				Log(std::format("[original-mv-outfit] apply song={} lineup={}",
					RunwayDump::ReadInt(self, "mstSongId"), RunwayDump::ClassNameOf(idols)));
				if (list.data) {
					for (int i = 0; i < list.count; ++i)
						ApplyMissingOriginalOutfit(self, il2cpp_symbols::array_get_value(list.data, i));
					return;
				}
				// The recommend popup can supply a LINQ projection of the edited lineup.
				void* iterator = OutfitCall(idols, "GetEnumerator");
				for (int i = 0; iterator && i < 16; ++i) {
					auto* next = OutfitCall(iterator, "MoveNext");
					if (!next || !next->unbox_value<bool>()) break;
					ApplyMissingOriginalOutfit(self, OutfitCall(iterator, "get_Current"));
				}
				OutfitCall(iterator, "Dispose");
			} catch (...) { Log("[original-mv-outfit] fallback failed"); }
		}

		namespace ExtraSpreadVocals {
			constexpr int songId = 5;
			constexpr std::pair<int, std::string_view> roles[]{
				{78,"mami"}, {79,"ami"}, {80,"azusa"}, {81,"ritsuko"}, {83,"iori"}, {84,"yayoi"},
				{85,"miki"}, {86,"chihaya"}, {87,"takane"}, {88,"makoto"}, {89,"haruka"},
			};
			const MethodInfo* loadLocalCache = nullptr;
			Il2CppClass* cacheClass = nullptr;
			HOOK_ORIG_TYPE loadCueSheetOriginal;
			HOOK_ORIG_TYPE loadAndGetOriginal;
			HOOK_ORIG_TYPE initializeVocalsOriginal;
			HOOK_ORIG_TYPE candidateOriginal;
			HOOK_ORIG_TYPE eligibleOriginal;
			HOOK_ORIG_TYPE candidateAllOriginal;
			HOOK_ORIG_TYPE validCueOriginal;
			HOOK_ORIG_TYPE partsIdsOriginal;
			std::unordered_set<int> installedRoles;

			std::string CueName(int actor, std::string_view role) {
				return std::format("005_STWing_{:02}{}", actor, role);
			}

			std::filesystem::path CuePath(const std::string& name) {
				return std::filesystem::absolute(std::filesystem::path("extra-mv-vocals") / (name + ".acb"));
			}

			const MethodInfo* Method(const char* ns, const char* klass, const char* name, int count) {
				auto* type = (Il2CppClass*)ViewDiag::find_class_anywhere(ns, klass);
				return type ? il2cpp_class_get_method_from_name(type, name, count) : nullptr;
			}

			bool ParamIs(const MethodInfo* method, int index, const char* type) {
				const char* name = method ? il2cpp_symbols::il2cpp_method_get_param_type_name(method, index) : nullptr;
				if (!name) return false;
				const char* shortName = strrchr(type, '.');
				return strcmp(name, type) == 0 || (shortName && strcmp(name, shortName + 1) == 0);
			}

			std::string CueBasename(Il2CppString* label) {
				if (!label) return {};
				std::string name = label->ToUtf8String();
				const auto slash = name.find_last_of("/\\");
				if (slash != std::string::npos) name.erase(0, slash + 1);
				std::transform(name.begin(), name.end(), name.begin(), [](unsigned char ch) {
					return static_cast<char>(std::tolower(ch));
				});
				if (name.ends_with(".acb")) name.resize(name.size() - 4);
				return name;
			}

			constexpr std::string_view cuePrefix = "005_stwing_";

			const std::pair<int, std::string_view>* RoleForCue(const std::string& name) {
				if (!name.starts_with(cuePrefix)) return nullptr;
				auto suffix = std::string_view(name).substr(cuePrefix.size());
				const auto text = suffix.find_first_not_of("0123456789");
				const auto numeric = suffix.substr(0, text);
				int id = 0;
				if (!numeric.empty()) {
					if (numeric.size() > 4) return nullptr;
					for (char ch : numeric) id = id * 10 + ch - '0';
					suffix.remove_prefix(numeric.size());
				}
				for (const auto& role : roles) {
					if (!installedRoles.contains(role.first)) continue;
					if (id && id != role.first) continue;
					if (suffix == role.second || (id && suffix.empty())) return &role;
				}
				return nullptr;
			}

			void PrimeLocalBank(void* sound, Il2CppString* label) {
				if (installedRoles.empty() || !sound || !label) return;
				const auto name = CueBasename(label);
				const auto* role = RoleForCue(name);
				if (!role) return;
				auto* cache = RunwayDump::ReadPtr(sound, "atomCache");
				if (!cache) return;

				auto* key = reinterpret_cast<Il2CppObject*>(label);
				Il2CppObject* item = nullptr;
				OutfitCall(cache, "TryGetValue", {key, reinterpret_cast<Il2CppObject*>(&item)});
				if (OutfitCall(item, "get_Handle")) return;
				const auto path = CuePath(CueName(role->first, role->second));
				std::error_code ec;
				if (!std::filesystem::is_regular_file(path, ec)) return;
				if (!item) {
					item = (Il2CppObject*)il2cpp_object_new(cacheClass);
					if (!item) return;
					OutfitCall(item, ".ctor", {key});
				}
				auto* file = reinterpret_cast<Il2CppObject*>(il2cpp_symbols::NewWStr(path.wstring()));
				Il2CppObject* error = nullptr;
				Il2CppObject* args[]{file, nullptr};
				reflection::InvokeInTry(loadLocalCache, item, args, &error, "Load local Spread voice");
				if (error || !OutfitCall(item, "get_Handle")) {
					Log(std::format("[extra-mv-vocals] CRI failed to load {} actor={}", name, role->first));
					return;
				}
				OutfitCall(cache, "set_Item", {key, item});
				Log(std::format("[extra-mv-vocals] native cache {} actor={}", name, role->first));
			}

			void* LoadCueSheet(void* result, void* self, Il2CppString* label, uintptr_t ct, const MethodInfo* method) {
				PrimeLocalBank(self, label);
				return reinterpret_cast<void*(*)(void*, void*, Il2CppString*, uintptr_t, const MethodInfo*)>(
					loadCueSheetOriginal)(result, self, label, ct, method);
			}

			void* LoadAndGet(void* result, void* self, Il2CppString* label, uintptr_t ct, const MethodInfo* method) {
				// A populated cache lets the native task retain and return its own CriAtomCache.
				PrimeLocalBank(self, label);
				return reinterpret_cast<void*(*)(void*, void*, Il2CppString*, uintptr_t, const MethodInfo*)>(
					loadAndGetOriginal)(result, self, label, ct, method);
			}

			void* InitializeVocals(void* result, void* self, Il2CppString* music, void* characters,
				int mode, int soundEffect, int soloIndex, const MethodInfo* method) {
				if (g_lastMvSongId == songId && !installedRoles.empty() && mode != 0 && characters &&
					CueBasename(music) == "005_stwing") {
					const int count = RunwayDump::ArrayLength(characters);
					auto* start = static_cast<Il2CppObject*>(g_lastStartData);
					auto* cast = start ? GetLiveStartDataOnStageIdols(start) : nullptr;
					if (count > 0 && count <= 16 && RunwayDump::ArrayLength(cast) == count) {
						auto* stringClass = (Il2CppClass*)ViewDiag::find_class_anywhere("System", "String");
						auto* adjusted = stringClass ? il2cpp_array_new(stringClass, count) : nullptr;
						if (adjusted) {
							std::string names;
							for (int i = 0; i < count; ++i) {
								auto* idol = static_cast<managed::UnitIdol*>(il2cpp_symbols::array_get_value(cast, i));
								auto* token = static_cast<Il2CppString*>(il2cpp_symbols::array_get_value(characters, i));
								const int actor = idol ? UnitIdol::GetCharaId(idol) : 0;
								const std::string original = token ? token->ToUtf8String() : std::string{};
								const auto role = std::find_if(std::begin(roles), std::end(roles),
									[actor](const auto& pair) { return pair.first == actor; });
								if (role != std::end(roles) && installedRoles.contains(actor)) {
									const auto canonical = CueName(actor, role->second);
									token = il2cpp_string_new(canonical.c_str() + cuePrefix.size());
								}
								il2cpp_symbols::array_set_value(adjusted, token, i);
								names += std::format(" [{}:{}=>{}]", actor, original, token ? token->ToUtf8String() : "");
							}
							characters = adjusted;
							Log(std::format("[extra-mv-vocals] initialize mode={} solo={}{}", mode, soloIndex, names));
						}
					} else {
						Log(std::format("[extra-mv-vocals] voice slots={} cast={}", count, RunwayDump::ArrayLength(cast)));
					}
				}
				return reinterpret_cast<void*(*)(void*, void*, Il2CppString*, void*, int, int, int, const MethodInfo*)>(
					initializeVocalsOriginal)(result, self, music, characters, mode, soundEffect, soloIndex, method);
			}

			bool VoiceAvailable(void* music, int actor) {
				return installedRoles.contains(actor) &&
					OutfitNumber(OutfitCall(music, "get_Master"), "get_Id") == songId;
			}

			bool Candidate(void* self, void* idol, const MethodInfo* method) {
				return VoiceAvailable(self, OutfitNumber(idol, "get_CharacterId")) ||
					reinterpret_cast<bool(*)(void*, void*, const MethodInfo*)>(candidateOriginal)(self, idol, method);
			}

			bool Eligible(void* self, void* idol, const MethodInfo* method) {
				return VoiceAvailable(self, OutfitNumber(idol, "get_CharacterId")) ||
					reinterpret_cast<bool(*)(void*, void*, const MethodInfo*)>(eligibleOriginal)(self, idol, method);
			}

			bool CandidateAll(void* self, void* idol, const MethodInfo* method) {
				return VoiceAvailable(self, OutfitNumber(idol, "get_CharacterId")) ||
					reinterpret_cast<bool(*)(void*, void*, const MethodInfo*)>(candidateAllOriginal)(self, idol, method);
			}

			bool ValidCue(void* self, Il2CppString* label, const MethodInfo* method) {
				return RoleForCue(CueBasename(label)) ||
					reinterpret_cast<bool(*)(void*, Il2CppString*, const MethodInfo*)>(validCueOriginal)(self, label, method);
			}

			void* PartsIds(void* self, const MethodInfo* method) {
				if (OutfitNumber(OutfitCall(self, "get_Master"), "get_Id") == songId) {
					auto* ids = RunwayDump::ReadPtr(self, "limitedVocalSeparatedCharacterIds");
					for (const auto& [actor, name] : roles) {
						if (!installedRoles.contains(actor)) continue;
						int id = actor;
						OutfitCall(ids, "Add", {reinterpret_cast<Il2CppObject*>(&id)});
					}
				}
				return reinterpret_cast<void*(*)(void*, const MethodInfo*)>(partsIdsOriginal)(self, method);
			}

			void AddPartsCharacters(void* master) {
				if (!master || installedRoles.empty()) return;
				auto* table = RunwayDump::ReadPtr(master, "SongPartsCharacters");
				const auto rows = OutfitList(CenterCutSceneTableRows(master, "SongPartsCharacters"));
				if (!rows.count) return;
				void* row = nullptr;
				int insertAt = rows.count;
				for (int i = 0; i < rows.count; ++i) {
					auto* entry = il2cpp_symbols::array_get_value(rows.data, i);
					const int id = OutfitNumber(entry, "get_MstSongId");
					if (id == songId) { row = entry; break; }
					if (id > songId) { insertAt = i; break; }
				}
				const bool isNew = row == nullptr;
				void* ids = row ? OutfitCall(row, "get_MstCharacterIdList") : nullptr;
				if (isNew) {
					auto* sample = il2cpp_symbols::array_get_value(rows.data, 0);
					auto* sampleIds = OutfitCall(sample, "get_MstCharacterIdList");
					if (!sampleIds) return;
					row = il2cpp_object_new(KlassOf(sample));
					ids = il2cpp_object_new(KlassOf(sampleIds));
					if (!row || !ids) return;
					OutfitCall(row, ".ctor");
					OutfitCall(ids, ".ctor");
					int id = songId;
					OutfitCall(row, "set_MstSongId", {reinterpret_cast<Il2CppObject*>(&id)});
					OutfitCall(row, "set_MstCharacterIdList", {(Il2CppObject*)ids});
					for (int actor = 1; actor <= 28; ++actor)
						OutfitCall(ids, "Add", {reinterpret_cast<Il2CppObject*>(&actor)});
				}
				int added = 0;
				for (const auto& [actor, name] : roles) {
					if (!installedRoles.contains(actor) || OutfitIntListContains(ids, actor)) continue;
					int id = actor;
					OutfitCall(ids, "Add", {reinterpret_cast<Il2CppObject*>(&id)});
					if (OutfitIntListContains(ids, actor)) ++added;
				}
				if (isNew && added) {
					auto* field = FieldOf(KlassOf(table), "data");
					auto* array = field ? il2cpp_array_new(KlassOf(row), rows.count + 1) : nullptr;
					if (!array) return;
					for (int i = 0; i < rows.count + 1; ++i)
						il2cpp_symbols::array_set_value(array,
							i == insertAt ? row : il2cpp_symbols::array_get_value(rows.data, i - (i > insertAt)), i);
					il2cpp_field_set_value_object(table, field, array);
				}
				Log(std::format("[extra-mv-vocals] song={} voices added={}, new row={}", songId, added, isNew));
			}

			void Install() {
				cacheClass = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "CriAtomCache");
				loadLocalCache = Method("PRISM", "CriAtomCache", "_loadHandle", 2);
				if (!cacheClass || !ParamIs(loadLocalCache, 0, "System.String") ||
					!ParamIs(loadLocalCache, 1, "System.String")) {
					Log("[extra-mv-vocals] native CRI cache layout unavailable");
					return;
				}

				auto* module = GetModuleHandleW(L"GameAssembly.dll");
				auto valueSize = reinterpret_cast<int(*)(Il2CppClass*, unsigned*)>(GetProcAddress(module, "il2cpp_class_value_size"));
				const auto* load = Method("PRISM", "SoundManager", "LoadCueSheetAsync", 2);
				const auto* loadGet = Method("PRISM", "SoundManager", "LoadAndGetCueSheetAsync", 2);
				bool loading = false, getting = false;
				unsigned alignment = 0;
				if (auto* t = load && load->return_type ? il2cpp_type_get_class_or_element_class(load->return_type) : nullptr;
					valueSize && t && valueSize((Il2CppClass*)t, &alignment) == 16 && ParamIs(load, 0, "System.String") &&
					ParamIs(load, 1, "System.Threading.CancellationToken") &&
					strcmp(il2cpp_class_get_name(t), "UniTask") == 0) {
					loading = HookAt("SoundManager.LoadCueSheetAsync extra vocals", (void*)load->methodPointer,
						(void*)LoadCueSheet, loadCueSheetOriginal);
				}
				if (auto* t = loadGet && loadGet->return_type ? il2cpp_type_get_class_or_element_class(loadGet->return_type) : nullptr;
					valueSize && t && ParamIs(loadGet, 0, "System.String") &&
					ParamIs(loadGet, 1, "System.Threading.CancellationToken")) {
					const char* type = il2cpp_type_get_name(loadGet->return_type);
					const int size = valueSize((Il2CppClass*)t, &alignment);
					if (size > 8 && type && strstr(type, "UniTask") && strstr(type, "ValueTuple") &&
						strstr(type, "CriAtomCache")) {
						getting = HookAt("SoundManager.LoadAndGetCueSheetAsync extra vocals", (void*)loadGet->methodPointer,
							(void*)LoadAndGet, loadAndGetOriginal);
					}
					Log(std::format("[extra-mv-vocals] native async result size={} type={}", size, type ? type : ""));
				}
				if (getting) {
					for (const auto& [actor, role] : roles)
						if (std::filesystem::is_regular_file(CuePath(CueName(actor, role)))) installedRoles.insert(actor);
				}
				if (!installedRoles.empty()) {
					const auto* candidate = Method("PRISM.Live", "MusicData", "IsCandidateVocalSeparatedCharacter", 1);
					const auto* eligible = Method("PRISM.Live", "MusicData", "IsVocalSeparatedCharacter", 1);
					if (ParamIs(candidate, 0, "PRISM.Live.IIdol"))
						HookAt("MusicData.IsCandidateVocalSeparatedCharacter extra vocals",
							(void*)candidate->methodPointer, (void*)Candidate, candidateOriginal);
					if (ParamIs(eligible, 0, "PRISM.Live.IIdol"))
						HookAt("MusicData.IsVocalSeparatedCharacter extra vocals",
							(void*)eligible->methodPointer, (void*)Eligible, eligibleOriginal);
					const auto* all = Method("PRISM.Live", "MusicData", "IsCandidateAllCharacterVocalSeparated", 1);
					if (ParamIs(all, 0, "PRISM.Live.IIdol"))
						HookAt("MusicData.IsCandidateAllCharacterVocalSeparated extra vocals",
							(void*)all->methodPointer, (void*)CandidateAll, candidateAllOriginal);
					const auto* ids = Method("PRISM.Live", "MusicData", "GetLimitedVocalSeparatedCharacterIds", 0);
					if (ids && ids->methodPointer)
						HookAt("MusicData.GetLimitedVocalSeparatedCharacterIds extra vocals",
							(void*)ids->methodPointer, (void*)PartsIds, partsIdsOriginal);
					const auto* init = Method("PRISM.RhythmGame", "VocalSeparatedController", "InitializeAsync", 5);
					if (ParamIs(init, 0, "System.String") && ParamIs(init, 1, "System.String[]") &&
						valueSize && valueSize((Il2CppClass*)il2cpp_type_get_class_or_element_class(init->return_type), &alignment) == 16)
						HookAt("VocalSeparatedController.InitializeAsync extra vocals", (void*)init->methodPointer,
							(void*)InitializeVocals, initializeVocalsOriginal);
					auto* sound = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "SoundManager");
					void* iter = nullptr;
					while (sound) {
						const auto* valid = il2cpp_class_get_methods(sound, &iter);
						if (!valid) break;
						if (strcmp(valid->name, "IsValidCueSheet") == 0 && valid->parameters_count == 1 &&
							ParamIs(valid, 0, "System.String"))
							HookAt("SoundManager.IsValidCueSheet extra vocals",
								(void*)valid->methodPointer, (void*)ValidCue, validCueOriginal);
					}
				}
				Log(std::format("[extra-mv-vocals] available={} load={} get={}", installedRoles.size(), loading, getting));
			}
		}

		constexpr int kWetOutfitOffset = 40000000;
		constexpr int kFirstSwimsuitModel = 343;
		constexpr int kLastSwimsuitModel = 370;
		constexpr int kWetSwimsuitCount = kLastSwimsuitModel - kFirstSwimsuitModel + 1;

		int DrySwimsuitCostumeId(int id) {
			if (id <= kWetOutfitOffset) return 0;
			const int original = id - kWetOutfitOffset;
			for (const auto& entry : kMvArchivedOriginalOutfits)
				if (entry.song == 118 && entry.setId == original &&
					entry.model >= kFirstSwimsuitModel && entry.model <= kLastSwimsuitModel) return original;
			return 0;
		}

		int DrySwimsuitModelId(int id) {
			if (id <= kWetOutfitOffset) return 0;
			const int original = id - kWetOutfitOffset;
			return original >= kFirstSwimsuitModel && original <= kLastSwimsuitModel ? original : 0;
		}

		bool IsCollaborationWardrobeActor(int id) {
			return id >= 78 && id <= 90 && id != 82;
		}

		void* FindWardrobeMasterRow(void* rows, int id) {
			if (!rows) return nullptr;
			int first = 0, last = RunwayDump::ArrayLength(rows);
			while (first < last) {
				const int middle = first + (last - first) / 2;
				void* row = il2cpp_symbols::array_get_value(rows, middle);
				if (!row) return nullptr;
				const int rowId = RunwayDump::ReadInt(row, "<Id>k__BackingField");
				if (rowId == id) return row;
				if (rowId < id) first = middle + 1;
				else last = middle;
			}
			return nullptr;
		}

		bool SetWardrobeMasterId(void* row, const char* name, int id) {
			auto* field = FieldOf(KlassOf(row), name);
			if (!field) return false;
			il2cpp_field_set_value(row, field, &id);
			return true;
		}

		bool g_wetWardrobeReady = false;
		void* g_wetMasterRows = nullptr;
		std::unordered_set<void*> g_wetCharacters;
		void InstallWardrobeHooks();

		bool RegisterWetSwimsuitMasters(void* master) {
			void* costumeTable = master ? RunwayDump::ReadPtr(master, "Costumes") : nullptr;
			void* modelTable = master ? RunwayDump::ReadPtr(master, "CostumeResources") : nullptr;
			void* costumes = costumeTable ? RunwayDump::ReadPtr(costumeTable, "data") : nullptr;
			void* models = modelTable ? RunwayDump::ReadPtr(modelTable, "data") : nullptr;
			if (!costumes || !models) return false;
			if (costumes == g_wetMasterRows) return true;
			const int costumeCount = RunwayDump::ArrayLength(costumes);
			const int modelCount = RunwayDump::ArrayLength(models);
			if (costumeCount <= 0 || modelCount <= 0 ||
				RunwayDump::ReadInt(il2cpp_symbols::array_get_value(costumes, costumeCount - 1), "<Id>k__BackingField") >= kWetOutfitOffset ||
				RunwayDump::ReadInt(il2cpp_symbols::array_get_value(models, modelCount - 1), "<Id>k__BackingField") >= kWetOutfitOffset)
				return false;
			auto* costumeData = FieldOf(KlassOf(costumeTable), "data");
			auto* modelData = FieldOf(KlassOf(modelTable), "data");
			const auto* clone = il2cpp_class_get_method_from_name(
				il2cpp_class_from_name(il2cpp_get_corlib(), "System", "Object"), "MemberwiseClone", 0);
			void* costumeClass = KlassOf(il2cpp_symbols::array_get_value(costumes, 0));
			void* modelClass = KlassOf(il2cpp_symbols::array_get_value(models, 0));
			if (!clone || !clone->methodPointer || !costumeClass || !modelClass || !costumeData || !modelData) return false;
			void* allCostumes = il2cpp_array_new(costumeClass, costumeCount + kWetSwimsuitCount);
			void* allModels = il2cpp_array_new(modelClass, modelCount + kWetSwimsuitCount);
			if (!allCostumes || !allModels) return false;
			for (int i = 0; i < costumeCount; ++i)
				il2cpp_symbols::array_set_value(allCostumes, il2cpp_symbols::array_get_value(costumes, i), i);
			for (int i = 0; i < modelCount; ++i)
				il2cpp_symbols::array_set_value(allModels, il2cpp_symbols::array_get_value(models, i), i);
			int added = 0, previousId = 0;
			for (const auto& entry : kMvArchivedOriginalOutfits) {
				if (entry.song != 118 || entry.model < kFirstSwimsuitModel || entry.model > kLastSwimsuitModel) continue;
				if (added >= kWetSwimsuitCount || entry.setId <= previousId || entry.model != kFirstSwimsuitModel + added)
					return false;
				auto* costume = static_cast<Il2CppObject*>(FindWardrobeMasterRow(costumes, entry.setId));
				auto* model = static_cast<Il2CppObject*>(FindWardrobeMasterRow(models, entry.model));
				if (!costume || !model || entry.actor != RunwayDump::ReadInt(costume, "<MstCharacterInfoId>k__BackingField") ||
					entry.model != RunwayDump::ReadInt(costume, "<ResourceId>k__BackingField")) return false;
				auto* wetModel = clone->Invoke<Il2CppObject*>(model, {});
				auto* wetCostume = clone->Invoke<Il2CppObject*>(costume, {});
				if (!wetModel || !wetCostume) return false;
				auto* resource = FieldOf(KlassOf(wetCostume), "<Resource>k__BackingField");
				if (!resource ||
					!SetWardrobeMasterId(wetModel, "<Id>k__BackingField", kWetOutfitOffset + entry.model) ||
					!SetWardrobeMasterId(wetCostume, "<Id>k__BackingField", kWetOutfitOffset + entry.setId) ||
					!SetWardrobeMasterId(wetCostume, "<ResourceId>k__BackingField", kWetOutfitOffset + entry.model)) return false;
				il2cpp_field_set_value_object(wetCostume, resource, wetModel);
				il2cpp_symbols::array_set_value(allModels, wetModel, modelCount + added);
				il2cpp_symbols::array_set_value(allCostumes, wetCostume, costumeCount + added);
				previousId = entry.setId;
				++added;
			}
			if (added != kWetSwimsuitCount) return false;
			il2cpp_field_set_value_object(modelTable, modelData, allModels);
			il2cpp_field_set_value_object(costumeTable, costumeData, allCostumes);
			g_wetMasterRows = allCostumes;
			Log(std::format("[swimsuit-wardrobe] registered {} wet costume models", added));
			return true;
		}

		void AddWetSwimsuitEntries(void* list) {
			InstallWardrobeHooks();
			if (!g_wetWardrobeReady || !list) return;
			const int count = OutfitNumber(list, "get_Count");
			if (count <= 0 || count > 30000) return;
			auto* klass = KlassOf(list);
			const MethodInfo* add = nullptr;
			void* iterator = nullptr;
			while (const auto* method = il2cpp_class_get_methods(klass, &iterator)) {
				if (!method->methodPointer || method->parameters_count != 1 || strcmp(method->name, "Add") != 0) continue;
				const char* type = il2cpp_symbols::il2cpp_method_get_param_type_name(method, 0);
				if (type && (strcmp(type, "CostumeStatus") == 0 || strcmp(type, "T") == 0)) {
					add = method;
					break;
				}
			}
			if (!add || !RegisterWetSwimsuitMasters(TryMasterData())) return;
			std::unordered_map<int, Il2CppObject*> dry;
			std::unordered_set<int> present;
			for (int i = 0; i < count; ++i) {
				auto* status = OutfitCall(list, "get_Item", {reinterpret_cast<Il2CppObject*>(&i)});
				if (!status) continue;
				const int id = RunwayDump::ReadInt(status, "mstCostumeId_");
				if (DrySwimsuitCostumeId(id)) present.insert(id);
				const int model = RunwayDump::ReadInt(status, "resourceId_");
				if (model >= kFirstSwimsuitModel && model <= kLastSwimsuitModel &&
					DrySwimsuitCostumeId(kWetOutfitOffset + id)) dry.emplace(id, status);
			}
			int added = 0;
			for (const auto& [id, status] : dry) {
				if (present.contains(kWetOutfitOffset + id)) continue;
				auto* wet = OutfitCall(status, "Clone");
				if (!wet ||
					!SetWardrobeMasterId(wet, "mstCostumeId_", kWetOutfitOffset + id) ||
					!SetWardrobeMasterId(wet, "resourceId_", kWetOutfitOffset + RunwayDump::ReadInt(status, "resourceId_"))) continue;
				add->InvokeAsVoid(static_cast<Il2CppObject*>(list), {wet});
				++added;
			}
			if (added) Log(std::format("[swimsuit-wardrobe] added {} wet costume entries", added));
		}

		bool IsWetSwimsuitCharacter(void* character) {
			return g_wetCharacters.contains(character);
		}

		void ApplyWetSwimsuit(void* character) {
			if (!IsWetSwimsuitCharacter(character) || !RunwayDump::ReadPtr(character, "switchModels")) return;
			int wet = 1;
			OutfitCall(character, "SetSwitchModel",
				{reinterpret_cast<Il2CppObject*>(&wet), reinterpret_cast<Il2CppObject*>(il2cpp_string_new("Swimsuit"))});
		}

		HOOK_ORIG_TYPE AssembleCharacter_AssembleWet_orig;
		void* AssembleCharacter_AssembleWet_hook(void* assembly, void* parent, void* method) {
			void* character = HOOK_CAST_CALL(void*, AssembleCharacter_AssembleWet)(assembly, parent, method);
			if (!character || !assembly) return character;
			try {
				void* model = RunwayDump::ReadPtr(assembly, "<CostumeResource>k__BackingField");
				void* costume = RunwayDump::ReadPtr(assembly, "<Costume>k__BackingField");
				if (DrySwimsuitModelId(RunwayDump::ReadInt(model, "<Id>k__BackingField")) ||
					DrySwimsuitCostumeId(RunwayDump::ReadInt(costume, "<Id>k__BackingField"))) {
					g_wetCharacters.insert(character);
					ApplyWetSwimsuit(character);
				} else {
					g_wetCharacters.erase(character);
				}
			} catch (...) {}
			return character;
		}

		HOOK_ORIG_TYPE Character_DestroyWet_orig;
		void Character_DestroyWet_hook(void* self, void* method) {
			g_wetCharacters.erase(self);
			HOOK_CAST_CALL(void, Character_DestroyWet)(self, method);
		}

		// The x64 IL2CPP calls return UniTask<Sprite> through a caller-owned buffer.
		// Resolve the source thumbnail here, so the wardrobe still sees the wet costume's key.
		HOOK_ORIG_TYPE WardrobeCostumeIcon_orig;
		void* WardrobeCostumeIcon_hook(void* result, void* loader, int costumeId, uintptr_t ct, const MethodInfo* method) {
			if (const int original = DrySwimsuitCostumeId(costumeId)) costumeId = original;
			return HOOK_CAST_CALL(void*, WardrobeCostumeIcon)(result, loader, costumeId, ct, method);
		}

		HOOK_ORIG_TYPE WardrobeItemIcon_orig;
		void* WardrobeItemIcon_hook(void* result, void* loader, uint64_t key, uintptr_t withFrame, uintptr_t ct,
			const MethodInfo* method) {
			const int original = DrySwimsuitCostumeId(static_cast<int>(key >> 32));
			if (original) key = (static_cast<uint64_t>(original) << 32) | (key & 0xffffffffu);
			return HOOK_CAST_CALL(void*, WardrobeItemIcon)(result, loader, key, withFrame, ct, method);
		}

		HOOK_ORIG_TYPE WardrobeCollaborationCanWear_orig;
		bool WardrobeCollaborationCanWear_hook(void* status, int actor, bool allDressOrdered, void* method) {
			if (HOOK_CAST_CALL(bool, WardrobeCollaborationCanWear)(status, actor, allDressOrdered, method)) return true;
			if (!status || actor <= 0) return false;
			try {
				const int id = RunwayDump::ReadInt(status, "mstCostumeId_");
				if (!IsCollaborationWardrobeActor(actor) && !DrySwimsuitCostumeId(id)) return false;
				const int owner = RunwayDump::ReadInt(status, "mstCharacterInfoId_");
				if (id <= 0 || owner <= 0 || owner == actor) return false;
				void* costume = FindWardrobeMasterRow(CenterCutSceneTableRows(TryMasterData(), "Costumes"), id);
				return costume && RunwayDump::ReadInt(costume, "<MstCharacterInfoId>k__BackingField") == owner &&
					RunwayDump::ReadInt(costume, "<ResourceId>k__BackingField") > 0 &&
					RunwayDump::ReadPtr(costume, "<Resource>k__BackingField") &&
					LipReadBool(costume, "<IsWearableLive>k__BackingField");
			} catch (...) { return false; }
		}

		void InstallWardrobeHooks() {
			static std::once_flag once;
			std::call_once(once, [] {
				auto hook = [](const char* label, const char* namesp, const char* type, const char* member,
					int count, void* replacement, HOOK_ORIG_TYPE& original) {
					void* target = ViewDiag::find_method_anywhere(namesp, type, member, count);
					if (target && HookAt(label, target, replacement, original)) Log(std::format("[mv-outfits] {} installed", label));
				};
				hook("AssembleCharacter.Assemble", "PRISM", "AssembleCharacter", "Assemble", 2,
					(void*)AssembleCharacter_AssembleWet_hook, AssembleCharacter_AssembleWet_orig);
				hook("Character.OnDestroy", "PRISM", "Character", "OnDestroy", 0,
					(void*)Character_DestroyWet_hook, Character_DestroyWet_orig);
				hook("ResourceLoaderExtensions.LoadCostumeIconAsync", "PRISM.Interactions.Character",
					"ResourceLoaderExtensions", "LoadCostumeIconAsync", 3,
					(void*)WardrobeCostumeIcon_hook, WardrobeCostumeIcon_orig);
				hook("ResourceLoaderExtensions.LoadItemIconAsync", "PRISM.Interactions",
					"ResourceLoaderExtensions", "LoadItemIconAsync", 4,
					(void*)WardrobeItemIcon_hook, WardrobeItemIcon_orig);
				hook("CostumeStatusExtensions.CanWear", "PRISM.Domain", "CostumeStatusExtensions", "CanWear", 3,
					(void*)WardrobeCollaborationCanWear_hook, WardrobeCollaborationCanWear_orig);
				g_wetWardrobeReady = AssembleCharacter_AssembleWet_orig && Character_DestroyWet_orig &&
					(WardrobeCostumeIcon_orig || WardrobeItemIcon_orig);
				Log(std::format("[swimsuit-wardrobe] wet hooks ready={}", g_wetWardrobeReady));
			});
		}

		// The home screen uses the game's non-story outfit setting.
		constexpr int kOtherOutfitScene = 2;
		constexpr int kAllOutfitTypes = 15;
		thread_local bool g_creatingHomeWardrobe = false;

		bool IsHomeWardrobeBehaviour(void* self) {
			void* idol = self ? RunwayDump::ReadPtr(self, "idol") : nullptr;
			return idol && RunwayDump::ReadInt(idol, "<TargetSceneType>k__BackingField") == kOtherOutfitScene;
		}

		HOOK_ORIG_TYPE CasualCostumeChangeBehaviour_GetCostumeType_orig;
		int CasualCostumeChangeBehaviour_GetCostumeType_hook(void* self, const MethodInfo* method) {
			if (IsHomeWardrobeBehaviour(self)) return kAllOutfitTypes;
			return HOOK_CAST_CALL(int, CasualCostumeChangeBehaviour_GetCostumeType)(self, method);
		}

		HOOK_ORIG_TYPE CasualCostumeChangeBehaviour_CreateViewModel_orig;
		void* CasualCostumeChangeBehaviour_CreateViewModel_hook(void* self, void* parameter, uintptr_t ct,
			const MethodInfo* method) {
			struct RestoreHomeWardrobe {
				bool previous;
				~RestoreHomeWardrobe() { g_creatingHomeWardrobe = previous; }
			} restore{g_creatingHomeWardrobe};
			g_creatingHomeWardrobe = IsHomeWardrobeBehaviour(self);
			return HOOK_CAST_CALL(void*, CasualCostumeChangeBehaviour_CreateViewModel)(self, parameter, ct, method);
		}

		namespace FocusFraming {
			// Unity matrices store one column at a time, with x, y, z and w in each column.
			struct Matrix { float columns[4][4]; };
			static_assert(sizeof(Matrix) == 64);

			constexpr float radiansPerDegree = 0.017453292519943295f;

			Matrix AdjustProjection(Matrix original, float aspect, float clockwise, float scale) {
				const float cosine = std::cos(clockwise * radiansPerDegree);
				const float sine = std::sin(clockwise * radiansPerDegree);
				Matrix result = original;
				for (int column = 0; column < 4; ++column) {
					const auto& clip = original.columns[column];
					result.columns[column][0] = scale * (cosine * clip[0] + (sine / aspect) * clip[1]);
					result.columns[column][1] = scale * (-(sine * aspect) * clip[0] + cosine * clip[1]);
				}
				return result;
			}

			using WeakHandleNew = void*(*)(void* object, bool trackResurrection);
			WeakHandleNew newWeakHandle = nullptr;
			bool ready = false;

			template <typename T>
			bool ReadValue(void* instance, const char* getter, T& value) {
				auto* boxed = OutfitCall(instance, getter);
				if (!boxed) return false;
				value = boxed->unbox_value<T>();
				return true;
			}

			template <typename T>
			void WriteValue(void* instance, const char* setter, T value) {
				OutfitCall(instance, setter, {reinterpret_cast<Il2CppObject*>(&value)});
			}

			enum class CameraPath { Legacy, Cinemachine };
			enum class CameraMode { Normal = 0, Focus = 1, Fixed = 2 };

			namespace SplitScreen {
				bool Update(void* camera, void* owner, CameraPath source, CameraMode mode);
				void Stop();
				void Install();
				void SyncControlButtons(void* view, void* owner);
				HWND NormalFocusPreviewWindow();
				float TakeNormalFocusWheelDelta();
			}

			namespace FramingInput {
				struct State {
					int frame = -1;
					void* camera = nullptr;
					HWND window = nullptr;
					HWND cursorWindow = nullptr;
					CameraMode mode = CameraMode::Normal;
					int panel = -1;
					int clientHeight = 0;
					POINT cursor{};
					bool dragging = false;
					bool resetHeld = false;
				};
				State previous;

				bool Held(int key) { return (GetAsyncKeyState(key) & 0x8000) != 0; }

				HWND ForegroundGame() {
					HWND window = GetForegroundWindow();
					DWORD pid = 0;
					wchar_t klass[32]{};
					if (!window || !GetWindowThreadProcessId(window, &pid) || pid != GetCurrentProcessId() ||
						!GetClassNameW(window, klass, static_cast<int>(std::size(klass))) || lstrcmpW(klass, L"UnityWndClass") != 0)
						return nullptr;
					return window;
				}

				void LogOnce(bool active, bool& logged, const char* action) {
					if (active && !std::exchange(logged, true)) Log(std::format("[mv-camera-input] applied {}", action));
				}

				void Poll(void* camera, CameraPath source, CameraMode mode, int panel = -1, bool normalFocus = false) {
					if (g_enable_free_camera) return;
					static const auto* getFrame = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Time", "get_frameCount", 0);
					static const auto* getTime = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Time", "get_unscaledDeltaTime", 0);
					static const auto* scroll = il2cpp_symbols_logged::get_method("UnityEngine.InputLegacyModule.dll", "UnityEngine", "Input", "get_mouseScrollDelta", 0);
					if (!getFrame || !getTime || !getFrame->methodPointer || !getTime->methodPointer) return;
					const int frame = reinterpret_cast<int(*)(const MethodInfo*)>(getFrame->methodPointer)(getFrame);
					if (frame == previous.frame) return;
					State current{};
					current.frame = frame;
					current.camera = camera;
					current.mode = mode;
					current.panel = panel;
					current.window = ForegroundGame();
					if (!current.window) {
						previous = current;
						return;
					}
					current.cursorWindow = current.window;
					POINT screenCursor{};
					RECT client{};
					bool cursorValid = GetCursorPos(&screenCursor) != FALSE;
					if (normalFocus && cursorValid) {
						HWND preview = SplitScreen::NormalFocusPreviewWindow();
						RECT previewRect{};
						if (preview && GetWindowRect(preview, &previewRect) && PtInRect(&previewRect, screenCursor))
							current.cursorWindow = preview;
					}
					current.cursor = screenCursor;
					const bool overGame = cursorValid && ScreenToClient(current.cursorWindow, &current.cursor) &&
						GetClientRect(current.cursorWindow, &client) && PtInRect(&client, current.cursor);
					if (overGame) current.clientHeight = client.bottom;
					current.dragging = overGame && Held(VK_RBUTTON);

					const float rawTime = reinterpret_cast<float(*)(const MethodInfo*)>(getTime->methodPointer)(getTime);
					const float seconds = std::isfinite(rawTime) ? std::clamp(rawTime, 0.0f, 0.1f) : 0.0f;
					const float moveX = static_cast<float>(Held('L')) - static_cast<float>(Held('J'));
					const float moveY = static_cast<float>(Held('I')) - static_cast<float>(Held('K'));
					const float moveStep = 1.5f * seconds / std::max(1.0f, std::hypot(moveX, moveY));
					if (mode == CameraMode::Focus && !normalFocus) {
						previous = current;
						if (moveStep && (moveX || moveY)) {
							NudgeMvFocusFraming(moveX * moveStep, moveY * moveStep);
							static bool logged = false;
							LogOnce(true, logged, "focus IJKL pan");
						}
						return;
					}

					static bool running[2]{};
					bool& logged = running[static_cast<int>(source)];
					if (!std::exchange(logged, true)) Log(std::format("[mv-camera-input] sampling path={} scroll={}",
						source == CameraPath::Legacy ? "legacy" : "cinemachine", scroll && scroll->methodPointer));
					current.resetHeld = Held('R');
					const State last = std::exchange(previous, current);
					const bool continuous = last.camera == current.camera && last.window == current.window &&
						last.cursorWindow == current.cursorWindow && last.mode == current.mode && frame - last.frame <= 3;
					if (current.resetHeld && (!continuous || !last.resetHeld)) {
						if (normalFocus) ResetMvNormalFocusFraming();
						else ResetMvFixedPanel(panel);
						static bool reported = false;
						LogOnce(true, reported, normalFocus ? "normal focus reset" : "reset");
						return;
					}

					const float x = static_cast<float>(Held('D')) - static_cast<float>(Held('A'));
					const float y = static_cast<float>(Held('W')) - static_cast<float>(Held('S'));
					const float step = seconds / std::max(1.0f, std::hypot(x, y));
					const float roll = 75 * seconds * (static_cast<float>(Held('E')) - static_cast<float>(Held('Q')));
					const float keyboardZoom = 3 * seconds * (static_cast<float>(Held('X')) - static_cast<float>(Held('Z')));
					float wheelZoom = 0;
					if (overGame) {
						if (normalFocus && current.cursorWindow != current.window) {
							float wheel = SplitScreen::TakeNormalFocusWheelDelta();
							if (wheel == 0 && scroll && scroll->methodPointer) {
								auto* value = scroll->Invoke<Il2CppObject*>(nullptr, {});
								if (value) wheel = value->unbox_value<Vector2_t>().y;
							}
							if (std::isfinite(wheel)) wheelZoom = std::clamp(wheel, -4.0f, 4.0f) * 0.25f;
						} else if (scroll && scroll->methodPointer) {
							auto* value = scroll->Invoke<Il2CppObject*>(nullptr, {});
							if (value) {
								const float wheel = value->unbox_value<Vector2_t>().y;
								if (std::isfinite(wheel)) wheelZoom = std::clamp(wheel, -4.0f, 4.0f) * 0.25f;
							}
						}
					}

					float dragX = 0, dragY = 0;
					if (current.dragging && continuous && last.panel == panel && last.dragging && current.clientHeight > 0) {
						const float scale = 50.0f / current.clientHeight;
						dragX = (current.cursor.x - last.cursor.x) * scale;
						dragY = (last.cursor.y - current.cursor.y) * scale;
					}
					const bool shift = Held(VK_SHIFT);
					const float yaw = shift ? 0 : 45 * x * step + dragX;
					const float pitch = shift ? 0 : 45 * y * step + dragY;
					const float panX = moveX * moveStep + (shift ? 1.5f * x * step + 0.03f * dragX : 0);
					const float panY = moveY * moveStep + (shift ? 1.5f * y * step + 0.03f * dragY : 0);
					const float zoom = keyboardZoom + wheelZoom;
					if (yaw || pitch || roll || panX || panY || zoom) {
						if (normalFocus) NudgeMvNormalFocusFraming(yaw, pitch, roll, panX, panY, zoom);
						else NudgeMvFixedFraming(yaw, pitch, roll, panX, panY, zoom, panel);
					}

					static bool keyboardTurnLogged, keyboardPanLogged, keyboardZoomLogged, mouseTurnLogged, mousePanLogged, wheelLogged, rollLogged;
					const char* prefix = normalFocus ? "normal focus " : "fixed ";
					auto logAction = [&](bool active, bool& loggedAction, const char* action) {
						if (active && !std::exchange(loggedAction, true))
							Log(std::format("[mv-camera-input] applied {}{}", prefix, action));
					};
					logAction(!shift && (x || y), keyboardTurnLogged, "keyboard turn");
					logAction(moveX || moveY || (shift && (x || y)), keyboardPanLogged, "keyboard pan");
					logAction(keyboardZoom != 0, keyboardZoomLogged, "keyboard zoom");
					logAction(!shift && (dragX || dragY), mouseTurnLogged, "mouse turn");
					logAction(shift && (dragX || dragY), mousePanLogged, "mouse pan");
					logAction(wheelZoom != 0, wheelLogged, "mouse zoom");
					logAction(roll != 0, rollLogged, "keyboard roll");
				}
			}

			struct BarLayout {
				Vector2_t minAnchor, maxAnchor, minOffset, maxOffset;

				bool Read(void* rect) {
					return ReadValue(rect, "get_anchorMin", minAnchor) && ReadValue(rect, "get_anchorMax", maxAnchor) &&
						ReadValue(rect, "get_offsetMin", minOffset) && ReadValue(rect, "get_offsetMax", maxOffset);
				}

				void Write(void* rect) const {
					WriteValue(rect, "set_anchorMin", minAnchor);
					WriteValue(rect, "set_anchorMax", maxAnchor);
					WriteValue(rect, "set_offsetMin", minOffset);
					WriteValue(rect, "set_offsetMax", maxOffset);
				}
			};

			struct PortraitMask {
				void* viewHandle = nullptr;
				bool portrait = false;
				bool applied = false;
				CameraPath path = CameraPath::Legacy;
				float aspect = 0;
				float scale = 1;
				BarLayout native[2]{};

				void* View() const { return viewHandle ? il2cpp_gchandle_get_target(viewHandle) : nullptr; }

				void Restore() {
					if (!std::exchange(applied, false)) return;
					void* view = View();
					if (!view) return;
					native[0].Write(RunwayDump::ReadPtr(view, "leftBox"));
					native[1].Write(RunwayDump::ReadPtr(view, "rightBox"));
				}

				float Fit(float windowAspect, CameraPath source) {
					if (!portrait) return 1.0f;
					if (applied && windowAspect == aspect && source == path) return scale;
					Restore();
					void* view = View();
					if (!view) return 1;
					void* left = RunwayDump::ReadPtr(view, "leftBox");
					void* right = RunwayDump::ReadPtr(view, "rightBox");
					void* parent = OutfitCall(left, "get_parent");
					if (!parent || OutfitCall(right, "get_parent") != parent ||
						!native[0].Read(left) || !native[1].Read(right)) return 1;

					// The stock LiveInGameView masks a portrait aperture at 3:4 on wider displays.
					const float portraitWidth = std::min(windowAspect, 0.75f);
					scale = std::min(windowAspect, 1 / portraitWidth);
					const float marginX = std::max(0.0f, (1 - scale / windowAspect) / 2);
					const float marginY = std::max(0.0f, (1 - scale * portraitWidth) / 2);
					if (marginX > marginY) {
						BarLayout{{0, 0}, {marginX, 1}, {}, {}}.Write(left);
						BarLayout{{1 - marginX, 0}, {1, 1}, {}, {}}.Write(right);
					} else {
						BarLayout{{0, 0}, {1, marginY}, {}, {}}.Write(left);
						BarLayout{{0, 1 - marginY}, {1, 1}, {}, {}}.Write(right);
					}
					applied = true;
					aspect = windowAspect;
					path = source;
					Log(std::format("[focus-framing] portrait frame scale={:.3f} side={:.3f} top={:.3f}", scale, marginX, marginY));
					return scale;
				}
			};
			PortraitMask portraitMask;
			bool liveViewClosing = false;
			unsigned liveViewRevision = 0;

			void LeaveFramingView() {
				if (!GetMvKeepFraming(false)) ResetMvFraming(false);
				if (!GetMvKeepFraming(true)) {
					ResetMvFraming(true);
					ResetMvSplitFraming();
				}
				SplitScreen::Stop();
				FramingInput::previous = {};
			}

			HOOK_ORIG_TYPE SetupBoxes_orig;
			void SetupBoxes_hook(void* self, bool portrait, const MethodInfo* method) {
				portraitMask.Restore();
				if (portraitMask.View() != self) {
					if (portraitMask.viewHandle) {
						LeaveFramingView();
						il2cpp_gchandle_free(portraitMask.viewHandle);
					}
					portraitMask.viewHandle = newWeakHandle(self, false);
					++liveViewRevision;
				}
				HOOK_CAST_CALL(void, SetupBoxes)(self, portrait, method);
				portraitMask.portrait = portrait;
				liveViewClosing = false;
			}

			HOOK_ORIG_TYPE ResizeBoxes_orig;
			void ResizeBoxes_hook(void* self, uint8_t unit, const MethodInfo* method) {
				if (portraitMask.View() == self) portraitMask.Restore();
				HOOK_CAST_CALL(void, ResizeBoxes)(self, unit, method);
			}

			HOOK_ORIG_TYPE TerminateLiveView_orig;
			void* TerminateLiveView_hook(void* result, void* self, const MethodInfo* method) {
				if (portraitMask.View() == self) {
					liveViewClosing = true;
					LeaveFramingView();
					portraitMask.Restore();
					portraitMask.portrait = false;
					il2cpp_gchandle_free(std::exchange(portraitMask.viewHandle, nullptr));
					Log(std::format("[mv-framing] left live view keep-focus={} keep-fixed={}",
						GetMvKeepFraming(false), GetMvKeepFraming(true)));
				}
				return HOOK_CAST_CALL(void*, TerminateLiveView)(result, self, method);
			}

			struct CameraAccess {
				const MethodInfo* getCamera;
				const MethodInfo* getMode;

				static CameraAccess Resolve(void* owner) {
					void* klass = KlassOf(owner);
					if (!klass) return {};
					return {il2cpp_class_get_method_from_name(klass, "get_MainCamera", 0),
						il2cpp_class_get_method_from_name(klass, "get_Mode", 0)};
				}

				void* MainCamera(void* owner) const {
					if (!owner || !getCamera || !getCamera->methodPointer) return nullptr;
					return reinterpret_cast<void*(*)(void*, const MethodInfo*)>(getCamera->methodPointer)(owner, getCamera);
				}

				CameraMode Mode(void* owner) const {
					if (!owner || !getMode || !getMode->methodPointer) return CameraMode::Normal;
					const auto get = reinterpret_cast<int(*)(void*, const MethodInfo*)>(getMode->methodPointer);
					return static_cast<CameraMode>(get(owner, getMode));
				}
			};

			struct CameraOwner {
				void* handle = nullptr;
				CameraAccess access{};

				void Register(void* owner) {
					if (!newWeakHandle || !owner || Target() == owner) return;
					const auto methods = CameraAccess::Resolve(owner);
					if (!methods.getCamera || !methods.getMode) return;
					if (handle) il2cpp_gchandle_free(handle);
					handle = newWeakHandle(owner, false);
					access = methods;
				}

				void* Target() const {
					return handle ? il2cpp_gchandle_get_target(handle) : nullptr;
				}
			};
			CameraOwner modernOwner;
			void* modernType = nullptr;
			const MethodInfo* getOutputCamera = nullptr;

			const MethodInfo* getProjection = nullptr;
			const MethodInfo* setProjection = nullptr;
			const MethodInfo* resetProjection = nullptr;
			const MethodInfo* getWidth = nullptr;
			const MethodInfo* getHeight = nullptr;

			bool ReadProjection(void* camera, Matrix& matrix) {
				auto* boxed = getProjection->Invoke<Il2CppObject*>(static_cast<Il2CppObject*>(camera), {});
				if (!boxed) return false;
				matrix = boxed->unbox_value<Matrix>();
				return true;
			}

			void WriteProjection(void* camera, Matrix& matrix) {
				setProjection->InvokeAsVoid(static_cast<Il2CppObject*>(camera), {reinterpret_cast<Il2CppObject*>(&matrix)});
			}

			int PixelDimension(void* camera, const MethodInfo* method) {
				return reinterpret_cast<int(*)(void*, const MethodInfo*)>(method->methodPointer)(camera, method);
			}

			struct RenderFrame {
				void* camera = nullptr;
				void* transform = nullptr;
				Vector3_t originalPosition{};
				Vector3_t appliedPosition{};
				Quaternion_t originalRotation{};
				Quaternion_t appliedRotation{};
				Matrix originalProjection{};
				Matrix appliedProjection{};
				bool moved = false;
				bool turned = false;
				bool projectionChanged = false;
				bool wasCustom = false;
			};
			thread_local RenderFrame renderFrame;

			void RestoreFraming(void* camera) {
				if (!camera || renderFrame.camera != camera) return;
				RenderFrame frame = std::exchange(renderFrame, RenderFrame{});
				if (frame.moved) {
					Vector3_t current{};
					if (ReadValue(frame.transform, "get_localPosition", current) &&
						std::memcmp(&current, &frame.appliedPosition, sizeof(current)) == 0)
						WriteValue(frame.transform, "set_localPosition", frame.originalPosition);
				}
				if (frame.turned) {
					Quaternion_t current{};
					if (ReadValue(frame.transform, "get_localRotation", current) &&
						std::memcmp(&current, &frame.appliedRotation, sizeof(current)) == 0)
						WriteValue(frame.transform, "set_localRotation", frame.originalRotation);
				}
				if (!frame.projectionChanged) return;
				Matrix current{};
				if (!ReadProjection(camera, current) || std::memcmp(&current, &frame.appliedProjection, sizeof(Matrix)) != 0) return;
				if (frame.wasCustom) WriteProjection(camera, frame.originalProjection);
				else resetProjection->InvokeAsVoid(static_cast<Il2CppObject*>(camera), {});
			}

			void Turn(RenderFrame& frame, float yaw, float pitch) {
				if (!ReadValue(frame.transform, "get_localRotation", frame.originalRotation)) return;
				const float y = yaw * radiansPerDegree / 2;
				const float p = -pitch * radiansPerDegree / 2;
				const float cy = std::cos(y), sy = std::sin(y), cp = std::cos(p), sp = std::sin(p);
				const Quaternion_t offset{cy * sp, sy * cp, -sy * sp, cy * cp};
				const auto& r = frame.originalRotation;
				const Quaternion_t rotation{
					r.w * offset.x + r.x * offset.w + r.y * offset.z - r.z * offset.y,
					r.w * offset.y - r.x * offset.z + r.y * offset.w + r.z * offset.x,
					r.w * offset.z + r.x * offset.y - r.y * offset.x + r.z * offset.w,
					r.w * offset.w - r.x * offset.x - r.y * offset.y - r.z * offset.z};
				WriteValue(frame.transform, "set_localRotation", rotation);
				frame.turned = ReadValue(frame.transform, "get_localRotation", frame.appliedRotation);
			}

			void Translate(RenderFrame& frame, float clockwise, float horizontal, float vertical) {
				void* transform = frame.transform;
				Vector3_t position{}, right{}, up{};
				if (!ReadValue(transform, "get_localPosition", frame.originalPosition) ||
					!ReadValue(transform, "get_position", position) ||
					!ReadValue(transform, "get_right", right) || !ReadValue(transform, "get_up", up)) return;
				const float cosine = std::cos(clockwise * radiansPerDegree);
				const float sine = std::sin(clockwise * radiansPerDegree);
				const float x = horizontal * cosine - vertical * sine;
				const float y = horizontal * sine + vertical * cosine;
				const Vector3_t translated{position.x + x * right.x + y * up.x,
					position.y + x * right.y + y * up.y, position.z + x * right.z + y * up.z};
				WriteValue(transform, "set_position", translated);
				frame.moved = ReadValue(transform, "get_localPosition", frame.appliedPosition);
			}

			void ApplyFraming(void* camera, void* owner, CameraPath source, CameraMode mode) {
				if (liveViewClosing) return;
				if (SplitScreen::Update(camera, owner, source, mode)) return;
				float yaw = 0, pitch = 0, clockwise = 0, horizontal = 0, vertical = 0, zoom = 0;
				if (ready && camera && (mode == CameraMode::Focus || mode == CameraMode::Fixed))
					FramingInput::Poll(camera, source, mode);
				if (mode == CameraMode::Focus) GetMvFocusFraming(clockwise, horizontal, vertical);
				if (mode == CameraMode::Fixed) GetMvFixedFraming(yaw, pitch, clockwise, horizontal, vertical, zoom);
				const bool quarterTurn = camera && std::abs(std::abs(clockwise) - 90.0f) < 0.01f;
				if (!quarterTurn && portraitMask.applied && portraitMask.path == source) portraitMask.Restore();
				const bool turn = yaw != 0 || pitch != 0;
				const bool translate = horizontal != 0 || vertical != 0;
				const bool adjustProjection = clockwise != 0 || zoom != 0;
				if (!ready || !camera || (!turn && !translate && !adjustProjection)) return;

				RenderFrame frame{};
				frame.camera = camera;
				static unsigned fixedFrames[2]{};
				unsigned& fixedFrame = fixedFrames[static_cast<int>(source)];
				const bool sample = mode == CameraMode::Fixed && fixedFrame < 300 && (++fixedFrame == 1 || fixedFrame == 120 || fixedFrame == 300);
				Vector3_t nativePosition{};
				if (turn || translate || sample) frame.transform = OutfitCall(camera, "get_transform");
				if (sample) ReadValue(frame.transform, "get_position", nativePosition);
				if (turn) Turn(frame, yaw, pitch);
				if (translate) Translate(frame, clockwise, horizontal, vertical);
				if (adjustProjection) {
					const int width = PixelDimension(camera, getWidth);
					const int height = PixelDimension(camera, getHeight);
					if (width > 0 && height > 0 && ReadProjection(camera, frame.originalProjection)) {
						const float aspect = static_cast<float>(width) / height;
						const float scale = quarterTurn ? portraitMask.Fit(aspect, source) : 1.0f;
						// Keep the native camera's implicit or custom projection across frame updates.
						resetProjection->InvokeAsVoid(static_cast<Il2CppObject*>(camera), {});
						Matrix implicit{};
						frame.wasCustom = !ReadProjection(camera, implicit) ||
							std::memcmp(&implicit, &frame.originalProjection, sizeof(Matrix)) != 0;
						frame.appliedProjection = AdjustProjection(frame.originalProjection, aspect, clockwise, scale * std::exp2(zoom));
						WriteProjection(camera, frame.appliedProjection);
						frame.projectionChanged = true;
					}
				}
				if (frame.projectionChanged || frame.turned || frame.moved) renderFrame = frame;
				if (sample) {
					Matrix written{};
					const bool projectionApplied = frame.projectionChanged && ReadProjection(camera, written) &&
						std::memcmp(&written, &frame.appliedProjection, sizeof(written)) == 0;
					Log(std::format("[fixed-framing] path={} frame={} native=({:.3f},{:.3f},{:.3f}) moved={} turned={} projection={}",
						source == CameraPath::Legacy ? "legacy" : "cinemachine", fixedFrame,
						nativePosition.x, nativePosition.y, nativePosition.z, frame.moved, frame.turned, projectionApplied));
				}
			}

			void RestoreLegacy(void* self) {
				if (renderFrame.camera) RestoreFraming(RunwayDump::ReadPtr(self, "cameraCache"));
			}

			void ApplyLegacy(void* camera, void* owner, CameraMode mode) {
				if (camera) ApplyFraming(camera, owner, CameraPath::Legacy, mode);
			}

			HOOK_ORIG_TYPE ModernSetup_orig;
			HOOK_ORIG_TYPE ModernSetMode_orig;
			bool IsModernCameraOwner(void* owner) {
				if (!owner) return false;
				const auto* klass = KlassOf(owner);
				if (klass && klass == modernType) return true;
				const auto* name = RunwayDump::ClassNameOf(owner);
				return name && std::string_view(name).find("MvSceneCamerawork") != std::string_view::npos;
			}
			void ForceRandomAutoCamera(void* owner) {
				if (!g_randomMvForceAutoCamera.load(std::memory_order_relaxed) || !IsModernCameraOwner(owner)) return;
				const int current = OutfitNumber(owner, "get_Mode");
				const int normal = static_cast<int>(CameraMode::Normal);
				static std::unordered_set<uintptr_t> traced;
				if (traced.insert(reinterpret_cast<uintptr_t>(owner)).second)
					Log(std::format("[mv-random] modern camera owner scene=\"{}\" class={} mode={} active=1 ptr={}",
						g_lastMvSceneName, RunwayDump::ClassNameOf(owner) ? RunwayDump::ClassNameOf(owner) : "?",
						current, ViewDiag::ptr_str(owner)));
				if (current == normal) return;
				OutfitCall(owner, "set_Mode", {reinterpret_cast<Il2CppObject*>(const_cast<int*>(&normal))});
				int applied = OutfitNumber(owner, "get_Mode");
				if (applied != normal) {
					auto* klass = KlassOf(owner);
					auto* field = FieldOf(klass, "<Mode>k__BackingField");
					if (!field) field = FieldOf(klass, "Mode");
					if (!field) field = FieldOf(klass, "mode");
					if (field) {
						il2cpp_field_set_value(owner, field, const_cast<int*>(&normal));
						applied = OutfitNumber(owner, "get_Mode");
					}
				}
				Log(std::format("[mv-random] forced modern automatic camera mode {} -> {} scene=\"{}\" ptr={}",
					current, applied, g_lastMvSceneName, ViewDiag::ptr_str(owner)));
			}
			void ForceRandomAutoLegacyCamera(void* owner) {
				if (!g_randomMvForceAutoCamera.load(std::memory_order_relaxed) || !owner) return;
				const int current = RunwayDump::ReadInt(owner, "Mode");
				// This legacy manager does not expose a Mode field on all game versions.
				// A missing field is reported as -1; never call setters with that sentinel.
				if (current < 0) return;
				const int normal = static_cast<int>(CameraMode::Normal);
				if (current == normal) return;
				OutfitCall(owner, "set_Mode", {reinterpret_cast<Il2CppObject*>(const_cast<int*>(&normal))});
				int applied = RunwayDump::ReadInt(owner, "Mode");
				if (applied != normal) {
					auto* klass = KlassOf(owner);
					auto* field = FieldOf(klass, "<Mode>k__BackingField");
					if (!field) field = FieldOf(klass, "Mode");
					if (!field) field = FieldOf(klass, "mode");
					if (field) {
						il2cpp_field_set_value(owner, field, const_cast<int*>(&normal));
						applied = RunwayDump::ReadInt(owner, "Mode");
					}
				}
				Log(std::format("[mv-random] forced legacy automatic camera mode {} -> {} scene=\"{}\" owner={}",
					current, applied, g_lastMvSceneName, ViewDiag::ptr_str(owner)));
			}
			void ModernSetMode_hook(void* self, int mode, const MethodInfo* method) {
				const int requested = mode;
				const bool force = g_randomMvForceAutoCamera.load(std::memory_order_relaxed) && IsModernCameraOwner(self);
				if (g_randomMvForceAutoCamera.load(std::memory_order_relaxed) && IsModernCameraOwner(self) &&
					mode != static_cast<int>(CameraMode::Normal)) {
					mode = static_cast<int>(CameraMode::Normal);
				}
				HOOK_CAST_CALL(void, ModernSetMode)(self, mode, method);
				if (force && requested != mode)
					Log(std::format("[mv-random] intercepted camera mode request {} -> {} scene=\"{}\" ptr={}",
						requested, mode, g_lastMvSceneName, ViewDiag::ptr_str(self)));
			}

			void ModernSetup_hook(void* self, bool portrait, const MethodInfo* method) {
				HOOK_CAST_CALL(void, ModernSetup)(self, portrait, method);
				ForceRandomAutoCamera(self);
				if (g_randomMvForceAutoCamera.load(std::memory_order_relaxed))
					Log(std::format("[mv-random] modern Setup finished scene=\"{}\" mode={} ptr={}",
						g_lastMvSceneName, OutfitNumber(self, "get_Mode"), ViewDiag::ptr_str(self)));
				modernOwner.Register(self);
			}

			HOOK_ORIG_TYPE ControlUpdate_orig;
			void ControlUpdate_hook(void* self, const MethodInfo* method) {
				HOOK_CAST_CALL(void, ControlUpdate)(self, method);
				void* owner = RunwayDump::ReadPtr(self, "camerawork");
				ForceRandomAutoCamera(owner);
				if (g_randomMvForceAutoCamera.load(std::memory_order_relaxed) && IsModernCameraOwner(owner)) {
					static std::unordered_set<uintptr_t> tracedControls;
					if (tracedControls.insert(reinterpret_cast<uintptr_t>(owner)).second)
						Log(std::format("[mv-random] camera control active scene=\"{}\" mode={} owner={}",
							g_lastMvSceneName, OutfitNumber(owner, "get_Mode"), ViewDiag::ptr_str(owner)));
				}
				if (IsModernCameraOwner(owner)) modernOwner.Register(owner);
				SplitScreen::SyncControlButtons(self, owner);
			}

			HOOK_ORIG_TYPE BrainPush_orig;
			void BrainPush_hook(void* self, void* state, const MethodInfo* method) {
				const auto get = reinterpret_cast<void*(*)(void*, const MethodInfo*)>(getOutputCamera->methodPointer);
				void* camera = get(self, getOutputCamera);
				RestoreFraming(camera);
				HOOK_CAST_CALL(void, BrainPush)(self, state, method);
				void* owner = modernOwner.Target();
				if (camera && modernOwner.access.MainCamera(owner) == camera)
					ApplyFraming(camera, owner, CameraPath::Cinemachine, modernOwner.access.Mode(owner));
			}

			void Install() {
				const auto gameAssembly = GetModuleHandleW(L"GameAssembly.dll");
				newWeakHandle = gameAssembly ? reinterpret_cast<WeakHandleNew>(GetProcAddress(gameAssembly, "il2cpp_gchandle_new_weakref")) : nullptr;
				const auto camera = ViewDiag::find_class_anywhere("UnityEngine", "Camera");
				if (!camera) return;
				getProjection = il2cpp_class_get_method_from_name(camera, "get_projectionMatrix", 0);
				setProjection = il2cpp_class_get_method_from_name(camera, "set_projectionMatrix", 1);
				resetProjection = il2cpp_class_get_method_from_name(camera, "ResetProjectionMatrix", 0);
				getWidth = il2cpp_class_get_method_from_name(camera, "get_pixelWidth", 0);
				getHeight = il2cpp_class_get_method_from_name(camera, "get_pixelHeight", 0);
				for (const auto* method : {getProjection, setProjection, resetProjection, getWidth, getHeight})
					if (!method || !method->methodPointer) return;
				ready = true;
				if (!newWeakHandle || !il2cpp_gchandle_get_target || !il2cpp_gchandle_free) {
					Log("[focus-framing] weak camera references unavailable");
					return;
				}

				auto hook = [](const char* ns, const char* klass, const char* member, int count,
					void* replacement, HOOK_ORIG_TYPE& original) {
					void* target = ViewDiag::find_method_anywhere(ns, klass, member, count);
					const auto name = std::format("{}.{}", klass, member);
					return target && HookAt(name.c_str(), target, replacement, original);
				};
				const bool resize = hook("PRISM", "LiveInGameView", "<_setUpBox>b__6_0", 1, (void*)ResizeBoxes_hook, ResizeBoxes_orig);
				const bool boxes = resize && hook("PRISM", "LiveInGameView", "_setUpBox", 1, (void*)SetupBoxes_hook, SetupBoxes_orig);
				Log(std::format("[focus-framing] portrait masks installed={}", boxes));
				const bool exit = boxes && hook("PRISM", "LiveInGameView", "_terminateAsync", 0, (void*)TerminateLiveView_hook, TerminateLiveView_orig);
				Log(std::format("[mv-framing] view exit reset installed={}", exit));
				if (exit) SplitScreen::Install();
				constexpr const char* mv = "PRISM.Interactions.MV";
				modernType = ViewDiag::find_class_anywhere(mv, "MvSceneCamerawork");
				const bool setup = hook(mv, "MvSceneCamerawork", "Setup", 1, (void*)ModernSetup_hook, ModernSetup_orig);
				const bool setMode = hook(mv, "MvSceneCamerawork", "set_Mode", 1, (void*)ModernSetMode_hook, ModernSetMode_orig);
				Log(std::format("[mv-random] automatic camera hooks setup={} setMode={} class={}",
					setup, setMode, modernType ? 1 : 0));
				const bool control = hook("PRISM.Interactions.Live", "LiveMVCameraControlView", "Update", 0, (void*)ControlUpdate_hook, ControlUpdate_orig);
				const auto brain = ViewDiag::find_class_anywhere("Cinemachine", "CinemachineBrain");
				if (!brain) return;
				getOutputCamera = il2cpp_class_get_method_from_name(brain, "get_OutputCamera", 0);
				if (!getOutputCamera || !getOutputCamera->methodPointer) return;
				const bool output = hook("Cinemachine", "CinemachineBrain", "PushStateToUnityCamera", 1, (void*)BrainPush_hook, BrainPush_orig);
				if (!output) return;
				Log(std::format("[focus-framing] output camera hooks cinemachine={} setup={} controls={}", output, setup, control));
			}
		}

		extern void* g_liveButtonsPresenter;
		extern MethodInfo* g_liveStart2;
		extern MethodInfo* g_liveStartButtons;
		extern MethodInfo* g_liveInvoke1;
		bool TryClickUnityButton(void* obj, int depth);

		namespace MvTools {
			void* confirmHandle = nullptr;
			void* previewHandle = nullptr;
			void* selectionHandle = nullptr;
			void* savedCostume = nullptr;
			int savedActor = 0;
			std::atomic_int request{0};
			std::mutex queueMutex;
			std::string status;
			std::array<std::string, 3> outfitSources;
			using NamedEntries = std::vector<std::pair<int, std::string>>;
			using GroupList = std::vector<std::tuple<int, std::string, NamedEntries>>;
			struct GroupDressSnapshot { int actor = 0; void* handle = nullptr; };
			std::vector<GroupDressSnapshot> groupDressSnapshots;
			std::unordered_set<int> manuallyEditedGroupActors;
			int groupDressSongId = 0;
			ULONGLONG nextGroupDressRestoreAt = 0;
			constexpr int kSongGroupPj = 1000000001;
			constexpr int kSongGroupSolo = 1000000002;
			constexpr int kSongGroupOther = 1000000003;
			std::shared_ptr<const GroupList> songGroups, idolGroups;
			std::unordered_map<int, std::vector<int>> partSingersBySong;
			std::vector<int> chosenSongs, chosenIdols;
			struct SavedOutfit { int owner = 0, setId = 0, costumeId = 0; std::string name; void* costumeHandle = nullptr; };
			std::vector<SavedOutfit> savedOutfits;
			std::atomic_bool readToolData{false};
			int songKinds = 7, songPolicy = 0, randomPartsMode = 0, requestedCount = 3, requestedInterval = 5;
			int randomOutfitMode = 0, randomOutfitWearMode = 0, randomHairMode = 0;
			bool preferSongOutfit = false;
			int pendingSong = 0, pendingMode = 0;
			std::vector<int> pendingActors;
			ULONGLONG pendingUntil = 0;
			struct PlaylistEntry {
				void* music;
				int id, mode;
				std::string name;
				std::vector<int> actors;
			};
			std::vector<PlaylistEntry> playlist;
			size_t nextTrack = 0;
			int interval = 5;
			void* playingOverlay = nullptr;
			bool waitingForOverlay = false;
			bool startFallbackAttempted = false;
			ULONGLONG nextAt = 0, overlayDeadline = 0, pendingSince = 0, confirmationReadySince = 0, startFallbackAt = 0;

			void Remember(void*& handle, void* value) {
				if (handle) il2cpp_gchandle_free(std::exchange(handle, nullptr));
				if (value && FocusFraming::newWeakHandle) handle = FocusFraming::newWeakHandle(value, false);
			}

			void* Target(void* handle) { return handle ? il2cpp_gchandle_get_target(handle) : nullptr; }

			int PreviewActor(void* wardrobe) {
				auto* idol = OutfitCall(wardrobe, "GetPreviewUnitIdol");
				if (!idol) idol = OutfitCall(wardrobe, "get_PreviewUnitIdol");
				if (idol) {
					const int actor = UnitIdol::GetCharaId(reinterpret_cast<managed::UnitIdol*>(idol));
					if (actor > 0) return actor;
				}
				int actor = OutfitNumber(wardrobe, "get_CharacterId");
				if (actor <= 0) actor = RunwayDump::ReadInt(wardrobe, "CharacterId");
				return std::max(0, actor);
			}

			void ClearGroupDressSnapshots() {
				for (auto& snapshot : groupDressSnapshots)
					if (snapshot.handle) il2cpp_gchandle_free(std::exchange(snapshot.handle, nullptr));
				groupDressSnapshots.clear();
				manuallyEditedGroupActors.clear();
				groupDressSongId = 0;
				nextGroupDressRestoreAt = 0;
			}

			int PresenterSongId(void* presenter) {
				auto* model = RunwayDump::ReadPtr(presenter, "model");
				auto* music = OutfitCall(model, "get_MusicData");
				return OutfitNumber(OutfitCall(music, "get_Master"), "get_Id");
			}

			void ApplyGroupDressSnapshots(void* presenter);

			void RememberPresenter(void* presenter) {
				const int currentSong = PresenterSongId(presenter);
				if (!groupDressSnapshots.empty() && groupDressSongId > 0 && currentSong > 0 && currentSong != groupDressSongId)
					ClearGroupDressSnapshots();
				Remember(confirmHandle, presenter);
				if (!groupDressSnapshots.empty()) {
					nextGroupDressRestoreAt = GetTickCount64();
					ApplyGroupDressSnapshots(presenter);
				}
			}

			void SetStatus(std::string message) {
				Log("[mv-tools] " + message);
				std::lock_guard lock(queueMutex);
				status = std::move(message);
			}

			std::string String(void* obj, const char* getter) {
				auto* value = OutfitCall(obj, getter);
				if (!value) return {};
				const char* name = RunwayDump::ClassNameOf(value);
				if (!name) return {};
				const std::string_view type(name);
				if (type == "String") return Il2CppStrOf(value);
				if (type != "LocalizationKey") return {};
				const auto* instance = ExtraSpreadVocals::Method("ENTERPRISE.Localization", "LocalizationManager", "get_Instance", 0);
				if (!instance) return {};
				auto* manager = instance->Invoke<Il2CppObject*>(nullptr, {});
				auto* klass = (Il2CppClass*)KlassOf(manager);
				const auto* getText = klass ? il2cpp_class_get_method_from_name(klass, "GetText", 1) : nullptr;
				if (!ExtraSpreadVocals::ParamIs(getText, 0, "PRISM.Definitions.LocalizationKey")) return {};
				return Il2CppStrOf(getText->Invoke<Il2CppObject*>(manager,
					{static_cast<Il2CppObject*>(il2cpp_object_unbox(value))}));
			}

			bool Flag(void* obj, const char* getter, std::initializer_list<Il2CppObject*> args = {}) {
				auto* value = OutfitCall(obj, getter, args);
				return value && value->unbox_value<bool>();
			}

			void* Unit(void* model) {
				auto* current = OutfitCall(model, "get_CurrentUnit");
				if (OutfitCall(current, "get_Idols")) return current;
				return OutfitCall(current, "get_Value");
			}

			void RefreshFormation(void* model, void* unit, void* presenter) {
				OutfitCall(model, "_updateUnit", {static_cast<Il2CppObject*>(unit)});
				OutfitCall(presenter, "_invokeUpdateUnitListWindow");
			}

			int CostumeId(void* outfit);

			void ApplyGroupDressSnapshots(void* presenter) {
				if (!presenter || groupDressSnapshots.empty()) return;
				const int currentSong = PresenterSongId(presenter);
				if (groupDressSongId > 0 && currentSong > 0 && currentSong != groupDressSongId) {
					ClearGroupDressSnapshots();
					return;
				}
				auto* model = RunwayDump::ReadPtr(presenter, "model");
				auto* unit = Unit(model);
				const auto idols = OutfitList(OutfitCall(unit, "get_Idols"));
				if (!model || !unit || idols.count <= 0) return;
				int restored = 0;
				for (const auto& snapshot : groupDressSnapshots) {
					if (manuallyEditedGroupActors.contains(snapshot.actor)) continue;
					auto* saved = static_cast<Il2CppObject*>(Target(snapshot.handle));
					if (!saved) continue;
					for (int i = 0; i < idols.count; ++i) {
						auto* idol = static_cast<Il2CppObject*>(il2cpp_symbols::array_get_value(idols.data, i));
						if (OutfitNumber(idol, "get_CharacterId") != snapshot.actor) continue;
						auto* current = OutfitCall(idol, "get_CostumeSet");
						if (current && CostumeId(current) != CostumeId(saved)) {
							OutfitCall(current, "CopyFrom", {saved});
							if (CostumeId(current) == CostumeId(saved)) ++restored;
						}
						break;
					}
				}
				if (restored) {
					RefreshFormation(model, unit, presenter);
					Log(std::format("[mv-tools] re-applied group outfit snapshots restored={} manual={}",
						restored, manuallyEditedGroupActors.size()));
				}
			}

			std::string Family(std::string name) {
				const std::string_view close = "】";
				if (const size_t end = name.find(close); end != std::string::npos) {
					const size_t length = end + close.size();
					return name.substr(0, length) + (name.find("（濡れ）") == std::string::npos ? "" : "（濡れ）");
				}
				return name;
			}

			bool IsNamedDefaultHair(void* hair) {
				const auto name = String(hair, "get_Name");
				return name.ends_with("デフォルト髪型") || name.ends_with("默认发型") || name.ends_with("預設髮型");
			}

			struct Sets {
				void* service = nullptr;
				const MethodInfo* getSet = nullptr;
				OutfitArray rows;

				Il2CppObject* Get(int id) const {
					return getSet && id > 0 ? getSet->Invoke<Il2CppObject*>((Il2CppObject*)service,
						{reinterpret_cast<Il2CppObject*>(&id)}) : nullptr;
				}

				Il2CppObject* Default(int actor) const {
					int best = 0;
					std::unordered_map<int, bool> defaultHair;
					for (int i = 0; i < rows.count; ++i) {
						void* row = il2cpp_symbols::array_get_value(rows.data, i);
						void* costume = OutfitCall(row, "get_Costume");
						if (OutfitNumber(costume, "get_MstCharacterInfoId") != actor ||
							!Flag(costume, "get_IsWearableLive")) continue;
						void* hair = OutfitCall(row, "get_Hairstyle");
						if (OutfitNumber(hair, "get_MstCharacterInfoId") != actor) continue;
						const int hairId = OutfitNumber(hair, "get_Id");
						auto [known, added] = defaultHair.try_emplace(hairId, false);
						if (added) known->second = IsNamedDefaultHair(hair);
						if (!known->second) continue;
						const int id = OutfitNumber(row, "get_Id");
						if (OutfitNumber(costume, "get_ResourceId") == 1) return Get(id);
						if (!best) best = id;
					}
					return Get(best);
				}

				Il2CppObject* BorrowableDefault(int excludedActor) const {
					// Collaboration idols have no native costume set. Borrow a wearable
					// default outfit from a regular SC idol so their MV lineup can still
					// be constructed when the saved random-outfit list is empty.
					for (int actor = 1; actor <= 28; ++actor) {
						if (actor == excludedActor) continue;
						if (auto* candidate = Default(actor)) return candidate;
					}
					return nullptr;
				}

				Il2CppObject* DefaultHairstyle(void* master, int actor) const {
					const auto hairstyles = OutfitList(CenterCutSceneTableRows(master, "Hairstyles"));
					for (int i = 0; i < hairstyles.count; ++i) {
						auto* row = il2cpp_symbols::array_get_value(hairstyles.data, i);
						if (OutfitNumber(row, "get_MstCharacterInfoId") != actor || !IsNamedDefaultHair(row)) continue;
						int id = OutfitNumber(row, "get_Id");
						if (id <= 0) continue;
						auto* hair = OutfitCall(service, "GetHairstyle", {reinterpret_cast<Il2CppObject*>(&id)});
						if (OutfitNumber(hair, "get_MstCharacterInfoId") == actor) return hair;
					}
					return nullptr;
				}

				Il2CppObject* Match(int actor, const std::string& family, void* sourceCostume) const {
					int winner = 0;
					int priority = -1;
					const int sourceType = OutfitNumber(sourceCostume, "get_CostumeType");
					const int sourceResource = OutfitNumber(sourceCostume, "get_ResourceId");
					for (int i = 0; i < rows.count; ++i) {
						void* row = il2cpp_symbols::array_get_value(rows.data, i);
						void* costume = OutfitCall(row, "get_Costume");
						if (OutfitNumber(costume, "get_MstCharacterInfoId") != actor ||
							!Flag(costume, "get_IsWearableLive") || Family(String(costume, "get_Name")) != family) continue;
						int rank = OutfitNumber(costume, "get_CostumeType") == sourceType ? 1 : 0;
						if (OutfitNumber(costume, "get_ResourceId") == sourceResource) rank += 2;
						if (rank > priority) {
							winner = OutfitNumber(row, "get_Id");
							priority = rank;
						}
					}
					return Get(winner);
				}
			};

			int CostumeId(void* outfit);

			Sets GetSets(void* model, void* wardrobe = nullptr) {
				const auto rows = OutfitList(CenterCutSceneTableRows(TryMasterData(), "CostumeSets"));
				for (void* holder : {model, wardrobe}) {
					void* service = RunwayDump::ReadPtr(holder, "costumeService");
					if (!service) continue;
					if (const auto* method = GetOutfitSetByIdMethod(service)) return {service, method, rows};
					void* cached = RunwayDump::ReadPtr(service, "cachedService");
					if (cached) {
						if (const auto* method = GetOutfitSetByIdMethod(cached)) return {cached, method, rows};
					}
				}
				return {};
			}

			Il2CppObject* CloneSet(Il2CppObject* source) {
				if (!source) return nullptr;
				auto* klass = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM.Domain", "CostumeSetData");
				auto* copy = klass ? (Il2CppObject*)il2cpp_object_new(klass) : nullptr;
				if (!copy) return nullptr;
				OutfitCall(copy, ".ctor");
				OutfitCall(copy, "CopyFrom", {source});
				return CostumeId(copy) == CostumeId(source) ? copy : nullptr;
			}

			Il2CppObject* OriginalForActor(void* master, int song, int actor, const Sets& sets) {
				const auto rows = OutfitList(CenterCutSceneTableRows(master, "CostumeSets"));
				int bestPriority = 0, bestId = 0;
				for (int i = 0; i < rows.count; ++i) {
					auto* row = il2cpp_symbols::array_get_value(rows.data, i);
					const int priority = OriginalOutfitPriority(row, song);
					if (priority <= bestPriority) continue;
					auto* costume = OutfitCall(row, "get_Costume");
					if (OutfitNumber(costume, "get_MstCharacterInfoId") != actor) continue;
					bestPriority = priority;
					bestId = OutfitNumber(row, "get_Id");
				}
				return sets.Get(bestId);
			}

			bool CanBorrow(void* costume, int actor, const std::string& family) {
				if (IsCollaborationWardrobeActor(actor) || family.find("バスクオンシャイニー") != std::string::npos)
					return true;
				const auto* method = ExtraSpreadVocals::Method("PRISM.Domain", "CostumeStatusExtensions", "CanWear", 3);
				if (!method) return false;
				bool ordered = true;
				auto* allowed = method->Invoke<Il2CppObject*>(nullptr, {(Il2CppObject*)costume,
					reinterpret_cast<Il2CppObject*>(&actor), reinterpret_cast<Il2CppObject*>(&ordered)});
				return allowed && allowed->unbox_value<bool>();
			}

			int CostumeId(void* outfit) {
				return OutfitNumber(OutfitCall(outfit, "get_Costume"), "get_MstCostumeId");
			}

			Il2CppObject* SavedCostumeStatus(const SavedOutfit& saved, const Sets& sets, void* master) {
				auto* status = static_cast<Il2CppObject*>(Target(saved.costumeHandle));
				if (OutfitNumber(status, "get_MstCostumeId") == saved.costumeId) return status;
				if (saved.setId > 0) {
					auto* set = sets.Get(saved.setId);
					status = OutfitCall(set, "get_Costume");
					if (OutfitNumber(status, "get_MstCostumeId") == saved.costumeId) return status;
				}
				auto* masterCostume = static_cast<Il2CppObject*>(FindWardrobeMasterRow(
					CenterCutSceneTableRows(master, "Costumes"), saved.costumeId));
				if (!masterCostume) return nullptr;
				const auto family = Family(String(masterCostume, "get_Name"));
				auto* ownedSet = family.empty() ? nullptr : sets.Match(saved.owner, family, masterCostume);
				status = OutfitCall(ownedSet, "get_Costume");
				return OutfitNumber(status, "get_MstCostumeId") == saved.costumeId ? status : nullptr;
			}

			void ReleaseSavedOutfitHandles(std::vector<SavedOutfit>& rows) {
				for (auto& row : rows)
					if (row.costumeHandle) il2cpp_gchandle_free(std::exchange(row.costumeHandle, nullptr));
			}

			std::string IdolName(void* master, int actor) {
				void* row = FindWardrobeMasterRow(CenterCutSceneTableRows(master, "CharacterInfos"), actor);
				auto name = String(row, "get_Name");
				if (name.empty()) name = String(row, "get_LastNameKana") + " " + String(row, "get_FirstNameKana");
				return name == " " ? std::string{} : name;
			}

			std::string DescribeOutfit(void* master, int actor, int costumeId) {
				if (actor <= 0 || costumeId <= 0) return {};
				void* costume = FindWardrobeMasterRow(CenterCutSceneTableRows(master, "Costumes"), costumeId);
				const auto idol = IdolName(master, actor);
				const auto name = String(costume, "get_Name");
				return idol.empty() || name.empty() ? std::string{} : idol + " ／ " + name;
			}

			void ReadPreview() {
				auto* wardrobe = Target(previewHandle);
				auto* preview = OutfitCall(wardrobe, "get_PreviewCostumeSet");
				const int costumeId = CostumeId(preview);
				if (!costumeId) { SetStatus("请先打开服装预览并选择一套服装。"); return; }
				auto* klass = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM.Domain", "CostumeSetData");
				auto* copy = klass ? (Il2CppObject*)il2cpp_object_new(klass) : nullptr;
				if (!copy) { SetStatus("无法读取当前预览服装。"); return; }
				OutfitCall(copy, ".ctor");
				OutfitCall(copy, "CopyFrom", {preview});
				if (CostumeId(copy) != costumeId) { SetStatus("无法保存当前预览服装。"); return; }
				if (savedCostume) il2cpp_gchandle_free(savedCostume);
				savedCostume = il2cpp_gchandle_new(copy, false);
				savedActor = PreviewActor(wardrobe);
				{
					std::lock_guard lock(queueMutex);
					outfitSources[2] = DescribeOutfit(TryMasterData(), savedActor, costumeId);
				}
				SetStatus("已保存当前预览服装。");
			}

			void AddPreviewOutfit() {
				auto* wardrobe = Target(previewHandle);
				auto* preview = OutfitCall(wardrobe, "get_PreviewCostumeSet");
				int actor = PreviewActor(wardrobe);
				auto* source = preview;
				int costumeId = CostumeId(source);
				if (costumeId <= 0 && Target(savedCostume)) {
					source = static_cast<Il2CppObject*>(Target(savedCostume));
					costumeId = CostumeId(source);
					if (actor <= 0) actor = savedActor;
				}
				const int setId = OutfitNumber(source, "get_Id");
				auto* previewStatus = OutfitCall(source, "get_Costume");
				void* costumeHandle = OutfitNumber(previewStatus, "get_MstCostumeId") == costumeId
					? reinterpret_cast<void*>(il2cpp_gchandle_new(previewStatus, false)) : nullptr;
				Log(std::format("[mv-tools] add random outfit actor={} set={} costume={} source={}",
					actor, setId, costumeId, source == preview ? "preview" : "saved preview"));
				if (actor <= 0 || costumeId <= 0) {
					if (costumeHandle) il2cpp_gchandle_free(costumeHandle);
					SetStatus(std::format("预览服装读取不完整（角色={}，服装={}）。先点“保存当前预览服装”再加入。", actor, costumeId));
					return;
				}
				const auto name = DescribeOutfit(TryMasterData(), actor, costumeId);
				{
					std::lock_guard lock(queueMutex);
					auto existing = std::find_if(savedOutfits.begin(), savedOutfits.end(), [&](const auto& row) {
						return row.owner == actor && row.setId == setId && row.costumeId == costumeId;
					});
					if (existing == savedOutfits.end()) savedOutfits.push_back({actor, setId, costumeId, name, costumeHandle});
					else {
						if (existing->costumeHandle) il2cpp_gchandle_free(existing->costumeHandle);
						existing->costumeHandle = costumeHandle;
					}
				}
				SetStatus(std::format("已加入随机衣装表：{}", name));
			}

			void SaveRandomOutfits() {
				std::vector<SavedOutfit> rows;
				{ std::lock_guard lock(queueMutex); rows = savedOutfits; }
				std::ofstream output("mv-random-outfits.txt", std::ios::binary | std::ios::trunc);
				if (!output) { SetStatus("无法写入 mv-random-outfits.txt。"); return; }
				output << "# actor\tsetId\tcostumeId\tname\n";
				for (const auto& row : rows) output << row.owner << '\t' << row.setId << '\t' << row.costumeId << '\t' << row.name << '\n';
				SetStatus(std::format("随机衣装表已保存（{} 套）。", rows.size()));
			}

			void LoadRandomOutfits() {
				std::ifstream input("mv-random-outfits.txt", std::ios::binary);
				if (!input) { SetStatus("找不到 mv-random-outfits.txt。"); return; }
				std::vector<SavedOutfit> rows;
				std::string line;
				while (std::getline(input, line)) {
					if (line.empty() || line[0] == '#') continue;
					std::istringstream fields(line);
					SavedOutfit row;
					if (!(fields >> row.owner >> row.setId >> row.costumeId)) continue;
					std::getline(fields, row.name);
					if (!row.name.empty() && row.name.front() == '\t') row.name.erase(0, 1);
					if (row.owner > 0 && row.setId >= 0 && row.costumeId > 0) rows.push_back(std::move(row));
				}
				{ std::lock_guard lock(queueMutex); ReleaseSavedOutfitHandles(savedOutfits); savedOutfits = std::move(rows); }
				SetStatus(std::format("已从 mv-random-outfits.txt 导入 {} 套衣装。", savedOutfits.size()));
			}

			void RemoveRandomOutfit(int index) {
				std::lock_guard lock(queueMutex);
				if (index >= 0 && index < static_cast<int>(savedOutfits.size())) {
					auto& row = savedOutfits[index];
					if (row.costumeHandle) il2cpp_gchandle_free(std::exchange(row.costumeHandle, nullptr));
					savedOutfits.erase(savedOutfits.begin() + index);
				}
			}

			void GroupDress(int flags) {
				const bool fromPreview = (flags & 1) != 0, borrow = (flags & 2) != 0, matching = (flags & 4) != 0;
				void* presenter = Target(confirmHandle);
				void* model = RunwayDump::ReadPtr(presenter, "model");
				void* unit = Unit(model);
				const auto idols = OutfitList(OutfitCall(unit, "get_Idols"));
				if (idols.count <= 0) { SetStatus("请先打开 MV 编队。"); return; }
				auto* first = il2cpp_symbols::array_get_value(idols.data, 0);
				auto* wardrobe = Target(previewHandle);
				auto* livePreview = OutfitCall(wardrobe, "get_PreviewCostumeSet");
				int sourceActor = OutfitNumber(first, "get_CharacterId");
				auto* source = OutfitCall(first, "get_CostumeSet");
				if (fromPreview) {
					const bool open = CostumeId(livePreview) > 0;
					source = open ? livePreview : static_cast<Il2CppObject*>(Target(savedCostume));
					sourceActor = open ? PreviewActor(wardrobe) : savedActor;
				}
				auto* sourceStatus = OutfitCall(source, "get_Costume");
				const int sourceId = OutfitNumber(sourceStatus, "get_MstCostumeId");
				if (!sourceId) { SetStatus("请先选定一套来源服装。"); return; }
				auto* master = TryMasterData();
				auto* sourceCostume = FindWardrobeMasterRow(CenterCutSceneTableRows(master, "Costumes"), sourceId);
				if (!Flag(sourceCostume, "get_IsWearableLive")) { SetStatus("请选择一套可用于 MV 的服装。"); return; }
				const auto family = Family(String(sourceCostume, "get_Name"));
				const auto sets = GetSets(model, Target(previewHandle));
				if (family.empty() || !sets.getSet || !sets.rows.count) {
					Log(std::format("[mv-tools] source costume={} localized={} service={} rows={}",
						sourceId, !family.empty(), sets.getSet != nullptr, sets.rows.count));
					SetStatus("无法读取服装名称或编队衣柜。");
					return;
				}
				const int owner = OutfitNumber(sourceCostume, "get_MstCharacterInfoId");
				struct Dressing {
					Il2CppObject* outfit;
					Il2CppObject* style;
					Il2CppObject* hair;
					Il2CppObject* costume;
					int actor;
				};
				std::vector<Dressing> changes;
				int changed = 0, targetCount = 0;
				for (int i = 0; i < idols.count; ++i) {
					auto* idol = il2cpp_symbols::array_get_value(idols.data, i);
					const int actor = OutfitNumber(idol, "get_CharacterId");
					auto* current = OutfitCall(idol, "get_CostumeSet");
					if (actor <= 0 || actor == sourceActor || !current) continue;
					++targetCount;
					auto* own = sets.Match(actor, family, sourceCostume);
					Il2CppObject* costume = OutfitCall(own, "get_Costume");
					if ((borrow || !costume) && (actor == owner || CanBorrow(sourceStatus, actor, family))) costume = sourceStatus;
					if (!costume) continue;
					auto* style = matching ? (actor == owner ? source : own) : nullptr;
					auto* hair = OutfitCall(style, "get_Hairstyle");
					if (!hair || OutfitNumber(hair, "get_MstCharacterInfoId") != actor)
						style = sets.Default(actor);
					if (OutfitNumber(OutfitCall(style, "get_Hairstyle"), "get_MstCharacterInfoId") != actor) {
						style = nullptr;
						if (!IsCollaborationWardrobeActor(actor)) continue;
					}
					// A guest may have a default hairstyle without any owned MV set.
					auto* defaultHair = style ? nullptr : sets.DefaultHairstyle(master, actor);
					changes.push_back({current, style, defaultHair, costume, actor});
				}
				ClearGroupDressSnapshots();
				groupDressSongId = PresenterSongId(presenter);
				for (const auto& change : changes) {
					if (change.style) OutfitCall(change.outfit, "CopyFrom", {change.style});
					else if (change.hair) OutfitCall(change.outfit, "set_Hairstyle", {change.hair});
					OutfitCall(change.outfit, "set_Costume", {change.costume});
					const int applied = CostumeId(change.outfit);
					const int wanted = OutfitNumber(change.costume, "get_MstCostumeId");
					if (applied == wanted) {
						++changed;
						if (auto* snapshot = CloneSet(change.outfit))
							groupDressSnapshots.push_back({change.actor, il2cpp_gchandle_new(snapshot, false)});
					}
					if (IsCollaborationWardrobeActor(change.actor))
						Log(std::format("[mv-tools] guest outfit actor={} costume={}/{} hair={}",
							change.actor, applied, wanted, change.style ? "set" : change.hair ? "default" : "existing"));
				}
				if (changed) RefreshFormation(model, unit, presenter);
				SetStatus(std::format("已给 {} / {} 个其他 MV 站位应用服装；后续微调时会保留其他人的服装。", changed, targetCount));
			}

			void PreserveGroupDressAfterManualChange(int actor) {
				if (actor <= 0 || groupDressSnapshots.empty()) return;
				const bool wasGroupDressed = std::any_of(groupDressSnapshots.begin(), groupDressSnapshots.end(),
					[&](const auto& snapshot) { return snapshot.actor == actor; });
				if (!wasGroupDressed) return;
				manuallyEditedGroupActors.insert(actor);
				auto* presenter = Target(confirmHandle);
				nextGroupDressRestoreAt = GetTickCount64();
				ApplyGroupDressSnapshots(presenter);
				Log(std::format("[mv-tools] preserved group outfits after editing actor={}, manual={}",
					actor, manuallyEditedGroupActors.size()));
			}

			int SongGroup(void* song, int unitSize, const std::string& songTypeName,
				const std::unordered_map<int, std::string>& unitNames,
				const std::unordered_map<int, int>& partCharacterCounts) {
				const int unit = std::max(0, OutfitNumber(song, "get_MstUnitId"));
				const int songId = OutfitNumber(song, "get_Id");
				const int songTypeId = OutfitNumber(song, "get_MstSongTypeId");
				// The runtime does not expose a localized name for MstSongType.
				// Numeric master IDs are authoritative: 30 is PJ/refrac7ions and
				// 50 is a solo track, even when its MV has a five-person lineup.
				if (songTypeId == 30) return kSongGroupPj;
				if (songTypeId == 50) return kSongGroupSolo;
				const auto found = unitNames.find(unit);
				const std::string name = found == unitNames.end() ? std::string{} : found->second;
				std::string lower = name;
				std::transform(lower.begin(), lower.end(), lower.begin(), [](unsigned char c) { return static_cast<char>(std::tolower(c)); });
				std::string lowerType = songTypeName;
				std::transform(lowerType.begin(), lowerType.end(), lowerType.begin(), [](unsigned char c) { return static_cast<char>(std::tolower(c)); });
				if (lower.find("pj:") != std::string::npos || lower.find("refrac7ions") != std::string::npos ||
					lower.find("pefrac") != std::string::npos || name.find("Pj：") != std::string::npos ||
					name.find("PJ：") != std::string::npos || lowerType.find("refrac7ions") != std::string::npos ||
					lowerType.find("pj:") != std::string::npos || songTypeName.find("ＰＪ") != std::string::npos)
					return kSongGroupPj;
				if (lowerType.find("solo") != std::string::npos || songTypeName.find("ソロ") != std::string::npos)
					return kSongGroupSolo;
				// MusicData.UnitSize is the actual MV singer count; singleton songs
				// belong in the solo list even when they have no split-vocal roster row.
				if (unitSize == 1) return kSongGroupSolo;
				// The plugin enables IsSongPartsSolo for many multi-member songs.
				// Use the actual part-character roster to recognize a one-singer solo.
				if (const auto singers = partCharacterCounts.find(songId);
					singers != partCharacterCounts.end() && singers->second == 1) return kSongGroupSolo;
				const bool excludedUnit = lower.find("765") != std::string::npos || lower.find("hazuki") != std::string::npos ||
					name.find("七草") != std::string::npos || name.find("葉月") != std::string::npos || name.find("はづき") != std::string::npos;
				if (unit > 0 && found != unitNames.end() && !excludedUnit) return unit;
				// Unit 0 denotes Shiny Colors songs. Song type 100 is reserved for
				// cross-franchise guest entries (for example VOY@GER and Clover).
				if (unit == 0 && OutfitNumber(song, "get_MstSongTypeId") != 100) return 0;
				return kSongGroupOther;
			}

			int IdolGroup(void* idol, int actor) {
				const int unit = OutfitNumber(idol, "get_MstUnitId");
				return unit > 0 ? unit : IsCollaborationWardrobeActor(actor) ? -1 : 0;
			}

			bool SupportedActor(int actor) {
				return (actor > 0 && actor <= 28) || IsCollaborationWardrobeActor(actor);
			}

			std::vector<Il2CppObject*> MusicCatalog(void* model);
			bool HasVoice(void* music, int song, int actor);

			void RefreshGroupLists(void* master) {
				static void* lastMaster = nullptr;
				static void* lastMusicModel = nullptr;
				auto* model = RunwayDump::ReadPtr(Target(selectionHandle), "model");
				if (!master || (master == lastMaster && (!model || model == lastMusicModel))) return;
				const auto units = OutfitList(CenterCutSceneTableRows(master, "Units"));
				const auto idols = OutfitList(CenterCutSceneTableRows(master, "CharacterInfos"));
				if (!units.count || !idols.count) return;

				std::unordered_map<int, std::string> labels;
				for (int i = 0; i < units.count; ++i) {
					auto* unit = il2cpp_symbols::array_get_value(units.data, i);
					const int id = OutfitNumber(unit, "get_Id");
					auto name = String(unit, "get_Name");
					if (id > 0 && !name.empty()) labels.emplace(id, std::move(name));
				}
				if (labels.empty()) return;
				const auto groupName = [&](int id, bool song) -> std::string {
					if (song) {
						if (id == 0) return "ShinyColors（全员曲）";
						if (id == kSongGroupPj) return "Pj：refrac7ions";
						if (id == kSongGroupSolo) return "solo";
						if (id == kSongGroupOther) return "other";
						if (const auto it = labels.find(id); it != labels.end()) return it->second;
						return "other";
					}
					if (const auto it = labels.find(id); it != labels.end()) return it->second;
					if (!song && id == -1) return "联动偶像";
					return "其他偶像";
				};
				std::map<int, NamedEntries> perGroupSongs, perGroupIdols;
				perGroupSongs.try_emplace(0);
				perGroupSongs.try_emplace(kSongGroupPj);
				perGroupSongs.try_emplace(kSongGroupSolo);
				perGroupSongs.try_emplace(kSongGroupOther);
				const auto music = MusicCatalog(model);
				std::unordered_map<int, int> partCharacterCounts;
				std::unordered_map<int, std::vector<int>> availablePartSingers;
				const auto songParts = OutfitList(CenterCutSceneTableRows(master, "SongPartsCharacters"));
				for (int i = 0; i < songParts.count; ++i) {
					auto* row = il2cpp_symbols::array_get_value(songParts.data, i);
					const int songId = OutfitNumber(row, "get_MstSongId");
					auto* characterList = OutfitCall(row, "get_MstCharacterIdList");
					int count = OutfitList(characterList).count;
					if (!count) count = OutfitNumber(characterList, "get_Count");
					if (songId > 0) availablePartSingers.try_emplace(songId);
					if (songId > 0 && count > 0)
						partCharacterCounts[songId] = std::max(partCharacterCounts[songId], count);
				}
				for (auto* liveMusic : music) {
					auto* liveMaster = OutfitCall(liveMusic, "get_Master");
					const int songId = OutfitNumber(liveMaster, "get_Id");
					if (songId <= 0 || Flag(liveMaster, "get_Is2D") || !Flag(liveMaster, "get_IsSongParts")) continue;
					auto& singers = availablePartSingers[songId];
					for (int j = 0; j < idols.count; ++j) {
						auto* idol = il2cpp_symbols::array_get_value(idols.data, j);
						const int actor = OutfitNumber(idol, "get_Id");
						if (SupportedActor(actor) && HasVoice(liveMusic, songId, actor)) singers.push_back(actor);
					}
					std::sort(singers.begin(), singers.end());
					singers.erase(std::unique(singers.begin(), singers.end()), singers.end());
				}
				std::unordered_set<int> includedSongs;
				const auto addSong = [&](void* row, int unitSize) {
					const int id = OutfitNumber(row, "get_Id");
					if (id <= 0 || includedSongs.contains(id)) return;
					if (!Flag(row, "get_Is3D") && !Flag(row, "get_Is2D") && String(row, "get_MvScene").empty()) return;
					auto name = String(row, "get_Name");
					if (name.empty()) name = String(row, "get_ReadName");
					if (name.empty()) return;
					auto* type = OutfitCall(row, "get_SongType");
					auto typeName = String(type, "get_Name");
					if (typeName.empty()) typeName = String(type, "get_DisplayName");
					const int category = SongGroup(row, unitSize, typeName, labels, partCharacterCounts);
					const int unitId = OutfitNumber(row, "get_MstUnitId");
					const int songTypeId = OutfitNumber(row, "get_MstSongTypeId");
					const int rosterCount = partCharacterCounts.contains(id) ? partCharacterCounts.at(id) : 0;
					auto* songType = OutfitCall(row, "get_SongType");
					Log(std::format("[mv-tools] song classify id={} unit={} unitName=\"{}\" type={} typeClass={} typeName=\"{}\" seats={} isParts={} partsSolo={} roster={} group={} groupName=\"{}\" name=\"{}\"",
						id, unitId, labels.contains(unitId) ? labels.at(unitId) : std::string{}, songTypeId,
						RunwayDump::ClassNameOf(songType) ? RunwayDump::ClassNameOf(songType) : "(null)",
						typeName, unitSize, Flag(row, "get_IsSongParts") ? 1 : 0,
						Flag(row, "get_IsSongPartsSolo") ? 1 : 0, rosterCount, category,
						category == 0 ? "ShinyColors（全员曲）" :
							category == kSongGroupPj ? "Pj：refrac7ions" :
							category == kSongGroupSolo ? "solo" :
							category == kSongGroupOther ? "other" : labels.contains(category) ? labels.at(category) : "?",
						name));
					perGroupSongs[category].emplace_back(id, std::move(name));
					includedSongs.insert(id);
				};
				if (music.empty() && master != lastMaster) {
					const auto songs = OutfitList(CenterCutSceneTableRows(master, "Songs"));
					for (int i = 0; i < songs.count; ++i) {
						auto* row = il2cpp_symbols::array_get_value(songs.data, i);
						addSong(row, OutfitNumber(row, "get_UnitSize"));
					}
				} else {
					for (auto* song : music) {
						auto* masterSong = OutfitCall(song, "get_Master");
						if (OutfitNumber(song, "get_UnitSize") > 0 || Flag(masterSong, "get_Is2D"))
							addSong(masterSong, OutfitNumber(song, "get_UnitSize"));
					}
				}
				for (int i = 0; i < idols.count; ++i) {
					auto* idol = il2cpp_symbols::array_get_value(idols.data, i);
					const int actor = OutfitNumber(idol, "get_Id");
					if (!SupportedActor(actor)) continue;
					auto name = IdolName(master, actor);
					if (!name.empty()) perGroupIdols[IdolGroup(idol, actor)].emplace_back(actor, std::move(name));
				}
				if (!music.empty()) {
					Log(std::format("[mv-tools] catalog songs={} song groups={} idol groups={}",
						includedSongs.size(), perGroupSongs.size(), perGroupIdols.size()));
					for (const auto& [id, items] : perGroupSongs)
						Log(std::format("[mv-tools] song group id={} count={} name=\"{}\"", id, items.size(), groupName(id, true)));
				}
				const auto makeGroups = [&](auto& entries, bool song) {
					auto groups = std::make_shared<GroupList>();
					for (auto& [id, items] : entries)
						groups->emplace_back(id, groupName(id, song), std::move(items));
					return groups;
				};
				{
					std::lock_guard lock(queueMutex);
					if (!music.empty() || master != lastMaster) songGroups = makeGroups(perGroupSongs, true);
					idolGroups = makeGroups(perGroupIdols, false);
					partSingersBySong = std::move(availablePartSingers);
				}
				lastMaster = master;
				lastMusicModel = music.empty() ? nullptr : model;
			}

			void RefreshToolData() {
				static ULONGLONG nextRead = 0;
				const auto now = GetTickCount64();
				if (now < nextRead) return;
				nextRead = now + 300;
				void* master = TryMasterData();
				if (!master) return;
				RefreshGroupLists(master);
				auto* wardrobe = Target(previewHandle);
				auto* model = RunwayDump::ReadPtr(Target(confirmHandle), "model");
				const auto idols = OutfitList(OutfitCall(Unit(model), "get_Idols"));
				void* center = idols.count ? il2cpp_symbols::array_get_value(idols.data, 0) : nullptr;
				const auto centerText = DescribeOutfit(master, OutfitNumber(center, "get_CharacterId"),
					CostumeId(OutfitCall(center, "get_CostumeSet")));
				const auto previewText = DescribeOutfit(master, PreviewActor(wardrobe),
					CostumeId(OutfitCall(wardrobe, "get_PreviewCostumeSet")));
				std::lock_guard lock(queueMutex);
				outfitSources[0] = centerText;
				outfitSources[1] = previewText;
			}

			std::vector<Il2CppObject*> MusicCatalog(void* model) {
				auto* music = OutfitCall(model, "get_AllMusic");
				if (!music) return {};
				if (auto* values = OutfitCall(music, "get_Values")) music = values;
				const auto rows = OutfitList(music);
				std::vector<Il2CppObject*> result;
				if (rows.data) {
					for (int i = 0; i < rows.count; ++i)
						result.push_back(static_cast<Il2CppObject*>(il2cpp_symbols::array_get_value(rows.data, i)));
					return result;
				}
				auto* iterator = OutfitCall(music, "GetEnumerator");
				auto* klass = static_cast<Il2CppClass*>(KlassOf(iterator));
				if (!klass) return {};
				const auto* advance = il2cpp_class_get_method_from_name(klass, "MoveNext", 0);
				const auto* current = il2cpp_class_get_method_from_name(klass, "get_Current", 0);
				if (!advance || !current) return {};
				const bool boxed = klass->parent && std::string_view(il2cpp_class_get_name(klass->parent)) == "ValueType";
				const auto invoke = [&](const MethodInfo* method) {
					return boxed ? method->InvokeStruct<Il2CppObject*>(iterator, {}) : method->Invoke<Il2CppObject*>(iterator, {});
				};
				while (auto* next = invoke(advance)) {
					if (!next->unbox_value<bool>()) break;
					result.push_back(invoke(current));
				}
				return result;
			}

			bool HasVoice(void* music, int song, int actor) {
				static const auto localTracks = [] {
					std::unordered_map<int, std::unordered_set<int>> tracks;
					std::ifstream input("mv-playlist-vocals.tsv");
					int id = 0, singer = 0;
					while (input >> id >> singer) tracks[id].insert(singer);
					return tracks;
				}();
				if (ExtraSpreadVocals::VoiceAvailable(music, actor)) return true;
				const auto it = localTracks.find(song);
				return it != localTracks.end() && it->second.contains(actor) &&
					Flag(OutfitCall(music, "get_Master"), "get_IsSongParts");
			}

			struct SongChoice {
				Il2CppObject* music;
				int id;
				int mode;
				int seats;
				bool hasParts;
				bool is2D;
				std::vector<int> singers;
				std::vector<int> roster;
			};

			void ResetPlaylist() {
				for (auto& entry : playlist) if (entry.music) il2cpp_gchandle_free(entry.music);
				playlist.clear();
				nextTrack = 0;
				nextAt = 0;
				pendingSong = 0;
				playingOverlay = nullptr;
				waitingForOverlay = false;
				startFallbackAttempted = false;
				pendingSince = 0;
				confirmationReadySince = 0;
				startFallbackAt = 0;
				g_randomMvStartSong = 0;
				g_randomMvForceAutoCamera.store(false, std::memory_order_relaxed);
			}

			void OpenNextFormation() {
				if (nextTrack >= playlist.size()) return;
				auto& entry = playlist[nextTrack++];
				auto* music = static_cast<Il2CppObject*>(Target(entry.music));
				auto* type = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM.Adapters", "LiveMvUnitConfirmationArgument");
				auto* connector = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM.Adapters", "ILiveMvUnitConfirmationConnector");
				auto* argument = type ? (Il2CppObject*)il2cpp_object_new(type) : nullptr;
				if (!argument || !connector || !g_liveViewManager || !ViewDiag::ViewManager_JumpView_orig || !music) {
					ResetPlaylist();
					SetStatus("The MV formation entry is unavailable.");
					return;
				}
				OutfitCall(argument, ".ctor", {music});
				pendingSong = entry.id;
				pendingMode = entry.mode;
				pendingActors = entry.actors;
				pendingUntil = GetTickCount64() + 12000;
				pendingSince = GetTickCount64();
				confirmationReadySince = 0;
				nextAt = 0;
				auto* connectorType = il2cpp_type_get_object(il2cpp_class_get_type(connector));
				reinterpret_cast<void(*)(void*, Il2CppReflectionType*, bool, void*, int)>(
					ViewDiag::ViewManager_JumpView_orig)(g_liveViewManager, connectorType, false, argument, 0);
				SetStatus(std::format("MV {} / {}　{}", nextTrack, playlist.size(), entry.name));
			}

			void ChooseRandomMv() {
				std::vector<int> songIds, selectedIdols;
				int kinds, policy, partsMode, count, gap;
				{
					std::lock_guard lock(queueMutex);
					songIds = chosenSongs; selectedIdols = chosenIdols; kinds = songKinds; policy = songPolicy;
					partsMode = randomPartsMode; count = requestedCount; gap = requestedInterval;
				}
				if (count < 1 || count > 300 || gap < 0 || gap > 3600) {
					SetStatus("歌曲数量须为 1–300，播放间隔须为 0–3600 秒。");
					return;
				}
				if (songIds.empty() || selectedIdols.empty()) {
					SetStatus("请勾选至少一首歌和一位偶像。");
					return;
				}
				void* presenter = Target(selectionHandle);
				void* model = RunwayDump::ReadPtr(presenter, "model");
				const auto musicList = MusicCatalog(model);
				if (musicList.empty()) { SetStatus("请先打开 MV 歌曲列表。"); return; }
				const auto isSelected = [](const auto& selected, int id) {
					return std::find(selected.begin(), selected.end(), id) != selected.end();
				};
				std::vector<int> actorIds;
				const auto rows = OutfitList(CenterCutSceneTableRows(TryMasterData(), "CharacterInfos"));
				for (int i = 0; i < rows.count; ++i) {
					auto* idol = il2cpp_symbols::array_get_value(rows.data, i);
					const int actor = OutfitNumber(idol, "get_Id");
					if (SupportedActor(actor) && isSelected(selectedIdols, actor)) actorIds.push_back(actor);
				}
				if (actorIds.empty()) {
					SetStatus("没有可用的已选偶像。");
					return;
				}
				std::vector<SongChoice> candidates;
				std::unordered_set<int> seen;
				const auto characterRows = OutfitList(CenterCutSceneTableRows(TryMasterData(), "CharacterInfos"));
				for (auto* music : musicList) {
					auto* master = OutfitCall(music, "get_Master");
					const int id = OutfitNumber(master, "get_Id");
					if (id <= 0 || !isSelected(songIds, id) || seen.contains(id)) continue;
					const int seats = OutfitNumber(music, "get_UnitSize");
					const bool is2D = Flag(master, "get_Is2D");
					const bool hasParts = !is2D && Flag(master, "get_IsSongParts");
					const bool is3D = Flag(master, "get_Is3D") || !String(master, "get_MvScene").empty();
					if (is2D ? !(kinds & 4) : hasParts ? !(kinds & 1) : !(kinds & 2)) continue;
					if (partsMode == 1 && !hasParts) continue;
					if (!is2D && !is3D) continue;
					if (seats <= 0 && !is2D) continue;
					std::vector<int> singers;
					for (int actor : actorIds) if (HasVoice(music, id, actor)) singers.push_back(actor);
					std::vector<int> roster;
					if (!hasParts && !is2D) {
						const int unit = OutfitNumber(master, "get_MstUnitId");
						for (int i = 0; i < characterRows.count; ++i) {
							auto* row = il2cpp_symbols::array_get_value(characterRows.data, i);
							const int actor = OutfitNumber(row, "get_Id");
							if (OutfitNumber(row, "get_MstUnitId") == unit && isSelected(actorIds, actor)) roster.push_back(actor);
						}
						if (!policy && static_cast<int>(roster.size()) != seats) continue;
						if (roster.empty() && !policy) continue;
					}
					if (hasParts && singers.empty() && !policy) continue;
					if (hasParts && partsMode == 1 &&
						static_cast<int>(singers.size()) < seats) {
						Log(std::format("[mv-tools] skip full-parts song={} selectedActors={} supportedSelected={} seats={}",
							id, actorIds.size(), singers.size(), seats));
						continue;
					}
					const int playMode = hasParts ? (static_cast<int>(singers.size()) >= seats ? 1 : 2) : 0;
					candidates.push_back({music, id, playMode, std::max(1, seats), hasParts, is2D,
						std::move(singers), std::move(roster)});
					seen.insert(id);
				}
				int playCount = count;
				if (static_cast<int>(candidates.size()) < count) {
					if (partsMode == 1 && (kinds & 1)) {
						if (candidates.empty()) {
							SetStatus("仅全员分唱模式下，没有同时满足角色音轨和站位人数的歌曲。");
							return;
						}
						playCount = static_cast<int>(candidates.size());
						Log(std::format("[mv-tools] full-parts queue reduced from {} to {} eligible songs", count, playCount));
					} else {
						SetStatus(std::format("符合条件的歌曲有 {} 首，当前要求 {} 首不重复歌曲。", candidates.size(), count));
						return;
					}
				}
				ResetPlaylist();
				interval = gap;
				static std::mt19937 random(std::random_device{}());
				std::shuffle(candidates.begin(), candidates.end(), random);
				for (int i = 0; i < playCount; ++i) {
					const auto& choice = candidates[i];
					auto lineup = choice.hasParts && choice.mode == 1 ? choice.singers :
						(!choice.hasParts && !choice.is2D && policy == 0 ? choice.roster : actorIds);
					std::shuffle(lineup.begin(), lineup.end(), random);
					if (choice.hasParts && choice.mode == 1 && static_cast<int>(lineup.size()) > choice.seats)
						lineup.resize(choice.seats);
					if (choice.hasParts && choice.mode == 2 && !choice.singers.empty()) {
						const int singer = choice.singers[std::uniform_int_distribution<size_t>(0, choice.singers.size() - 1)(random)];
						const auto pos = std::find(lineup.begin(), lineup.end(), singer);
						if (pos == lineup.end()) lineup.insert(lineup.begin(), singer);
						else std::rotate(lineup.begin(), pos, pos + 1);
					}
					if (lineup.empty()) lineup = actorIds;
					playlist.push_back({il2cpp_gchandle_new(choice.music, false), choice.id, choice.mode,
						String(OutfitCall(choice.music, "get_Master"), "get_Name"), std::move(lineup)});
				}
				OpenNextFormation();
			}

			void OverlayOpened(void* self) {
				if (!waitingForOverlay) return;
				waitingForOverlay = false;
				playingOverlay = self;
				startFallbackAt = 0;
				ClearGroupDressSnapshots();
				Log(std::format("[mv-tools] random MV overlay confirmed song={} track={}/{}",
					g_randomMvStartSong, nextTrack, playlist.size()));
			}

			HOOK_ORIG_TYPE Overlay_Dispose_orig;
			void Overlay_Dispose_hook(void* self, const MethodInfo* method) {
				const bool finished = self && self == playingOverlay;
				HOOK_CAST_CALL(void, Overlay_Dispose)(self, method);
				if (!finished) return;
				playingOverlay = nullptr;
				if (nextTrack >= playlist.size()) {
					const auto count = playlist.size();
					ResetPlaylist();
					SetStatus(std::format("Played {} distinct MV songs.", count));
				} else {
					nextAt = GetTickCount64() + std::max(250, interval * 1000);
					SetStatus(std::format("Next MV in {} seconds.", interval));
				}
			}

			bool StartRandomMvPlayback(void* presenter) {
				// Use the same MV confirmation view event as the visible Start button.
				// Calling the presenter's async helper directly can return while leaving
				// the user on the formation preview, especially in the offline flow.
				void* view = nullptr;
				auto viewField = FieldOf(KlassOf(presenter), "view");
				if (presenter && viewField) {
					try { view = il2cpp_symbols::read_field<void*>(presenter, viewField); }
					catch (...) { view = nullptr; }
				}
				auto* startEvent = OutfitCall(view, "get_OnClickStart");
				bool buttonClicked = false;
				if (startEvent) buttonClicked = TryClickUnityButton(startEvent, 0);
				if (buttonClicked) {
					Log(std::format("[mv-tools] random MV start used confirmation view Start event song={}", g_randomMvStartSong));
					startFallbackAt = GetTickCount64() + 5000;
					startFallbackAttempted = false;
					return true;
				}
				auto* klass = static_cast<Il2CppClass*>(KlassOf(presenter));
				const auto* invoke = g_liveInvoke1 ? g_liveInvoke1 :
					klass ? il2cpp_class_get_method_from_name(klass, "_invokeStartLiveAsync", 1) : nullptr;
				auto* buttonsPresenter = static_cast<Il2CppObject*>(g_liveButtonsPresenter);
				auto* buttonsClass = buttonsPresenter ? static_cast<Il2CppClass*>(KlassOf(buttonsPresenter)) : nullptr;
				const auto* buttonStart = g_liveStartButtons ? g_liveStartButtons :
					buttonsClass ? il2cpp_class_get_method_from_name(buttonsClass, "_startLiveAsync", 2) : nullptr;
				const auto* presenterStart = g_liveStart2 ? g_liveStart2 :
					klass ? il2cpp_class_get_method_from_name(klass, "_startLiveAsync", 2) : nullptr;
				bool invoked = false, started = false;
				try {
					if (invoke && invoke->methodPointer) {
						alignas(16) unsigned char cancellation[32]{};
						invoke->InvokeAsVoid(static_cast<Il2CppObject*>(presenter),
							{reinterpret_cast<Il2CppObject*>(cancellation)});
						invoked = true;
					}
					if (buttonStart && buttonStart->methodPointer && buttonsPresenter) {
						bool first = false, second = false;
						buttonStart->InvokeAsVoid(buttonsPresenter,
							{reinterpret_cast<Il2CppObject*>(&first), reinterpret_cast<Il2CppObject*>(&second)});
						started = true;
					}
					else if (presenterStart && presenterStart->methodPointer) {
						bool first = false, second = false;
						presenterStart->InvokeAsVoid(static_cast<Il2CppObject*>(presenter),
							{reinterpret_cast<Il2CppObject*>(&first), reinterpret_cast<Il2CppObject*>(&second)});
						started = true;
					}
				}
				catch (...) { Log("[mv-tools] random MV start invocation threw"); }
				Log(std::format("[mv-tools] random MV start fallback event={} invoke={} buttonsStart={} buttonPresenter={} mvStart={} invokeCalled={} startCalled={}",
					startEvent ? 1 : 0,
					invoke && invoke->methodPointer ? 1 : 0, buttonStart && buttonStart->methodPointer ? 1 : 0,
					buttonsPresenter ? 1 : 0, presenterStart && presenterStart->methodPointer ? 1 : 0,
					invoked ? 1 : 0, started ? 1 : 0));
				return started;
			}

			void CompleteRandomMv() {
				if (!pendingSong) return;
				if (GetTickCount64() > pendingUntil) {
					ResetPlaylist();
					SetStatus("The selected MV formation did not finish loading.");
					return;
				}
				void* presenter = Target(confirmHandle);
				void* model = RunwayDump::ReadPtr(presenter, "model");
				auto* music = OutfitCall(model, "get_MusicData");
				if (OutfitNumber(OutfitCall(music, "get_Master"), "get_Id") != pendingSong) {
					confirmationReadySince = 0;
					return;
				}
				auto* canPlay = RunwayDump::ReadPtr(model, "CanPlay");
				if (canPlay && !Flag(canPlay, "get_Value")) {
					confirmationReadySince = 0;
					return;
				}
				void* view = nullptr;
				auto viewField = FieldOf(KlassOf(presenter), "view");
				if (presenter && viewField) {
					try { view = il2cpp_symbols::read_field<void*>(presenter, viewField); }
					catch (...) { view = nullptr; }
				}
				if (!view || !OutfitCall(view, "get_OnClickStart")) {
					confirmationReadySince = 0;
					return;
				}
				const auto readyAt = GetTickCount64();
				if (!confirmationReadySince) {
					confirmationReadySince = readyAt;
					Log(std::format("[mv-tools] confirmation ready song={} elapsed={}ms; waiting for stable view",
						pendingSong, readyAt - pendingSince));
					return;
				}
				if (readyAt - confirmationReadySince < 250) return;
				void* unit = Unit(model);
				auto* managedIds = OutfitCall(unit, "get_Idols");
				const auto idols = OutfitList(managedIds);
				if (!idols.count) return;
				const auto sets = GetSets(model);
				auto* klass = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM.Live", "LiveMVIdol");
				if (!klass || !sets.getSet || pendingActors.empty()) {
					ResetPlaylist();
					SetStatus("The random formation could not be prepared.");
					return;
				}
				int selectionMode = 0, outfitWearMode = 0, hairMode = 0;
				bool preferSong = false;
				std::vector<SavedOutfit> outfitPool;
				{ std::lock_guard lock(queueMutex); selectionMode = randomOutfitMode; outfitWearMode = randomOutfitWearMode; hairMode = randomHairMode;
					preferSong = preferSongOutfit; outfitPool = savedOutfits; }
				struct ResolvedOutfit {
					SavedOutfit saved;
					Il2CppObject* status = nullptr;
					Il2CppObject* master = nullptr;
					std::string family;
				};
				std::vector<ResolvedOutfit> usableOutfits;
				auto* masterData = TryMasterData();
				for (const auto& saved : outfitPool) {
					auto* status = SavedCostumeStatus(saved, sets, masterData);
					auto* masterCostume = static_cast<Il2CppObject*>(FindWardrobeMasterRow(
						CenterCutSceneTableRows(masterData, "Costumes"), saved.costumeId));
					if (!status || !masterCostume || !Flag(masterCostume, "get_IsWearableLive")) {
						Log(std::format("[mv-tools] skipped unresolved random outfit owner={} set={} costume={} runtimeStatus={} masterRow={}",
							saved.owner, saved.setId, saved.costumeId, status != nullptr, masterCostume != nullptr));
						continue;
					}
					const auto family = Family(String(masterCostume, "get_Name"));
					if (family.empty()) {
						Log(std::format("[mv-tools] skipped random outfit with no family owner={} costume={}", saved.owner, saved.costumeId));
						continue;
					}
					usableOutfits.push_back({saved, status, masterCostume, family});
					Log(std::format("[mv-tools] resolved random outfit owner={} set={} costume={} statusClass={} family=\"{}\"",
						saved.owner, saved.setId, saved.costumeId,
						RunwayDump::ClassNameOf(status) ? RunwayDump::ClassNameOf(status) : "(null)", family));
				}
				Log(std::format("[mv-tools] random outfit pool entries={} usable={} selectionMode={} wearMode={} hairMode={} preferSong={}",
					outfitPool.size(), usableOutfits.size(), selectionMode, outfitWearMode, hairMode, preferSong));
				static std::mt19937 outfitRandom(std::random_device{}());
				int sharedOutfit = -1;
				if (selectionMode == 1 && !usableOutfits.empty())
					sharedOutfit = static_cast<int>(std::uniform_int_distribution<size_t>(0, usableOutfits.size() - 1)(outfitRandom));
				std::vector<Il2CppObject*> lineup;
				for (int i = 0; i < idols.count; ++i) {
					bool owned = true;
					int actor = pendingActors[i % pendingActors.size()];
					auto* original = preferSong ? OriginalForActor(TryMasterData(), pendingSong, actor, sets) : nullptr;
					auto* baseOutfit = sets.Default(actor);
					if (!baseOutfit && IsCollaborationWardrobeActor(actor)) {
						baseOutfit = sets.BorrowableDefault(actor);
						if (baseOutfit) Log(std::format("[mv-tools] borrowed default costume for collaboration idol {}", actor));
					}
					if (!baseOutfit) baseOutfit = OutfitCall(il2cpp_symbols::array_get_value(idols.data, i), "get_CostumeSet");
					auto* outfit = CloneSet(static_cast<Il2CppObject*>(baseOutfit));
					if (!outfit) {
						ResetPlaylist();
						SetStatus(std::format("无法准备 {} 的 MV 服装。", IdolName(TryMasterData(), actor)));
						return;
					}
					bool appliedSong = false;
					if (original && OutfitNumber(OutfitCall(original, "get_Costume"), "get_MstCharacterInfoId") == actor) {
						OutfitCall(outfit, "CopyFrom", {original});
						appliedSong = OutfitNumber(OutfitCall(outfit, "get_Costume"), "get_MstCharacterInfoId") == actor;
						if (appliedSong && hairMode == 1) {
							auto* defaultStyle = sets.Default(actor);
							if (!defaultStyle && IsCollaborationWardrobeActor(actor)) defaultStyle = sets.BorrowableDefault(actor);
							if (defaultStyle) OutfitCall(outfit, "CopyFrom", {defaultStyle});
							else if (auto* hair = sets.DefaultHairstyle(masterData, actor)) OutfitCall(outfit, "set_Hairstyle", {hair});
							// Restore the song costume after CopyFrom supplies the default styling.
							OutfitCall(outfit, "set_Costume", {OutfitCall(original, "get_Costume")});
						}
					}
					if (!appliedSong && !usableOutfits.empty()) {
						size_t pick = 0;
						if (selectionMode == 0 || sharedOutfit < 0) {
							pick = std::uniform_int_distribution<size_t>(0, usableOutfits.size() - 1)(outfitRandom);
							if (selectionMode != 0) sharedOutfit = static_cast<int>(pick);
						} else pick = static_cast<size_t>(sharedOutfit);
						const auto& source = usableOutfits[std::min(pick, usableOutfits.size() - 1)];
						const auto& saved = source.saved;
						auto* savedSet = saved.setId > 0 ? sets.Get(saved.setId) : nullptr;
						auto* own = sets.Match(actor, source.family, source.master);
						auto* ownCostume = OutfitCall(own, "get_Costume");
						auto* defaultStyle = sets.Default(actor);
						if (!defaultStyle && IsCollaborationWardrobeActor(actor)) defaultStyle = sets.BorrowableDefault(actor);
						if (hairMode == 0 && own) OutfitCall(outfit, "CopyFrom", {own});
						else if (hairMode == 0 && saved.owner == actor && savedSet) OutfitCall(outfit, "CopyFrom", {savedSet});
						else if (defaultStyle) OutfitCall(outfit, "CopyFrom", {defaultStyle});

						const bool borrowAllowed = saved.owner == actor || CanBorrow(source.status, actor, source.family);
						Il2CppObject* costume = nullptr;
						if (outfitWearMode == 0) costume = ownCostume ? ownCostume : (borrowAllowed ? source.status : nullptr);
						else costume = borrowAllowed ? source.status : ownCostume;
						if (costume) {
							OutfitCall(outfit, "set_Costume", {costume});
							const int wanted = OutfitNumber(costume, "get_MstCostumeId");
							const int applied = CostumeId(outfit);
							if (applied != wanted)
								Log(std::format("[mv-tools] random outfit assignment mismatch actor={} sourceOwner={} wanted={} applied={}",
									actor, saved.owner, wanted, applied));
							else
								Log(std::format("[mv-tools] random outfit applied actor={} sourceOwner={} costume={} borrowed={} wearMode={}",
									actor, saved.owner, applied, actor != saved.owner && costume == source.status, outfitWearMode));
						} else {
							Log(std::format("[mv-tools] random outfit not wearable here actor={} sourceOwner={} costume={} keptDefault=1",
								actor, saved.owner, saved.costumeId));
						}
						if (!defaultStyle) {
							auto* hair = sets.DefaultHairstyle(masterData, actor);
							if (hair) OutfitCall(outfit, "set_Hairstyle", {hair});
						}
					}
					auto* member = (Il2CppObject*)il2cpp_object_new(klass);
					if (!member) return;
					OutfitCall(member, ".ctor", {reinterpret_cast<Il2CppObject*>(&actor),
						reinterpret_cast<Il2CppObject*>(&owned), outfit});
					lineup.push_back(member);
				}
				for (int i = 0; i < idols.count; ++i) {
					if (std::string_view(RunwayDump::ClassNameOf(managedIds)).ends_with("[]"))
						il2cpp_symbols::array_set_value(managedIds, lineup[i], i);
					else
						OutfitCall(managedIds, "set_Item", {reinterpret_cast<Il2CppObject*>(&i), lineup[i]});
				}
				RefreshFormation(model, unit, presenter);
				g_randomMvStartMode = pendingMode;
				g_randomMvStartSong = pendingSong;
				g_randomMvForceAutoCamera.store(true, std::memory_order_relaxed);
				g_randomMvStartUntil = GetTickCount64() + 8000;
				pendingSong = 0;
				pendingSince = 0;
				confirmationReadySince = 0;
				waitingForOverlay = true;
				overlayDeadline = GetTickCount64() + 20000;
				if (!StartRandomMvPlayback(presenter)) {
					waitingForOverlay = false;
					ResetPlaylist();
					SetStatus("无法调用游戏的 MV 开始流程；请查看 mv-tools 启动日志。");
				}
			}

			void Tick() {
				try {
					const auto now = GetTickCount64();
					if (!groupDressSnapshots.empty() && now >= nextGroupDressRestoreAt) {
						ApplyGroupDressSnapshots(Target(confirmHandle));
						nextGroupDressRestoreAt = now + 150;
					}
					if (readToolData.exchange(false)) RefreshToolData();
					const int cmd = request.exchange(0);
					if (cmd == 1) ReadPreview();
					else if (cmd == 2) ChooseRandomMv();
					else if (cmd == 3) { ResetPlaylist(); SetStatus("Random MV queue stopped."); }
					else if (cmd == 4) AddPreviewOutfit();
					else if (cmd == 5) SaveRandomOutfits();
					else if (cmd == 6) LoadRandomOutfits();
					else if (cmd == 7) { { std::lock_guard lock(queueMutex); ReleaseSavedOutfitHandles(savedOutfits); savedOutfits.clear(); } SetStatus("已清空随机衣装表。"); }
					else if (cmd >= 2000) RemoveRandomOutfit(cmd - 2000);
					else if (cmd >= 16) GroupDress(cmd - 16);
					if (nextAt && GetTickCount64() >= nextAt) OpenNextFormation();
					if (waitingForOverlay && !startFallbackAttempted && startFallbackAt && now >= startFallbackAt) {
						startFallbackAttempted = true;
						startFallbackAt = 0;
						void* presenter = Target(confirmHandle);
						auto* klass = static_cast<Il2CppClass*>(KlassOf(presenter));
						const auto* invoke = g_liveInvoke1 ? g_liveInvoke1 :
							klass ? il2cpp_class_get_method_from_name(klass, "_invokeStartLiveAsync", 1) : nullptr;
						if (presenter && invoke && invoke->methodPointer) {
							try {
								alignas(16) unsigned char cancellation[32]{};
								invoke->InvokeAsVoid(static_cast<Il2CppObject*>(presenter),
									{reinterpret_cast<Il2CppObject*>(cancellation)});
								Log(std::format("[mv-tools] delayed presenter start fallback invoked song={}", g_randomMvStartSong));
							} catch (...) { Log("[mv-tools] delayed presenter start fallback threw"); }
						} else Log("[mv-tools] delayed presenter start fallback unavailable");
					}
					if (waitingForOverlay && GetTickCount64() >= overlayDeadline) {
						Log(std::format("[mv-tools] random MV start timed out song={} track={}/{}",
							g_randomMvStartSong, nextTrack, playlist.size()));
						ResetPlaylist();
						SetStatus("The MV playback did not start.");
					}
					CompleteRandomMv();
				} catch (...) {
					ResetPlaylist();
					SetStatus("MV tool could not complete the requested change.");
				}
			}

			HOOK_ORIG_TYPE Preview_Dispose_orig;
			void Preview_Dispose_hook(void* self, const MethodInfo* method) {
				if (self == Target(previewHandle)) Remember(previewHandle, nullptr);
				HOOK_CAST_CALL(void, Preview_Dispose)(self, method);
			}

			HOOK_ORIG_TYPE Preview_Refresh_orig;
			void Preview_Refresh_hook(void* self, const MethodInfo* method) {
				HOOK_CAST_CALL(void, Preview_Refresh)(self, method);
				if (Target(previewHandle) != self) Remember(previewHandle, self);
			}

			HOOK_ORIG_TYPE Preview_Modify_orig;
			void Preview_Modify_hook(void* self, void* action, const MethodInfo* method) {
				HOOK_CAST_CALL(void, Preview_Modify)(self, action, method);
				if (Target(previewHandle) != self) Remember(previewHandle, self);
			}

			void Install() {
				const auto capturePreview = [](const char* name, int arity, void* detour, HOOK_ORIG_TYPE& original) {
					const auto* method = ExtraSpreadVocals::Method("PRISM.Adapters.CostumeChange", "CostumeChangeViewModel", name, arity);
					if (method && method->methodPointer) HookAt(name, (void*)method->methodPointer, detour, original);
				};
				capturePreview("Dispose", 0, (void*)Preview_Dispose_hook, Preview_Dispose_orig);
				capturePreview("RefreshViewModels", 0, (void*)Preview_Refresh_hook, Preview_Refresh_orig);
				capturePreview("ModifyPreview", 1, (void*)Preview_Modify_hook, Preview_Modify_orig);
				auto* dispose = ExtraSpreadVocals::Method("PRISM.Adapters.Live", "LiveMVOverlaySequencer", "Dispose", 0);
				if (dispose && dispose->methodPointer)
					HookAt("MV tools playlist finished", (void*)dispose->methodPointer, (void*)Overlay_Dispose_hook, Overlay_Dispose_orig);
			}
		}

		namespace FocusFraming::SplitScreen {
			constexpr const char* core = "UnityEngine.CoreModule.dll";
			constexpr int maxActors = 16;

			struct EngineMethods {
				Il2CppClass* gameObject = nullptr;
				Il2CppReflectionType* cameraType = nullptr;
				Il2CppReflectionType* rawImageType = nullptr;
				Il2CppReflectionType* rectType = nullptr;
				Il2CppReflectionType* canvasType = nullptr;
				const MethodInfo* newGameObject = nullptr;
				const MethodInfo* newUiObject = nullptr;
				const MethodInfo* addComponent = nullptr;
				const MethodInfo* getTemporary = nullptr;
				const MethodInfo* releaseTemporary = nullptr;
				const MethodInfo* destroy = nullptr;
				const MethodInfo* lookRotation = nullptr;
				const MethodInfo* width = nullptr;
				const MethodInfo* height = nullptr;
				const MethodInfo* frameCount = nullptr;

				bool Resolve() {
					gameObject = (Il2CppClass*)il2cpp_symbols_logged::get_class(core, "UnityEngine", "GameObject");
					if (!gameObject) return false;
					cameraType = reflection::typeof(core, "UnityEngine", "Camera");
					rawImageType = reflection::typeof("UnityEngine.UI.dll", "UnityEngine.UI", "RawImage");
					rectType = reflection::typeof(core, "UnityEngine", "RectTransform");
					canvasType = reflection::typeof("UnityEngine.UIModule.dll", "UnityEngine", "Canvas");
					newGameObject = il2cpp_class_get_method_from_name(gameObject, ".ctor", 1);
					newUiObject = il2cpp_class_get_method_from_name(gameObject, ".ctor", 2);
					addComponent = il2cpp_class_get_method_from_name(gameObject, "AddComponent", 1);
					getTemporary = il2cpp_symbols_logged::get_method(core, "UnityEngine", "RenderTexture", "GetTemporary", 5);
					releaseTemporary = il2cpp_symbols_logged::get_method(core, "UnityEngine", "RenderTexture", "ReleaseTemporary", 1);
					destroy = il2cpp_symbols_logged::get_method(core, "UnityEngine", "Object", "Destroy", 1);
					lookRotation = il2cpp_symbols_logged::get_method(core, "UnityEngine", "Quaternion", "LookRotation", 2);
					width = il2cpp_symbols_logged::get_method(core, "UnityEngine", "Screen", "get_width", 0);
					height = il2cpp_symbols_logged::get_method(core, "UnityEngine", "Screen", "get_height", 0);
					frameCount = il2cpp_symbols_logged::get_method(core, "UnityEngine", "Time", "get_frameCount", 0);
					const MethodInfo* methods[]{newGameObject, newUiObject, addComponent, getTemporary, releaseTemporary,
						destroy, lookRotation, width, height, frameCount};
					return cameraType && rawImageType && rectType && canvasType && std::all_of(std::begin(methods), std::end(methods),
						[](const MethodInfo* method) { return method && method->methodPointer; });
				}
			};
			EngineMethods engine;
			bool installed = false;

			bool Alive(void* object) {
				return object && reflection::UnityObject_op_Implicit(static_cast<Il2CppObject*>(object));
			}

			Il2CppObject* InvokeCreation(const MethodInfo* method, Il2CppObject* instance,
				std::initializer_list<Il2CppObject*> parameters) {
				Il2CppObject* exception = nullptr;
				auto* result = reflection::InvokeInTry(method, instance,
					const_cast<Il2CppObject**>(parameters.begin()), &exception, "MV split setup");
				if (exception) Log(std::format("[mv-split] {}: {}", method->GetFullName(),
					Il2CppStrOf(reflection::Exception_getMessage(exception))));
				return exception ? nullptr : result;
			}

			struct OwnedObject {
				void* handle = nullptr;

				Il2CppObject* Get() const { return handle ? static_cast<Il2CppObject*>(il2cpp_gchandle_get_target(handle)) : nullptr; }

				void Destroy() {
					if (auto* object = Get(); Alive(object)) engine.destroy->InvokeAsVoid(nullptr, {object});
					if (handle) il2cpp_gchandle_free(std::exchange(handle, nullptr));
				}
			};

			Il2CppObject* NewObject(OwnedObject& owner, const char* name, bool ui = false) {
				auto* object = (Il2CppObject*)il2cpp_object_new(engine.gameObject);
				if (!object) return nullptr;
				owner.handle = il2cpp_gchandle_new(object, false);
				auto* label = reinterpret_cast<Il2CppObject*>(il2cpp_string_new(name));
				if (ui) {
					auto* types = reflection::CreateManagedTypeArray({engine.rectType});
					if (!types) return nullptr;
					InvokeCreation(engine.newUiObject, object, {label, reinterpret_cast<Il2CppObject*>(types)});
				} else {
					InvokeCreation(engine.newGameObject, object, {label});
				}
				if (!Alive(object)) return nullptr;
				WriteValue(object, "SetActive", false);
				return object;
			}

			Il2CppObject* AddComponent(Il2CppObject* object, Il2CppReflectionType* type) {
				return object ? InvokeCreation(engine.addComponent, object, {reinterpret_cast<Il2CppObject*>(type)}) : nullptr;
			}

			Il2CppObject* NewTargetTexture(int w, int h) {
				int depth = 24, format = 7, readWrite = 0; // RenderTextureFormat.Default, RenderTextureReadWrite.Default
				auto make = [&]() {
					return InvokeCreation(engine.getTemporary, nullptr, {reinterpret_cast<Il2CppObject*>(&w),
						reinterpret_cast<Il2CppObject*>(&h), reinterpret_cast<Il2CppObject*>(&depth),
						reinterpret_cast<Il2CppObject*>(&format), reinterpret_cast<Il2CppObject*>(&readWrite)});
				};
				if (auto* target = make(); Alive(target)) return target;
				depth = 16;
				format = 0; // RenderTextureFormat.ARGB32
				return make();
			}

			void ReleasePanelTexture(OwnedObject& texture);

			struct Panel {
				OwnedObject cameraObject, imageObject, texture;
				int width = 0, height = 0;
				int baseWidth = 0, baseHeight = 0, firstPreviewFrame = 0;
				int requestedWidth = 0, requestedHeight = 0;
				ULONGLONG resizeAfter = 0;
				bool triedResize = false;
				bool previewResolution = false;
				bool cameraActive = false, imageVisible = false;
				Il2CppObject* Camera() const { return OutfitCall(cameraObject.Get(), "GetComponent", {reinterpret_cast<Il2CppObject*>(engine.cameraType)}); }

				bool Create(void* source, Il2CppObject* parent, int index, const BarLayout& layout, int w, int h) {
					auto* cameraRoot = NewObject(cameraObject, "MV split camera");
					auto* camera = AddComponent(cameraRoot, engine.cameraType);
					if (!Alive(camera)) {
						Log(std::format("[mv-split] panel {} camera creation failed (root={})", index + 1, cameraRoot != nullptr));
						return false;
					}
					auto* imageRoot = NewObject(imageObject, "MV split panel", true);
					auto* image = AddComponent(imageRoot, engine.rawImageType);
					auto* rect = OutfitCall(image, "get_rectTransform");
					if (!Alive(image) || !Alive(rect)) {
						Log(std::format("[mv-split] panel {} image creation failed (root={}, image={})",
							index + 1, imageRoot != nullptr, image != nullptr));
						return false;
					}

					auto* rt = NewTargetTexture(w, h);
					if (!Alive(rt)) {
						Log(std::format("[mv-split] panel {} texture allocation failed at {}x{}", index + 1, w, h));
						return false;
					}
					texture.handle = il2cpp_gchandle_new(rt, false);

					OutfitCall(camera, "CopyFrom", {static_cast<Il2CppObject*>(source)});
					OutfitCall(camera, "set_targetTexture", {rt});
					WriteValue(camera, "set_rect", Rect_t{0, 0, 1, 1});
					WriteValue(camera, "set_aspect", static_cast<float>(w) / h);
					WriteValue(camera, "set_orthographic", false);
					WriteValue(camera, "set_fieldOfView", 37.0f);
					WriteValue(camera, "set_allowMSAA", false);
					float sourceDepth = 0;
					ReadValue(source, "get_depth", sourceDepth);
					WriteValue(camera, "set_depth", sourceDepth - 1.0f);
					// The new render target needs an initialized color even when the source shares its color buffer.
					if (OutfitNumber(camera, "get_clearFlags") > 2) WriteValue(camera, "set_clearFlags", 2);
					OutfitCall(camera, "ResetWorldToCameraMatrix");

					bool keepWorldPosition = false;
					OutfitCall(rect, "SetParent", {parent, reinterpret_cast<Il2CppObject*>(&keepWorldPosition)});
					if (!Alive(OutfitCall(rect, "get_parent"))) {
						Log(std::format("[mv-split] panel {} could not attach to the canvas", index + 1));
						return false;
					}
					OutfitCall(rect, "SetAsFirstSibling");
					WriteValue(rect, "set_localRotation", Quaternion_t{0, 0, 0, 1});
					WriteValue(rect, "set_localScale", Vector3_t{1, 1, 1});
					layout.Write(rect);
					OutfitCall(image, "set_texture", {rt});
					WriteValue(image, "set_raycastTarget", false);
					width = baseWidth = w;
					height = baseHeight = h;
					return true;
				}

				void SetPreviewResolution(float clientScale, int frame) {
					const bool enabled = clientScale > 0;
					if (!enabled && !previewResolution) return;
					const bool changedOutput = std::exchange(previewResolution, enabled) != enabled;
					const float minimumScale = std::max(1.0f, std::min(1080.0f / baseHeight, 1920.0f / baseWidth));
					const float maximumScale = std::min(2160.0f / baseHeight, 3840.0f / baseWidth);
					const float scale = enabled ? std::min(maximumScale, std::max(clientScale, minimumScale)) : 1.0f;
					const int w = static_cast<int>(std::lround(baseWidth * scale));
					const int h = static_cast<int>(std::lround(baseHeight * scale));
					const ULONGLONG now = GetTickCount64();
					if (changedOutput || w != requestedWidth || h != requestedHeight) {
						requestedWidth = w;
						requestedHeight = h;
						resizeAfter = changedOutput ? now : now + 160;
						triedResize = false;
					}
					if (changedOutput) firstPreviewFrame = frame + 1;
					if ((w == width && h == height) || now < resizeAfter || triedResize) return;
					triedResize = true;
					auto* camera = Camera();
					auto* image = OutfitCall(imageObject.Get(), "GetComponent", {reinterpret_cast<Il2CppObject*>(engine.rawImageType)});
					if (!Alive(camera) || !Alive(image)) return;
					auto* rt = NewTargetTexture(w, h);
					if (!Alive(rt)) return;
					const auto handle = il2cpp_gchandle_new(rt, false);
					OutfitCall(camera, "set_targetTexture", {rt});
					WriteValue(camera, "set_aspect", static_cast<float>(baseWidth) / baseHeight);
					OutfitCall(image, "set_texture", {rt});
					ReleasePanelTexture(texture);
					texture.handle = handle;
					width = w;
					height = h;
					firstPreviewFrame = frame + 1;
				}

				void SetOutput(bool render, bool show) {
					if (render != cameraActive) {
						WriteValue(Camera(), "set_enabled", render);
						WriteValue(cameraObject.Get(), "SetActive", render);
						cameraActive = render;
					}
					if (show != imageVisible) {
						WriteValue(imageObject.Get(), "SetActive", show);
						imageVisible = show;
					}
				}

				void Release() {
					if (auto* camera = Camera(); Alive(camera)) {
						WriteValue(camera, "set_enabled", false);
						OutfitCall(camera, "set_targetTexture", {nullptr});
					}
					if (auto* image = imageObject.Get(); Alive(image)) WriteValue(image, "SetActive", false);
					ReleasePanelTexture(texture);
					imageObject.Destroy();
					cameraObject.Destroy();
					previewResolution = false;
					cameraActive = imageVisible = false;
				}
			};

			struct SplitPreview {
				HWND window = nullptr;
				bool displayed = false;
				bool useLinearReadback = false;
				std::atomic<float> pendingWheel{0};
				int lastFrame = -1, errors = 0;
				unsigned mvFrames = 0, readbacks = 0, presented = 0;
				ULONGLONG sampleStart = 0;
				int id = 0;

				static LRESULT CALLBACK WindowProc(HWND hwnd, UINT message, WPARAM wParam, LPARAM lParam) {
					if (message == WM_NCCREATE) {
						auto* params = reinterpret_cast<CREATESTRUCTW*>(lParam);
						SetWindowLongPtrW(hwnd, GWLP_USERDATA, reinterpret_cast<LONG_PTR>(params->lpCreateParams));
					}
					auto* self = reinterpret_cast<SplitPreview*>(GetWindowLongPtrW(hwnd, GWLP_USERDATA));
					if (message == WM_MOUSEACTIVATE) return MA_NOACTIVATE;
					if (message == WM_MOUSEWHEEL && self && self->id == 0 && GetMvNormalFocusWindow()) {
						self->pendingWheel.fetch_add(static_cast<float>(GET_WHEEL_DELTA_WPARAM(wParam)) / WHEEL_DELTA,
							std::memory_order_relaxed);
						return 0;
					}
					if (message == WM_CLOSE && self) {
						SetMvSplitPreviewPane(self->id, -1);
						DestroyWindow(hwnd);
						return 0;
					}
					if (message == WM_NCDESTROY && self) { self->window = nullptr; self->displayed = false; }
					if (message == WM_ERASEBKGND) return 1;
					if (message == WM_PAINT) {
						PAINTSTRUCT paint{};
						BeginPaint(hwnd, &paint);
						EndPaint(hwnd, &paint);
						return 0;
					}
					return DefWindowProcW(hwnd, message, wParam, lParam);
				}

				bool Open(int preview) {
					id = preview;
					pendingWheel.store(0, std::memory_order_relaxed);
					lastFrame = -1;
					errors = 0;
					useLinearReadback = false;
					mvFrames = readbacks = presented = 0;
					sampleStart = GetTickCount64();
					constexpr auto className = L"ScspMvSplitPreviewWindow";
					HINSTANCE instance = GetModuleHandleW(nullptr);
					WNDCLASSW wc{};
					wc.lpfnWndProc = WindowProc;
					wc.hInstance = instance;
					wc.hCursor = LoadCursorW(nullptr, MAKEINTRESOURCEW(32512));
					wc.lpszClassName = className;
					if (!RegisterClassW(&wc) && GetLastError() != ERROR_CLASS_ALREADY_EXISTS) return false;
					const auto title = preview ? L"MV camera preview B" : L"MV camera preview A";
					window = CreateWindowExW(WS_EX_APPWINDOW | WS_EX_NOACTIVATE, className, title, WS_OVERLAPPEDWINDOW,
						CW_USEDEFAULT, CW_USEDEFAULT, 420, 520, nullptr, nullptr, instance, this);
					if (window) ShowWindow(window, SW_SHOWNOACTIVATE);
					return window != nullptr;
				}

				void Close() {
					if (window) DestroyWindow(window);
					displayed = false;
				}

				void Pump() const {
					if (!window) return;
					MSG message{};
					while (window && PeekMessageW(&message, window, 0, 0, PM_NOREMOVE) && message.message != WM_QUIT) {
						if (!PeekMessageW(&message, window, 0, 0, PM_REMOVE)) break;
						TranslateMessage(&message);
						DispatchMessageW(&message);
					}
				}
			};
			SplitPreview splitPreviews[2];

			HWND NormalFocusPreviewWindow() {
				return GetMvNormalFocusWindow() ? splitPreviews[0].window : nullptr;
			}

			float TakeNormalFocusWheelDelta() {
				return splitPreviews[0].pendingWheel.exchange(0, std::memory_order_relaxed);
			}

			struct AsyncTextureRequest {
				void* ptr = nullptr;
				int version = 0;
			};
			static_assert(sizeof(AsyncTextureRequest) == 16);

			struct AsyncTextureReadback {
				using Submit = void(*)(void*, int, int, void*, AsyncTextureRequest*);
				using Status = bool(*)(AsyncTextureRequest*);
				using LayerSize = int(*)(AsyncTextureRequest*);
				using LayerData = const void*(*)(AsyncTextureRequest*, int);
				const FieldInfo* cachedPtr = nullptr;
				Submit submit = nullptr;
				Status done = nullptr;
				Status failed = nullptr;
				LayerSize size = nullptr;
				LayerData data = nullptr;

				bool Available() {
					static const bool resolved = [this] {
						cachedPtr = il2cpp_symbols::get_field(core, "UnityEngine", "Object", "m_CachedPtr");
						submit = reinterpret_cast<Submit>(il2cpp_resolve_icall(
							"UnityEngine.Rendering.AsyncGPUReadback::Request_Internal_Texture_2_Injected"));
						done = reinterpret_cast<Status>(il2cpp_resolve_icall("UnityEngine.Rendering.AsyncGPUReadbackRequest::IsDone"));
						failed = reinterpret_cast<Status>(il2cpp_resolve_icall("UnityEngine.Rendering.AsyncGPUReadbackRequest::HasError"));
						size = reinterpret_cast<LayerSize>(il2cpp_resolve_icall("UnityEngine.Rendering.AsyncGPUReadbackRequest::GetLayerDataSize"));
						data = reinterpret_cast<LayerData>(il2cpp_resolve_icall("UnityEngine.Rendering.AsyncGPUReadbackRequest::GetDataRaw"));
						return cachedPtr && submit && done && failed && size && data;
					}();
					return resolved;
				}
			};
			AsyncTextureReadback textureReadback;

			struct CameraReadback {
				AsyncTextureRequest request;
				void* target = nullptr;
				int frame = -1;
			};
			// Preserve the frame cadence when Unity takes several frames to return a readback.
			CameraReadback previewRequests[2][4]{};
			std::vector<OwnedObject> retiredTargets;

			void ReturnPanelTexture(OwnedObject& texture) {
				if (auto* rt = texture.Get(); Alive(rt)) engine.releaseTemporary->InvokeAsVoid(nullptr, {rt});
				il2cpp_gchandle_free(std::exchange(texture.handle, nullptr));
			}

			bool HasPendingReadback(void* target) {
				for (const auto& requests : previewRequests)
					for (const auto& frame : requests)
						if (frame.target == target) return true;
				return false;
			}

			void ReleasePanelTexture(OwnedObject& texture) {
				if (!texture.handle) return;
				// A temporary RenderTexture must stay rented until Unity has finished reading it.
				if (HasPendingReadback(texture.handle))
					retiredTargets.push_back({std::exchange(texture.handle, nullptr)});
				else
					ReturnPanelTexture(texture);
			}

			void CollectRetiredTargets() {
				std::erase_if(retiredTargets, [](OwnedObject& texture) {
					if (HasPendingReadback(texture.handle)) return false;
					ReturnPanelTexture(texture);
					return true;
				});
			}

			void CloseSplitPreviews() {
				StopMvCameraWindows();
				for (int i = 0; i < 2; ++i) {
					splitPreviews[i].Close();
					SetMvSplitPreviewPane(i, -1);
					for (auto& pending : previewRequests[i])
						if (pending.target && textureReadback.done(&pending.request)) pending = {};
				}
				CollectRetiredTargets();
			}

			bool UpdatePreviewFeed(int index, const Panel* panel, int frame, std::string& error) {
				auto& preview = splitPreviews[index];
				auto& requests = previewRequests[index];
				CameraReadback latest{};
				for (auto& pending : requests) {
					if (!pending.target || !textureReadback.done(&pending.request)) continue;
					if (panel && pending.target == panel->texture.handle && pending.frame > preview.lastFrame) {
						if (!textureReadback.failed(&pending.request)) {
							if (pending.frame > latest.frame) latest = pending;
						} else {
							++preview.errors;
							preview.useLinearReadback = true;
						}
					}
					pending = {};
				}
				if (!panel) return true;
				if (latest.target) {
					const int bytes = textureReadback.size(&latest.request);
					const void* pixels = textureReadback.data(&latest.request, 0);
					const int pitch = bytes / panel->height;
					if (!pixels || bytes % panel->height || pitch < panel->width * 4) {
						error = "camera readback returned an unexpected image size";
						return false;
					}
					bool displayed = false;
					if (!DrawMvCameraFrame(index, preview.window, pixels, pitch, panel->width, panel->height, displayed, error))
						return false;
					preview.lastFrame = latest.frame;
					preview.errors = 0;
					if (displayed) ++preview.presented;
					if (displayed && !std::exchange(preview.displayed, true))
						Log(std::format("[mv-split] direct camera preview {} displayed its first frame at {}x{}",
							index + 1, panel->width, panel->height));
				}
				if (preview.errors >= 6) {
					error = "Unity could not read the camera texture";
					return false;
				}
				if (frame < panel->firstPreviewFrame || IsIconic(preview.window)) return true;
				++preview.mvFrames;
				for (auto& pending : requests) {
					if (pending.target) continue;
					auto* target = panel->texture.Get();
					if (!Alive(target)) return true;
					void* nativeTexture = il2cpp_symbols::read_field<void*>(target, textureReadback.cachedPtr);
					if (!nativeTexture) return true;
					constexpr int rgbaSrgb = 4; // UnityEngine.Experimental.Rendering.GraphicsFormat.R8G8B8A8_SRGB
					constexpr int rgbaLinear = 8; // GraphicsFormat.R8G8B8A8_UNorm
					const int format = preview.useLinearReadback ? rgbaLinear : rgbaSrgb;
					textureReadback.submit(nativeTexture, 0, format, nullptr, &pending.request);
					pending.target = panel->texture.handle;
					pending.frame = frame;
					++preview.readbacks;
					break;
				}
				const ULONGLONG now = GetTickCount64();
				if (now - preview.sampleStart >= 8000) {
					const double perSecond = 1000.0 / (now - preview.sampleStart);
					Log(std::format("[mv-split] preview {} {}x{}: MV {:.1f} fps, sampled {:.1f} fps, presented {:.1f} fps",
						index + 1, panel->width, panel->height, preview.mvFrames * perSecond,
						preview.readbacks * perSecond, preview.presented * perSecond));
					preview.mvFrames = preview.readbacks = preview.presented = 0;
					preview.sampleStart = now;
				}
				return true;
			}

			unsigned UpdateSplitPreviews(Panel* panels, int count, int frame) {
				int panes[2]{-1, -1};
				float clientScale[mvSplitPanelCount]{};
				for (int i = 0; i < 2; ++i) {
					auto& preview = splitPreviews[i];
					preview.Pump();
					const int pane = GetMvSplitPreviewPane(i);
					if (pane < 0) {
						if (preview.window) preview.Close();
						ResetMvCameraWindow(i);
					} else if (!textureReadback.Available() || (!preview.window && !preview.Open(i))) {
						Log(std::format("[mv-split] direct camera preview {} unavailable", i + 1));
						SetMvSplitPreviewPane(i, -1);
					} else {
						panes[i] = std::min(pane, count - 1);
						const auto& panel = panels[panes[i]];
						RECT client{};
						GetClientRect(preview.window, &client);
						const float scale = std::min(static_cast<float>(client.right) / panel.baseWidth,
							static_cast<float>(client.bottom) / panel.baseHeight);
						clientScale[panes[i]] = std::max({1.0f, scale, clientScale[panes[i]]});
					}
				}
				for (int i = 0; i < count; ++i)
					panels[i].SetPreviewResolution(clientScale[i], frame);
				unsigned detachedPanels = 0;
				for (int i = 0; i < 2; ++i) {
					std::string error;
					const int pane = panes[i];
					if (UpdatePreviewFeed(i, pane < 0 ? nullptr : &panels[pane], frame, error)) {
						if (pane >= 0) detachedPanels |= 1u << pane;
					} else {
						Log(std::format("[mv-split] direct camera preview {} stopped: {}", i + 1, error));
						ResetMvCameraWindow(i);
						splitPreviews[i].Close();
						SetMvSplitPreviewPane(i, -1);
					}
				}
				CollectRetiredTargets();
				if (!detachedPanels) StopMvCameraWindows();
				return detachedPanels;
			}

			std::array<BarLayout, mvSplitPanelCount> PanelLayouts(int layout, float aspect) {
				std::array<BarLayout, mvSplitPanelCount> panes{};
				const int count = splitLayouts[layout].count;
				if (layout == SplitRightStack) {
					const float side = std::min(0.46f / aspect, 0.38f);
					const float split = 1.0f - side;
					const float lower = side * aspect;
					panes[0] = {{0, 0}, {split, 1}, {}, {}};
					panes[1] = {{split, lower}, {1, 1}, {}, {}};
					panes[2] = {{split, 0}, {1, lower}, {}, {}};
				} else if (layout == SplitBottomPair) {
					panes[0] = {{0, 0.36f}, {1, 1}, {}, {}};
					panes[1] = {{0, 0}, {0.5f, 0.36f}, {}, {}};
					panes[2] = {{0.5f, 0}, {1, 0.36f}, {}, {}};
				} else if (layout == SplitPictureInPicture) {
					constexpr float heightScale = 1.8f;
					constexpr float widthScale = heightScale * 1.2f;
					const float inset = std::min(0.24f / aspect, 0.26f) * widthScale;
					panes[0] = {{0, 0}, {1, 1}, {}, {}};
					panes[1] = {{0.035f, 0.94f - (0.94f - 0.57f) * heightScale}, {0.035f + inset, 0.94f}, {}, {}};
				} else if (layout == SplitFocusPortrait) {
					const float width = std::min(1.0f, 0.5625f / std::max(0.01f, aspect));
					panes[0] = {{0, 0}, {width, 1}, {}, {}};
				} else {
					for (int i = 0; i < count; ++i)
						panes[i] = {{static_cast<float>(i) / count, 0}, {static_cast<float>(i + 1) / count, 1}, {}, {}};
				}
				return panes;
			}

			struct HiddenMask {
				void* handle = nullptr;
				bool wasActive = false;

				void Hide(Il2CppObject* object) {
					if (!object || !ReadValue(object, "get_activeSelf", wasActive)) return;
					handle = newWeakHandle(object, false);
					WriteValue(object, "SetActive", false);
				}

				void Restore() {
					if (!handle) return;
					auto* object = il2cpp_gchandle_get_target(handle);
					if (Alive(object)) WriteValue(object, "SetActive", wasActive);
					il2cpp_gchandle_free(std::exchange(handle, nullptr));
				}
			};

			struct Renderer {
				Panel panels[mvSplitPanelCount]{};
				HiddenMask masks[2]{};
				OwnedObject fallbackCanvas;
				void* source = nullptr;
				void* owner = nullptr;
				int width = 0, height = 0, layout = SplitFive;
				float heading = 0;
				bool overlayVisible = false;

				void SetOverlayVisible(bool show) {
					if (show == overlayVisible) return;
					overlayVisible = show;
					if (show) {
						auto* view = portraitMask.View();
						void* left = RunwayDump::ReadPtr(view, "leftBox");
						void* right = RunwayDump::ReadPtr(view, "rightBox");
						masks[0].Hide(Alive(left) ? OutfitCall(left, "get_gameObject") : nullptr);
						masks[1].Hide(Alive(right) ? OutfitCall(right, "get_gameObject") : nullptr);
					} else {
						for (auto& mask : masks) mask.Restore();
					}
				}

				Il2CppObject* CanvasParent(void* view, void* left, void* right) {
					bool includeInactive = false;
					for (void* object : {left, right, view}) {
						if (!Alive(object)) continue;
						auto* canvas = OutfitCall(object, "GetComponentInParent",
							{reinterpret_cast<Il2CppObject*>(engine.canvasType), reinterpret_cast<Il2CppObject*>(&includeInactive)});
						auto* root = OutfitCall(canvas, "get_rootCanvas");
						auto* parent = OutfitCall(root, "get_transform");
						if (Alive(parent)) return parent;
					}
					auto* canvasObject = NewObject(fallbackCanvas, "MV split canvas", true);
					auto* canvas = AddComponent(canvasObject, engine.canvasType);
					if (!Alive(canvas)) return nullptr;
					WriteValue(canvas, "set_renderMode", 0); // ScreenSpaceOverlay
					WriteValue(canvas, "set_sortingOrder", -32768);
					return OutfitCall(canvas, "get_transform");
				}

				bool Create(void* camera, int w, int h, int selectedLayout, bool showOverlay = true) {
					auto* view = portraitMask.View();
					void* left = RunwayDump::ReadPtr(view, "leftBox");
					void* right = RunwayDump::ReadPtr(view, "rightBox");
					auto* parent = CanvasParent(view, left, right);
					if (!Alive(parent)) {
						Log(std::format("[mv-split] canvas unavailable (left={}, right={})", Alive(left), Alive(right)));
						return false;
					}
					Vector3_t forward{};
					if (ReadValue(OutfitCall(camera, "get_transform"), "get_forward", forward) &&
						std::hypot(forward.x, forward.z) > 0.01f)
						heading = std::atan2(forward.x, forward.z);

					const auto panes = PanelLayouts(selectedLayout, static_cast<float>(w) / h);
					const float scale = std::min(1.0f, 900.0f / h);
					const int count = splitLayouts[selectedLayout].count;
					for (int i = count - 1; i >= 0; --i) {
						const auto& pane = panes[i];
						const int paneWidth = std::max(1, static_cast<int>(std::lround(w * scale * (pane.maxAnchor.x - pane.minAnchor.x))));
						const int paneHeight = std::max(1, static_cast<int>(std::lround(h * scale * (pane.maxAnchor.y - pane.minAnchor.y))));
						if (!panels[i].Create(camera, parent, i, pane, paneWidth, paneHeight)) return false;
					}
					portraitMask.Restore();
					SetOverlayVisible(showOverlay);
					if (auto* canvas = fallbackCanvas.Get(); Alive(canvas)) WriteValue(canvas, "SetActive", true);
					for (int i = 0; i < count; ++i) panels[i].SetOutput(true, showOverlay);
					source = camera;
					width = w;
					height = h;
					layout = selectedLayout;
					return true;
				}

				void Release() {
					for (auto& panel : panels) panel.Release();
					SetOverlayVisible(false);
					fallbackCanvas.Destroy();
					source = nullptr;
					owner = nullptr;
					heading = 0;
				}
			};
			Renderer renderer;
			void* failedSource = nullptr;
			int failedLayout = SplitAuto;
			int lastFrame = -1;

			int ReadStaticInt(const MethodInfo* method) {
				return reinterpret_cast<int(*)(const MethodInfo*)>(method->methodPointer)(method);
			}

			OutfitArray Actors(void* owner, CameraPath path) {
				if (path == CameraPath::Legacy) return OutfitList(OutfitCall(
					OutfitCall(owner, "get_LiveCharacterController"), "GetCharacters"));
				void* scene = OutfitCall(owner, "get_MvScene");
				return OutfitList(OutfitCall(scene, "get_Characters"));
			}

			bool ActorCenter(void* actor, Vector3_t& center, Vector3_t& legs) {
				if (!actor) return false;
				const char* type = RunwayDump::ClassNameOf(actor);
				if (type && std::string_view(type) == "TimelineSceneCharacter") {
					void* playing = OutfitCall(actor, "get_PlayingCharacter");
					actor = playing ? playing : OutfitCall(actor, "get_Character");
				}
				if (!Alive(actor)) return false;
				Vector3_t root{};
				if (!ReadValue(OutfitCall(actor, "get_transform"), "get_position", root)) return false;
				if (!ReadValue(actor, "GetCharacterBoundCenter", center) ||
					std::hypot(center.x - root.x, center.z - root.z) > 1.25f ||
					center.y < root.y || center.y > root.y + 2.3f)
					center = {root.x, root.y + 0.9f, root.z};
				legs = {center.x, root.y + std::clamp((center.y - root.y) * 0.5f, 0.32f, 0.58f), center.z};
				return std::isfinite(center.x) && std::isfinite(center.y) && std::isfinite(center.z);
			}

			void FramePanel(int index, const Vector3_t& target) {
				const auto& panel = renderer.panels[index];
				auto* camera = panel.Camera();
				void* transform = OutfitCall(camera, "get_transform");
				if (!transform) return;

				float yaw, pitch, roll, horizontal, vertical, zoom;
				GetMvFixedFramingForLayout(yaw, pitch, roll, horizontal, vertical, zoom, index, renderer.layout);
				constexpr float detailAngles[]{0, -35, 35};
				const float angle = renderer.layout >= SplitRightStack ? detailAngles[index] :
					(index - (splitLayouts[renderer.layout].count - 1) * 0.5f) * 10.0f;
				const float heading = renderer.heading + (angle + yaw) * radiansPerDegree;
				const float elevation = (4.0f + pitch) * radiansPerDegree;
				const float sinHeading = std::sin(heading), cosHeading = std::cos(heading);
				const float sinElevation = std::sin(elevation), cosElevation = std::cos(elevation);
				Vector3_t look{sinHeading * cosElevation, -sinElevation, cosHeading * cosElevation};
				// Rotate the up vector with the orbit so the camera stays stable above and below the actor.
				Vector3_t up{sinHeading * sinElevation, cosElevation, cosHeading * sinElevation};
				auto* rotation = engine.lookRotation->Invoke<Il2CppObject*>(nullptr,
					{reinterpret_cast<Il2CppObject*>(&look), reinterpret_cast<Il2CppObject*>(&up)});
				if (!rotation) return;
				const float distance = std::max(0.45f, 3.5f * std::exp2(-zoom));
				WriteValue(transform, "set_position", Vector3_t{target.x - distance * look.x,
					target.y - distance * look.y, target.z - distance * look.z});
				WriteValue(transform, "set_rotation", rotation->unbox_value<Quaternion_t>());

				RenderFrame offsets{};
				offsets.transform = transform;
				if (horizontal || vertical) Translate(offsets, roll, horizontal, vertical);
				resetProjection->InvokeAsVoid(camera, {});
				if (roll) {
					Matrix projection{};
					if (ReadProjection(camera, projection)) {
						projection = AdjustProjection(projection, static_cast<float>(panel.width) / panel.height,
							roll, 1.0f);
						WriteProjection(camera, projection);
					}
				}
			}

			void Stop() {
				CloseSplitPreviews();
				if (renderer.source) {
					renderer.Release();
					Log("[mv-split] restored single camera");
				}
				mvSplitActorCount.store(0, std::memory_order_relaxed);
				failedSource = nullptr;
				failedLayout = SplitAuto;
				lastFrame = -1;
			}

			bool Update(void* camera, void* owner, CameraPath source, CameraMode mode) {
				const bool normalFocus = mode == CameraMode::Normal && GetMvNormalFocusWindow();
				if (!normalFocus) TakeNormalFocusWheelDelta();
				const bool fixedSplit = mode == CameraMode::Fixed && GetMvSplitEnabled();
				if (!installed || (!fixedSplit && !normalFocus) || !camera || !owner ||
					!portraitMask.viewHandle || g_enable_free_camera) {
					if (renderer.source || failedSource) Stop();
					return false;
				}
				const int frame = ReadStaticInt(engine.frameCount);
				if (lastFrame == frame && renderer.source == camera) return !normalFocus;
				lastFrame = frame;
				const auto actors = Actors(owner, source);
				const int count = std::clamp(actors.count, 0, maxActors);
				Vector3_t centers[maxActors]{}, legs[maxActors]{};
				bool found[maxActors]{};
				int first = -1;
				for (int i = 0; i < count; ++i) {
					found[i] = ActorCenter(il2cpp_symbols::array_get_value(actors.data, i), centers[i], legs[i]);
					if (found[i] && first < 0) first = i;
				}
				if (first < 0) {
					if (renderer.source) Stop();
					return false;
				}
				mvSplitActorCount.store(count, std::memory_order_relaxed);
				const int layout = normalFocus ? SplitFocusPortrait : ResolveSplitLayout();
				const int paneCount = splitLayouts[layout].count;
				if (failedSource == camera && failedLayout == layout) return false;
				const int w = ReadStaticInt(engine.width), h = ReadStaticInt(engine.height);
				if (w < paneCount || h < 1) return false;
				if (renderer.source != camera || renderer.width != w || renderer.height != h || renderer.layout != layout) {
					if (renderer.source) renderer.Release();
					FramingInput::previous = {};
					if (!renderer.Create(camera, w, h, layout, !normalFocus)) {
						renderer.Release();
						CloseSplitPreviews();
						failedSource = camera;
						failedLayout = layout;
						Log("[mv-split] could not create cameras or stage overlay");
						return false;
					}
					failedSource = nullptr;
					Log(std::format("[mv-split] active cameras={} actors={} layout={} path={} canvas={}",
						paneCount, count, splitLayouts[layout].name, source == CameraPath::Legacy ? "legacy" : "cinemachine",
						renderer.fallbackCanvas.Get() ? "fallback" : "live"));
				}
				renderer.owner = owner;
				FramingInput::Poll(camera, source, mode, normalFocus ? 0 : GetMvSplitPanelForLayout(layout), normalFocus);
				const unsigned detachedPanels = UpdateSplitPreviews(renderer.panels, paneCount, frame);
				const bool showOverlay = !normalFocus && detachedPanels == 0;
				if (showOverlay != renderer.overlayVisible) {
					renderer.SetOverlayVisible(showOverlay);
					Log(showOverlay ? "[mv-split] restored the in-game split overlay" : "[mv-split] detached output uses the native main window camera");
				}
				for (int i = 0; i < paneCount; ++i) {
					const bool render = normalFocus ? (detachedPanels & 1u) != 0 : showOverlay || (detachedPanels & (1u << i)) != 0;
					renderer.panels[i].SetOutput(render, showOverlay);
					if (!render) continue;
					const int requestedActor = normalFocus ? GetMvNormalFocusActor() : GetMvSplitActorForLayout(i, layout);
					const int actor = requestedActor >= 0 && requestedActor < count && found[requestedActor] ? requestedActor : first;
					FramePanel(i, layout == SplitPictureInPicture && i == 1 ? legs[actor] : centers[actor]);
				}
				return !normalFocus;
			}

			void* controlsView = nullptr;
			bool showingSplitSelection = false;
			constexpr int noNativeOperation = 0;

			bool SplitSelectionActive() {
				return renderer.source && GetMvSplitEnabled() && !liveViewClosing;
			}

			void ChooseActor(int actor) {
				if (actor < 0 || actor >= GetMvSplitActorCount()) return;
				const int panel = GetMvSplitPanelForLayout(renderer.layout);
				SetMvSplitActorForLayout(panel, actor, renderer.layout);
				Log(std::format("[mv-split] fixed button selected actor={} for position={} column={}",
					actor + 1, GetMvSplitPanelNumberForLayout(panel, renderer.layout), panel + 1));
			}

			void SyncControlButtons(void* view, void* owner) {
				if (!installed || !owner) return;
				if (controlsView != view) {
					controlsView = view;
					showingSplitSelection = false;
				}
				const bool split = SplitSelectionActive();
				if (!split && !showingSplitSelection) return;
				auto* index = RunwayDump::ReadPtr(view, "cameraIndex");
				if (!index) return;
				int desired = OutfitNumber(owner, "get_PatternIndex");
				if (split) {
					desired = GetMvSplitActorForLayout(GetMvSplitPanelForLayout(renderer.layout), renderer.layout);
					if (desired >= GetMvSplitActorCount()) desired = 0;
				}
				showingSplitSelection = split;
				if (OutfitNumber(index, "get_Value") != desired) WriteValue(index, "set_Value", desired);
			}

			HOOK_ORIG_TYPE PatternButton_orig;
			void PatternButton_hook(void* self, uint8_t unit, const MethodInfo* method) {
				if (SplitSelectionActive()) {
					void* closure = RunwayDump::ReadPtr(self, "CS$<>8__locals1");
					void* view = RunwayDump::ReadPtr(closure, "<>4__this");
					void* owner = RunwayDump::ReadPtr(closure, "camerawork");
					if ((view && view == controlsView) || (owner && owner == renderer.owner)) {
						ChooseActor(RunwayDump::ReadInt(self, "index"));
						return;
					}
				}
				HOOK_CAST_CALL(void, PatternButton)(self, unit, method);
			}

			HOOK_ORIG_TYPE LegacyIndex_orig;
			int LegacyIndex_hook(void* self, int index, const MethodInfo* method) {
				if (SplitSelectionActive() && self == renderer.owner) {
					ChooseActor(index);
					return noNativeOperation;
				}
				return HOOK_CAST_CALL(int, LegacyIndex)(self, index, method);
			}

			HOOK_ORIG_TYPE ModernIndex_orig;
			int ModernIndex_hook(void* self, int index, const MethodInfo* method) {
				if (SplitSelectionActive() && self == renderer.owner) {
					ChooseActor(index);
					return noNativeOperation;
				}
				return HOOK_CAST_CALL(int, ModernIndex)(self, index, method);
			}

			void Install() {
				installed = engine.Resolve();
				if (!installed) { Log("[mv-split] render methods unavailable"); return; }
				const auto bind = [](const char* ns, const char* type, void* hook, HOOK_ORIG_TYPE& orig) {
					const auto name = std::format("{}.ChangePatternIndex", type);
					void* target = ViewDiag::find_method_anywhere(ns, type, "ChangePatternIndex", 1);
					return target && HookAt(name.c_str(), target, hook, orig);
				};
				const bool legacy = bind("", "CameraworkManager", (void*)LegacyIndex_hook, LegacyIndex_orig);
				const bool modern = bind("PRISM.Interactions.MV", "MvSceneCamerawork", (void*)ModernIndex_hook, ModernIndex_orig);
				auto* outer = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM.Interactions.Live", "LiveMVCameraControlView");
				auto* nested = outer ? il2cpp_symbols::get_nested_class(outer, "<>c__DisplayClass18_1") : nullptr;
				const auto* click = nested ? il2cpp_class_get_method_from_name(nested, "<InitializeAsync>b__10", 1) : nullptr;
				const bool buttons = click && click->methodPointer && HookAt("LiveMVCameraControlView.PatternButton",
					(void*)click->methodPointer, (void*)PatternButton_hook, PatternButton_orig);
				Log(std::format("[mv-split] renderer ready native-selector legacy={} cinemachine={} buttons={}", legacy, modern, buttons));
			}
		}

		namespace FocusCamera {
			constexpr float kExtraZoomStops = 3.0f;
			constexpr float kRadians = 0.017453292519943295f;

			float WrappedAngle(float angle) { return std::remainder(angle, 360.0f); }
			float NativeZoom(float rate) { return std::clamp(rate, 0.0f, 1.0f); }
			float ExtendedZoom(float previous, float delta) {
				return std::clamp(previous + delta, -kExtraZoomStops, 1.0f + kExtraZoomStops);
			}
			float ExtendedFov(float angle, float extraStops) {
				if (!std::isfinite(angle) || angle <= 0 || angle >= 180 || extraStops == 0) return angle;
				const float halfAngle = std::tan(angle * (kRadians / 2));
				return std::clamp(std::atan(halfAngle * std::exp2(-extraStops)) * (2 / kRadians), 1.0f, 150.0f);
			}

			float* FloatField(void* object, const char* name) {
				const auto* field = FieldOf(KlassOf(object), name);
				return field && field->offset >= 16 ? reinterpret_cast<float*>(static_cast<char*>(object) + field->offset) : nullptr;
			}

			struct ZoomState {
				float raw;
				float native;
			};
			std::unordered_map<void*, ZoomState> modernZoom;
			std::unordered_map<void*, ZoomState> legacyZoom;

			struct SavedFocusControls {
				float horizontal = 0, vertical = 0, zoom = 0;
				bool rotated = false, zoomed = false;
			};
			struct FocusControlState {
				SavedFocusControls saved;
				void* owner = nullptr;
				unsigned viewRevision = 0;
				unsigned resetRevision = 0;

				bool StartFrame(void* self, bool& resetNative) {
					if (FocusFraming::liveViewClosing || !FocusFraming::portraitMask.viewHandle) return false;
					const auto nextReset = mvFocusResetRevision.load(std::memory_order_relaxed);
					const auto nextView = FocusFraming::liveViewRevision;
					const bool reset = resetRevision != nextReset;
					const bool sameCamera = owner == self && viewRevision == nextView;
					if (sameCamera && !reset) return false;
					resetNative = sameCamera && reset;
					if (reset) saved = {};
					owner = self;
					viewRevision = nextView;
					resetRevision = nextReset;
					return true;
				}
			};
			FocusControlState modernControls, legacyControls;

			void SetFocusZoom(std::unordered_map<void*, ZoomState>& states, void* self, float& rate, float raw) {
				const ZoomState state{raw, NativeZoom(raw)};
				rate = state.native;
				states.insert_or_assign(self, state);
			}

			ZoomState UpdateZoom(std::unordered_map<void*, ZoomState>& states, void* camera, float native, float delta) {
				const auto previous = states.find(camera);
				const float raw = ExtendedZoom(previous != states.end() && previous->second.native == native
					? previous->second.raw : native, delta);
				const ZoomState state{raw, NativeZoom(raw)};
				states.insert_or_assign(camera, state);
				return state;
			}

			template <typename Action>
			void ForEachVirtualCamera(void* focus, Action action) {
				void* dictionary = RunwayDump::ReadPtr(focus, "cameraDictionary");
				if (!dictionary) return;
				void* entries = RunwayDump::ReadPtr(dictionary, "_entries");
				if (!entries) return;
				const int count = std::clamp(RunwayDump::ReadInt(dictionary, "_count"), 0, 512);
				const int size = std::min(count, RunwayDump::ArrayLength(entries));
				for (int i = 0; i < size; ++i) {
					void* entry = il2cpp_symbols::array_get_value(entries, i);
					void* camera = entry ? RunwayDump::ReadPtr(entry, "key") : nullptr;
					if (camera) action(camera);
				}
			}

			float* VirtualCameraFov(void* camera) {
				const auto* lens = FieldOf(KlassOf(camera), "m_Lens");
				if (!lens || lens->offset != 0xb8) return nullptr;
				const auto* fov = FieldOf(il2cpp_class_from_il2cpp_type(lens->type), "FieldOfView");
				return fov && fov->offset == 16 ? reinterpret_cast<float*>(static_cast<char*>(camera) + lens->offset) : nullptr;
			}

			struct Axis {
				float* value;
				float* minimum;
				float* maximum;
				bool* wrap;
			};
			Axis ResolveAxis(void* pov, const char* name, int expectedOffset) {
				const auto* axis = FieldOf(KlassOf(pov), name);
				if (!axis || axis->offset != expectedOffset) return {};
				auto* klass = il2cpp_class_from_il2cpp_type(axis->type);
				const auto* value = FieldOf(klass, "Value");
				const auto* minimum = FieldOf(klass, "m_MinValue");
				const auto* maximum = FieldOf(klass, "m_MaxValue");
				const auto* wrap = FieldOf(klass, "m_Wrap");
				if (!value || value->offset != 16 || !minimum || minimum->offset != 0x38 ||
					!maximum || maximum->offset != 0x3c || !wrap || wrap->offset < 16) return {};
				char* fields = static_cast<char*>(pov) + axis->offset - 16;
				return {reinterpret_cast<float*>(fields + value->offset), reinterpret_cast<float*>(fields + minimum->offset),
					reinterpret_cast<float*>(fields + maximum->offset), reinterpret_cast<bool*>(fields + wrap->offset)};
			}

			template <typename Action>
			void ForEachFocusPov(void* self, Action action) {
				ForEachVirtualCamera(self, [&](void* camera) {
					int aim = 1;
					void* pov = OutfitCall(camera, "GetCinemachineComponent", {reinterpret_cast<Il2CppObject*>(&aim)});
					if (pov) action(ResolveAxis(pov, "m_HorizontalAxis", 0xc0), ResolveAxis(pov, "m_VerticalAxis", 0x30));
				});
			}

			void WrapAxis(const Axis& axis, float value) {
				*axis.value = WrappedAngle(value);
				*axis.minimum = -180;
				*axis.maximum = 180;
				*axis.wrap = true;
			}

			HOOK_ORIG_TYPE ModernRotate_orig;
			void ModernRotate_hook(void* self, Vector2_t delta, const MethodInfo* method) {
				if (!std::isfinite(delta.x) || !std::isfinite(delta.y)) return;
				std::vector<Axis> axes;
				Axis firstHorizontal{}, firstVertical{};
				ForEachFocusPov(self, [&](Axis horizontal, Axis vertical) {
					if (!firstHorizontal.value && horizontal.value && vertical.value) {
						firstHorizontal = horizontal;
						firstVertical = vertical;
					}
					for (const auto axis : {horizontal, vertical}) {
						if (axis.value) axes.push_back(axis);
					}
				});
				if (!axes.empty()) delta = {WrappedAngle(delta.x), WrappedAngle(delta.y)};
				for (const auto& axis : axes) {
					*axis.minimum = -360;
					*axis.maximum = 360;
				}
				HOOK_CAST_CALL(void, ModernRotate)(self, delta, method);
				for (const auto& axis : axes) WrapAxis(axis, *axis.value);
				if (firstHorizontal.value && (delta.x || delta.y) && !FocusFraming::liveViewClosing) {
					auto& saved = modernControls.saved;
					saved.horizontal = *firstHorizontal.value;
					saved.vertical = *firstVertical.value;
					saved.rotated = true;
				}
			}

			HOOK_ORIG_TYPE ModernApplyZoom_orig;
			void ModernApplyZoom_hook(void*, const MethodInfo*);

			void ScaleVirtualCameras(void* self) {
				const auto found = modernZoom.find(self);
				if (found == modernZoom.end()) return;
				const float extra = found->second.raw - found->second.native;
				if (extra == 0) return;
				ForEachVirtualCamera(self, [&](void* camera) {
					if (float* angle = VirtualCameraFov(camera)) *angle = ExtendedFov(*angle, extra);
				});
			}

			void ModernApplyZoom_hook(void* self, const MethodInfo* method) {
				HOOK_CAST_CALL(void, ModernApplyZoom)(self, method);
				ScaleVirtualCameras(self);
			}

			HOOK_ORIG_TYPE ModernZoom_orig;
			void ModernZoom_hook(void* self, float delta, const MethodInfo* method) {
				if (!std::isfinite(delta)) return;
				float* rate = FloatField(self, "zoomRate");
				if (!rate || !ModernApplyZoom_orig || std::abs(delta) < 0.001f) {
					HOOK_CAST_CALL(void, ModernZoom)(self, delta, method);
					return;
				}
				const auto state = UpdateZoom(modernZoom, self, *rate, delta);
				if (!FocusFraming::liveViewClosing) {
					modernControls.saved.zoom = state.raw;
					modernControls.saved.zoomed = true;
				}
				const float nativeDelta = state.native - *rate;
				if (std::abs(nativeDelta) >= 0.001f) {
					HOOK_CAST_CALL(void, ModernZoom)(self, nativeDelta, method);
				} else {
					*rate = state.native;
					ModernApplyZoom_hook(self, nullptr);
				}
			}

			HOOK_ORIG_TYPE ModernReset_orig;
			void ModernReset_hook(void* self, const MethodInfo* method) {
				modernZoom.erase(self);
				HOOK_CAST_CALL(void, ModernReset)(self, method);
			}

			HOOK_ORIG_TYPE ModernDisable_orig;
			void ModernDisable_hook(void* self, const MethodInfo* method) {
				modernZoom.erase(self);
				if (modernControls.owner == self) modernControls.owner = nullptr;
				HOOK_CAST_CALL(void, ModernDisable)(self, method);
			}

			HOOK_ORIG_TYPE ModernConstraint_orig;
			void ModernConstraint_hook(void* self, const MethodInfo* method) {
				bool reset = false;
				if (ModernReset_orig && ModernApplyZoom_orig && modernControls.StartFrame(self, reset)) {
					const auto& saved = modernControls.saved;
					if (reset) ModernReset_hook(self, nullptr);
					if (saved.zoomed) {
						if (auto* rate = FloatField(self, "zoomRate")) {
							SetFocusZoom(modernZoom, self, *rate, saved.zoom);
							ModernApplyZoom_hook(self, nullptr);
						}
					}
					if (saved.rotated) {
						ForEachFocusPov(self, [&](Axis horizontal, Axis vertical) {
							if (horizontal.value) WrapAxis(horizontal, saved.horizontal);
							if (vertical.value) WrapAxis(vertical, saved.vertical);
						});
					}
				}
				HOOK_CAST_CALL(void, ModernConstraint)(self, method);
			}

			HOOK_ORIG_TYPE ModernUserReset_orig;
			int ModernUserReset_hook(void* self, const MethodInfo* method) {
				const auto handled = HOOK_CAST_CALL(int, ModernUserReset)(self, method);
				if (handled == 2) modernControls.saved = {};
				return handled;
			}
			HOOK_ORIG_TYPE ModernSensorSize_orig;
			void ModernSensorSize_hook(void* self, bool portrait, const MethodInfo* method) {
				HOOK_CAST_CALL(void, ModernSensorSize)(self, portrait, method);
				if (modernZoom.contains(self) && ModernApplyZoom_orig) ModernApplyZoom_hook(self, nullptr);
			}

			constexpr int kInputHandled = 2;

			struct LegacyFrame {
				float extraZoom = 0;
				void* outputCamera = nullptr;
				FocusFraming::CameraMode mode = FocusFraming::CameraMode::Normal;
			};
			thread_local LegacyFrame* legacyFrame = nullptr;

			HOOK_ORIG_TYPE LegacyRotate_orig;
			int LegacyRotate_hook(void* self, Vector2_t delta, const MethodInfo* method) {
				if (!std::isfinite(delta.x) || !std::isfinite(delta.y)) return 1;
				float* horizontal = FloatField(self, "focusRotateHorizontal");
				float* vertical = FloatField(self, "focusRotateVertical");
				const float previousHorizontal = horizontal ? *horizontal : 0;
				const float previousVertical = vertical ? *vertical : 0;
				const int handled = HOOK_CAST_CALL(int, LegacyRotate)(self, delta, method);
				if (handled == kInputHandled && horizontal && vertical) {
					*horizontal = WrappedAngle(previousHorizontal + delta.x);
					*vertical = WrappedAngle(previousVertical - delta.y);
					if ((delta.x || delta.y) && !FocusFraming::liveViewClosing) {
						auto& saved = legacyControls.saved;
						saved.horizontal = *horizontal;
						saved.vertical = *vertical;
						saved.rotated = true;
					}
				}
				return handled;
			}

			HOOK_ORIG_TYPE LegacyKeyboardRotate_orig;
			int LegacyKeyboardRotate_hook(void* self, const MethodInfo* method) {
				if (!LegacyRotate_orig) return HOOK_CAST_CALL(int, LegacyKeyboardRotate)(self, method);
				static const auto* key = il2cpp_symbols_logged::get_method("UnityEngine.InputLegacyModule.dll", "UnityEngine", "Input", "GetKeyInt", 1);
				static const auto* elapsed = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Time", "get_deltaTime", 0);
				if (!key || !elapsed || !key->methodPointer || !elapsed->methodPointer)
					return HOOK_CAST_CALL(int, LegacyKeyboardRotate)(self, method);
				const auto held = [&](int code) { return reinterpret_cast<bool(*)(int, const MethodInfo*)>(key->methodPointer)(code, key); };
				const float x = held('a') ? 1.0f : held('d') ? -1.0f : 0.0f;
				const float y = held('w') ? -1.0f : held('s') ? 1.0f : 0.0f;
				if (x == 0 && y == 0) return 0;
				const float dt = reinterpret_cast<float(*)(const MethodInfo*)>(elapsed->methodPointer)(elapsed);
				const float scale = (30.0f * dt) / std::hypot(x, y);
				return LegacyRotate_hook(self, {x * scale, y * scale}, nullptr);
			}

			HOOK_ORIG_TYPE LegacyZoom_orig;
			int LegacyZoom_hook(void* self, float delta, const MethodInfo* method) {
				if (!std::isfinite(delta)) return 1;
				float* rate = FloatField(self, "focusZoomRate");
				const float native = rate ? *rate : 0;
				const int handled = HOOK_CAST_CALL(int, LegacyZoom)(self, delta, method);
				if (handled == kInputHandled && rate) {
					const auto state = UpdateZoom(legacyZoom, self, native, delta);
					*rate = state.native;
					if (delta && !FocusFraming::liveViewClosing) {
						legacyControls.saved.zoom = state.raw;
						legacyControls.saved.zoomed = true;
					}
				}
				return handled;
			}

			HOOK_ORIG_TYPE LegacyReset_orig;
			int LegacyReset_hook(void* self, const MethodInfo* method) {
				const int handled = HOOK_CAST_CALL(int, LegacyReset)(self, method);
				if (handled == kInputHandled) {
					legacyZoom.erase(self);
					legacyControls.saved = {};
				}
				return handled;
			}

			HOOK_ORIG_TYPE LegacyKeyboardReset_orig;
			int LegacyKeyboardReset_hook(void* self, const MethodInfo* method) {
				const int handled = HOOK_CAST_CALL(int, LegacyKeyboardReset)(self, method);
				if (handled == kInputHandled) {
					legacyZoom.erase(self);
					legacyControls.saved = {};
				}
				return handled;
			}

			HOOK_ORIG_TYPE LegacyDestroy_orig;
			void LegacyDestroy_hook(void* self, const MethodInfo* method) {
				legacyZoom.erase(self);
				if (legacyControls.owner == self) legacyControls.owner = nullptr;
				FocusFraming::RestoreLegacy(self);
				HOOK_CAST_CALL(void, LegacyDestroy)(self, method);
			}

			HOOK_ORIG_TYPE LegacyApply_orig;
			void LegacyApply_hook(void* self, float time, const MethodInfo* method) {
				FocusFraming::ForceRandomAutoLegacyCamera(self);
				FocusFraming::RestoreLegacy(self);
				bool reset = false;
				if (RunwayDump::ReadInt(self, "Mode") == static_cast<int>(FocusFraming::CameraMode::Focus) &&
					legacyControls.StartFrame(self, reset)) {
					if (reset && LegacyReset_orig) LegacyReset_hook(self, nullptr);
					const auto& saved = legacyControls.saved;
					if (saved.rotated) {
						if (auto* horizontal = FloatField(self, "focusRotateHorizontal")) *horizontal = saved.horizontal;
						if (auto* vertical = FloatField(self, "focusRotateVertical")) *vertical = saved.vertical;
					}
					if (saved.zoomed)
						if (auto* rate = FloatField(self, "focusZoomRate")) SetFocusZoom(legacyZoom, self, *rate, saved.zoom);
				}
				LegacyFrame frame;
				struct RestoreFrame { LegacyFrame* previous; ~RestoreFrame() { legacyFrame = previous; } } restore{
					std::exchange(legacyFrame, &frame)};
				const auto found = legacyZoom.find(self);
				if (found != legacyZoom.end()) {
					float* rate = FloatField(self, "focusZoomRate");
					if (rate && *rate == found->second.native) frame.extraZoom = found->second.raw - found->second.native;
				}
				HOOK_CAST_CALL(void, LegacyApply)(self, time, method);
				FocusFraming::ApplyLegacy(frame.outputCamera, self, frame.mode);
			}

			HOOK_ORIG_TYPE LegacyApplyPattern_orig;
			void LegacyApplyPattern_hook(void* self, void* camera, float time, float zoom, const MethodInfo* method) {
				HOOK_CAST_CALL(void, LegacyApplyPattern)(self, camera, time, zoom, method);
				if (!legacyFrame || !camera) return;
				legacyFrame->outputCamera = camera;
				legacyFrame->mode = static_cast<FocusFraming::CameraMode>(RunwayDump::ReadInt(self, "Mode"));
				if (legacyFrame->mode != FocusFraming::CameraMode::Focus) return;
				if (legacyFrame->extraZoom == 0 || g_enable_free_camera) return;
				static const auto* get = il2cpp_class_get_method_from_name(KlassOf(camera), "get_fieldOfView", 0);
				static const auto* set = il2cpp_class_get_method_from_name(KlassOf(camera), "set_fieldOfView", 1);
				if (!get || !set || !get->methodPointer || !set->methodPointer) return;
				const float old = reinterpret_cast<float(*)(void*, const MethodInfo*)>(get->methodPointer)(camera, get);
				reinterpret_cast<void(*)(void*, float, const MethodInfo*)>(set->methodPointer)(camera, ExtendedFov(old, legacyFrame->extraZoom), set);
			}

			void Install() {
				auto hook = [](const char* ns, const char* klass, const char* member, int count, void* replacement,
					HOOK_ORIG_TYPE& original) {
					void* target = ViewDiag::find_method_anywhere(ns, klass, member, count);
					const auto name = std::format("{}.{}", klass, member);
					if (target && HookAt(name.c_str(), target, replacement, original))
						Log(std::format("[focus-camera] installed {}", name));
				};
				constexpr const char* modern = "PRISM.Interactions.MV";
				constexpr const char* focus = "MvSceneFocusCamera";
				hook(modern, focus, "Rotate", 1, (void*)ModernRotate_hook, ModernRotate_orig);
				hook(modern, focus, "ApplyZoom", 0, (void*)ModernApplyZoom_hook, ModernApplyZoom_orig);
				hook(modern, focus, "Zoom", 1, (void*)ModernZoom_hook, ModernZoom_orig);
				hook(modern, focus, "Reset", 0, (void*)ModernReset_hook, ModernReset_orig);
				hook(modern, focus, "OnDisable", 0, (void*)ModernDisable_hook, ModernDisable_orig);
				hook(modern, focus, "_applyConstraint", 0, (void*)ModernConstraint_hook, ModernConstraint_orig);
				hook(modern, "MvSceneCamerawork", "ResetZoomAndRotate", 0, (void*)ModernUserReset_hook, ModernUserReset_orig);
				hook(modern, focus, "UpdateSensorSize", 1, (void*)ModernSensorSize_hook, ModernSensorSize_orig);
				constexpr const char* legacy = "CameraworkManager";
				hook("", legacy, "RotateCamera", 1, (void*)LegacyRotate_hook, LegacyRotate_orig);
				hook("", legacy, "ApplyRotateFromKeyboard", 0, (void*)LegacyKeyboardRotate_hook, LegacyKeyboardRotate_orig);
				hook("", legacy, "ZoomCamera", 1, (void*)LegacyZoom_hook, LegacyZoom_orig);
				hook("", legacy, "ResetZoomAndRotate", 0, (void*)LegacyReset_hook, LegacyReset_orig);
				hook("", legacy, "ApplyResetFromKeyboard", 0, (void*)LegacyKeyboardReset_hook, LegacyKeyboardReset_orig);
				hook("", legacy, "OnDestroy", 0, (void*)LegacyDestroy_hook, LegacyDestroy_orig);
				hook("", legacy, "ApplyCamera", 1, (void*)LegacyApply_hook, LegacyApply_orig);
				hook("PRISM.Legacy", "CameraPatternControllerSet", "ApplyCamera", 3,
					(void*)LegacyApplyPattern_hook, LegacyApplyPattern_orig);
			}
		}

		bool HasLiveCutSceneCostume(int sceneId, int costumeId) {
			const auto rows = OutfitList(CenterCutSceneTableRows(TryMasterData(), "LiveCutSceneCostumes"));
			for (int i = 0; i < rows.count; ++i) {
				void* row = il2cpp_symbols::array_get_value(rows.data, i);
				if (row && RunwayDump::ReadInt(row, "<MstLiveCutSceneId>k__BackingField") == sceneId &&
					RunwayDump::ReadInt(row, "<MstCostumeId>k__BackingField") == costumeId) return true;
			}
			return false;
		}

		bool NightParadiseHasSwitchableHair(void* idol) {
			const int actor = RunwayDump::ReadInt(idol, "charaId");
			const int hairId = RunwayDump::ReadInt(idol, "hairId");
			if (actor <= 0 || hairId <= 0) return false;
			void* master = TryMasterData();
			const auto rows = OutfitList(CenterCutSceneTableRows(master, "LiveCutSceneCostumes"));
			std::unordered_set<int> originalCostumes;
			for (int i = 0; i < rows.count; ++i) {
				void* row = il2cpp_symbols::array_get_value(rows.data, i);
				if (row && RunwayDump::ReadInt(row, "<MstLiveCutSceneId>k__BackingField") == 10)
					originalCostumes.insert(RunwayDump::ReadInt(row, "<MstCostumeId>k__BackingField"));
			}
			const auto sets = OutfitList(CenterCutSceneTableRows(master, "CostumeSets"));
			for (int i = 0; i < sets.count; ++i) {
				void* set = il2cpp_symbols::array_get_value(sets.data, i);
				if (!set || !originalCostumes.contains(RunwayDump::ReadInt(set, "<MstCostumeId>k__BackingField"))) continue;
				void* hair = RunwayDump::ReadPtr(set, "<Hairstyle>k__BackingField");
				if (hair && RunwayDump::ReadInt(hair, "<MstCharacterInfoId>k__BackingField") == actor &&
					RunwayDump::ReadInt(hair, "<HairResourceIdForClient>k__BackingField") == hairId) return true;
			}
			return false;
		}

		struct CostumeSwitch {
			const char* name;
			int removed;
		};

		constexpr CostumeSwitch kSwimsuitSwitches[] = {
			{"Swimsuit", 2},
			{"NightP_RashGuard", 1},
			{"Utakat_Paleo", 1},
		};

		// Resource IDs from the swimsuit prefabs with actual SwitchModel removal states.
		bool CompatibleRunwaySwimsuit(int resourceId) {
			if (DrySwimsuitModelId(resourceId)) return true;
			if ((resourceId >= 343 && resourceId <= 370) ||
				(resourceId >= 979 && resourceId <= 999) ||
				(resourceId >= 2000 && resourceId <= 2006)) return true;
			constexpr int otherRashguards[] = {2083, 2085, 2087, 2089, 2091, 2093, 2095, 2097, 2099, 2101};
			return std::find(std::begin(otherRashguards), std::end(otherRashguards), resourceId) != std::end(otherRashguards);
		}

		const CostumeSwitch* RemovableSwimsuitSwitch(std::string_view name) {
			for (const auto& entry : kSwimsuitSwitches)
				if (entry.name == name) return &entry;
			return nullptr;
		}

		struct SwimsuitSwitchRequest {
			int state = 0;
			void* id = nullptr;
		};

		SwimsuitSwitchRequest ResolveSwimsuitSwitch(void* character, int state, void* id) {
			if (!character || !id) return {};
			const auto* cue = RemovableSwimsuitSwitch(Il2CppStrOf(id));
			if (!cue || (state != 0 && state != cue->removed)) return {};
			const auto models = OutfitList(RunwayDump::ReadPtr(character, "switchModels"));
			SwimsuitSwitchRequest alternate;
			for (int i = 0; i < models.count; ++i) {
				void* model = il2cpp_symbols::array_get_value(models.data, i);
				void* modelId = model ? RunwayDump::ReadPtr(model, "switchID") : nullptr;
				const auto* sw = modelId ? RemovableSwimsuitSwitch(Il2CppStrOf(modelId)) : nullptr;
				if (!sw || OutfitList(RunwayDump::ReadPtr(model, "switchUnitData")).count <= sw->removed) continue;
				if (sw == cue) return {}; // Compatible with the original cue.
				if (!alternate.id) alternate = {state == 0 ? 0 : sw->removed, modelId};
			}
			return alternate;
		}

		HOOK_ORIG_TYPE RunwayUnitIdol_HasCutScene_orig;
		bool RunwayUnitIdol_HasCutScene_hook(void* self, void* scene, bool withMotionCondition, void* method) {
			if (HOOK_CAST_CALL(bool, RunwayUnitIdol_HasCutScene)(self, scene, withMotionCondition, method)) return true;
			try {
				if (!self || !scene ||
					RunwayDump::ReadInt(scene, "<Id>k__BackingField") != 3 ||
					Il2CppStrOf(RunwayDump::ReadPtr(scene, "<SceneName>k__BackingField")) != "900_DressO_Summer") return false;
				if (withMotionCondition) {
					void* walking = RunwayDump::ReadPtr(self, "<Walking>k__BackingField");
					void* pose = RunwayDump::ReadPtr(self, "<Pose>k__BackingField");
					if ((!walking || RunwayDump::ReadInt(walking, "<Id>k__BackingField") != 7) &&
						(!pose || RunwayDump::ReadInt(pose, "<Id>k__BackingField") != 7)) return false;
				}
				void* outfit = RunwayDump::ReadPtr(self, "<CostumeSet>k__BackingField");
				void* costume = OutfitCall(outfit, "get_Costume");
				const int id = OutfitNumber(costume, "get_MstCostumeId");
				const int resource = OutfitNumber(costume, "get_ResourceId");
				return (id > 0 && HasLiveCutSceneCostume(35, id)) || CompatibleRunwaySwimsuit(resource);
			} catch (...) { return false; }
		}

		constexpr const char* kCenterCutSceneCostumeList = "center-cutscene-costumes.txt";
		bool g_centerCostumePredicateInstalled = false;
		bool g_nightParadiseAlternateFilterInstalled = false;

		bool CenterCutSceneSong(int song) {
			return song == 118 || song == 148 || song == 167 || song == 210;
		}

		void* CenterCutSceneTableRows(void* master, const char* name) {
			void* table = master ? RunwayDump::ReadPtr(master, name) : nullptr;
			return table ? RunwayDump::ReadPtr(table, "data") : nullptr;
		}

		std::string CenterCutSceneTrimName(std::string_view name) {
			constexpr std::string_view wideSpace = "\xe3\x80\x80";
			while (!name.empty() && (name.starts_with(wideSpace) || name.front() == ' ' || name.front() == '\t'))
				name.remove_prefix(name.starts_with(wideSpace) ? wideSpace.size() : 1);
			while (!name.empty() && (name.ends_with(wideSpace) || name.back() == ' ' || name.back() == '\t' || name.back() == '\r'))
				name.remove_suffix(name.ends_with(wideSpace) ? wideSpace.size() : 1);
			return std::string(name);
		}

		std::string CenterCutSceneNameKey(std::string_view name) {
			std::string key;
			key.reserve(name.size());
			while (!name.empty()) {
				if (name.starts_with("\xc2\xa0")) name.remove_prefix(2);
				else if (name.starts_with("\xe3\x80\x80")) name.remove_prefix(3);
				else {
					const char c = name.front();
					name.remove_prefix(1);
					if (c != ' ' && c != '\t') key.push_back(c);
				}
			}
			return key;
		}

		void* CenterCutSceneTextManager() {
			auto mi = il2cpp_symbols_logged::get_method("PRISM.Legacy.dll", "ENTERPRISE.Localization",
				"LocalizationManager", "get_Instance", 0);
			return mi ? mi->Invoke<Il2CppObject*>(nullptr, {}) : nullptr;
		}

		std::string CenterCutSceneText(void* manager, Il2CppString* category, int id) {
			if (!manager || !category || id <= 0 || !HOOK_GET_ORIG(LocalizationManager_GetTextOrNull)) return {};
			if (const int dry = DrySwimsuitCostumeId(id)) id = dry;
			auto* text = HOOK_CAST_CALL(Il2CppString*, LocalizationManager_GetTextOrNull)(manager, category, id);
			return text ? CenterCutSceneTrimName(text->ToUtf8String()) : std::string{};
		}

		std::string CenterCutSceneCostumeName(void* manager, void* costume) {
			auto klass = costume ? KlassOf(costume) : nullptr;
			auto getter = klass ? il2cpp_class_get_method_from_name(klass, "get_Name", 0) : nullptr;
			void* key = getter ? getter->Invoke<Il2CppObject*>((Il2CppObject*)costume, {}) : nullptr;
			auto* category = key ? (Il2CppString*)RunwayDump::ReadPtr(key, "<Category>k__BackingField") : nullptr;
			return key ? CenterCutSceneText(manager, category, RunwayDump::ReadInt(key, "<Id>k__BackingField")) : std::string{};
		}

		bool CenterCutSceneHasTag(void* costume, const std::unordered_set<int>& swimTags) {
			void* tags = RunwayDump::ReadPtr(costume, "<TagIdList>k__BackingField");
			const char* type = tags ? RunwayDump::ClassNameOf(tags) : nullptr;
			if (!type) return false;
			int count = 0;
			if (strcmp(type, "Int32[]") == 0) count = RunwayDump::ArrayLength(tags);
			else if (strcmp(type, "List`1") == 0) {
				count = RunwayDump::ReadInt(tags, "_size");
				tags = RunwayDump::ReadPtr(tags, "_items");
				const char* itemType = tags ? RunwayDump::ClassNameOf(tags) : nullptr;
				if (!itemType || strcmp(itemType, "Int32[]") != 0 || RunwayDump::ArrayLength(tags) < count) return false;
			}
			for (int i = 0; i < count; ++i) {
				if (swimTags.contains(*reinterpret_cast<const int*>(il2cpp_array_addr_with_size(tags, sizeof(int), i)))) return true;
			}
			return false;
		}

		void SeedCenterCutSceneCostumeList(void* master) {
			if (std::filesystem::exists(kCenterCutSceneCostumeList)) return;
			void* tags = CenterCutSceneTableRows(master, "CostumeTags");
			void* costumes = CenterCutSceneTableRows(master, "Costumes");
			if (!tags || !costumes) return;
			void* manager = CenterCutSceneTextManager();
			if (!manager) return;
			std::unordered_set<int> swimTags;
			for (int i = 0, count = RunwayDump::ArrayLength(tags); i < count; ++i) {
				void* row = il2cpp_symbols::array_get_value(tags, i);
				if (row && Il2CppStrOf(RunwayDump::ReadPtr(row, "<Name>k__BackingField")) == "\xe6\xb0\xb4\xe7\x9d\x80") {
					const int id = RunwayDump::ReadInt(row, "<Id>k__BackingField");
					if (id > 0) swimTags.insert(id);
				}
			}
			if (swimTags.empty()) {
				Log("[center-cutscene] swimsuit tag unavailable");
				return;
			}
			std::set<std::string> names;
			int taggedCount = 0;
			for (int i = 0, count = RunwayDump::ArrayLength(costumes); i < count; ++i) {
				void* row = il2cpp_symbols::array_get_value(costumes, i);
				if (!row || !CenterCutSceneHasTag(row, swimTags)) continue;
				++taggedCount;
				const int id = RunwayDump::ReadInt(row, "<Id>k__BackingField");
				auto name = CenterCutSceneCostumeName(manager, row);
				if (name.empty()) name = CenterCutSceneText(manager, il2cpp_string_new("mlCostumeSet_Name"), id);
				if (name.empty()) {
					Log(std::format("[center-cutscene] no display name for tagged costume {}", id));
					return; // Retry once the costume text data is available.
				}
				names.insert(std::move(name));
			}
			if (names.empty()) {
				Log("[center-cutscene] no costumes use the swimsuit tag");
				return;
			}
			const auto temp = std::filesystem::path(kCenterCutSceneCostumeList).concat(".tmp");
			std::ofstream file(temp, std::ios::binary | std::ios::trunc);
			if (!file) return;
			file << "\xef\xbb\xbf" << "# One in-game costume name per line. Lines starting with # are ignored.\r\n";
			for (const auto& name : names) file << name << "\r\n";
			file.close();
			if (!file) return;
			std::error_code ec;
			std::filesystem::rename(temp, kCenterCutSceneCostumeList, ec);
			if (!ec) Log(std::format("[center-cutscene] seeded swimTags={} costumes={} distinctNames={}", swimTags.size(), taggedCount, names.size()));
			else std::filesystem::remove(temp, ec);
		}

		bool CenterCutSceneCostumeRegistered(void* costume) {
			if (!costume) return false;
			std::ifstream file(kCenterCutSceneCostumeList, std::ios::binary);
			if (!file) return false;
			const int id = RunwayDump::ReadInt(costume, "<Id>k__BackingField");
			void* manager = CenterCutSceneTextManager();
			if (!manager) return false;
			const auto costumeName = CenterCutSceneNameKey(CenterCutSceneCostumeName(manager, costume));
			const auto setName = CenterCutSceneNameKey(CenterCutSceneText(manager, il2cpp_string_new("mlCostumeSet_Name"), id));
			if (costumeName.empty() && setName.empty()) return false;
			for (std::string line; std::getline(file, line);) {
				if (line.starts_with("\xef\xbb\xbf")) line.erase(0, 3);
				const auto name = CenterCutSceneTrimName(line);
				if (name.empty() || name.front() == '#') continue;
				const auto key = CenterCutSceneNameKey(name);
				if (!key.empty() && (key == costumeName || key == setName)) return true;
			}
			return false;
		}

		struct RegisteredCenter {
			int actor = 0;
			int costumeId = 0;
			bool nativeNightParadiseCoat = false;
		};

		const std::unordered_set<int>& NightParadiseOriginalCoats() {
			static void* cachedRows = nullptr;
			static std::unordered_set<int> costumeIds;
			void* rows = CenterCutSceneTableRows(TryMasterData(), "LiveCutSceneCostumes");
			if (rows == cachedRows) return costumeIds;
			costumeIds.clear();
			cachedRows = rows;
			const int count = rows ? RunwayDump::ArrayLength(rows) : 0;
			for (int i = 0; i < count; ++i) {
				void* row = il2cpp_symbols::array_get_value(rows, i);
				if (!row || RunwayDump::ReadInt(row, "<MstLiveCutSceneId>k__BackingField") != 14) continue;
				const int id = RunwayDump::ReadInt(row, "<MstCostumeId>k__BackingField");
				if (id > 0) costumeIds.insert(id);
			}
			return costumeIds;
		}

		void* SelectedCenter(void* selection) {
			const auto idols = OutfitList(RunwayDump::ReadPtr(selection, "idols"));
			return idols.count > 0 ? il2cpp_symbols::array_get_value(idols.data, 0) : nullptr;
		}

		RegisteredCenter CenterCutSceneEligibleIdol(void* center, int song, bool anyCostume) {
			if (!center) return {};
			const int actor = RunwayDump::ReadInt(center, "charaId");
			void* costume = RunwayDump::ReadPtr(center, "<MstCostume>k__BackingField");
			// The native close-ups have character variants for the 28 PRISM idols.
			if (actor < 1 || actor > 28 || !costume) return {};
			const int id = RunwayDump::ReadInt(costume, "<Id>k__BackingField");
			const bool originalCoat = song == 167 && NightParadiseOriginalCoats().contains(id);
			if (!anyCostume && !originalCoat && !CenterCutSceneCostumeRegistered(costume)) return {};
			return { actor, id, originalCoat };
		}

		bool CenterCutSceneAllowsCostumeList(int song, void* scene, bool anyCostume) {
			if (!scene || RunwayDump::ReadInt(scene, "<MstSongId>k__BackingField") != song ||
				RunwayDump::ReadInt(scene, "<ConditionType>k__BackingField") != 1) return false;
			const auto name = Il2CppStrOf(RunwayDump::ReadPtr(scene, "<CutSceneName>k__BackingField"));
			if (name.empty()) return false;
			switch (song) {
			case 118: case 148: return name == "Middle_UCS_01";
			case 167:
				// UCS_03_1 to UCS_04_1 share the same native centre-costume rule.
				return name == "Middle_UCS_01" || (g_nightParadiseAlternateFilterInstalled &&
					(name == "Middle_UCS_03_1" || name == "Middle_UCS_03_2" ||
					 name == "Middle_UCS_03_3" || name == "Middle_UCS_04_1"));
			case 210: return name == "Middle_UCS_03";
			default: return anyCostume;
			}
		}

		bool CenterCutSceneHasActorAsset(int scene, int actor) {
			// The character-suffixed prefabs use their own face, motion and voice data.
			switch (scene) {
			case 18: return actor == 10 || actor == 15 || actor == 24 || actor == 27;
			case 20: return actor == 8 || actor == 20;
			// The four Borderless Nonstress files are numbered by unit position.
			case 23: return actor == 3 || actor == 4 || actor == 9 || actor == 23;
			case 27: return actor == 1 || actor == 28;
			case 28: return actor == 2 || actor == 6 || actor == 13 || actor == 16 || actor == 19;
			case 38: return actor >= 14 && actor <= 16;
			case 39: return actor >= 1 && actor <= 3;
			default: return true;
			}
		}

		HOOK_ORIG_TYPE LiveCutSceneSelector_GetCenterCharacterIdIfMatched_orig;
		uint64_t LiveCutSceneSelector_GetCenterCharacterIdIfMatched_hook(void* self, void* method) {
			const auto original = HOOK_CAST_CALL(uint64_t, LiveCutSceneSelector_GetCenterCharacterIdIfMatched)(self, method);
			if (!self) return original;
			try {
				void* branch = RunwayDump::ReadPtr(self, "CS$<>8__locals2");
				void* selection = branch ? RunwayDump::ReadPtr(branch, "CS$<>8__locals1") : nullptr;
				if (!selection || !LipReadBool(selection, "isMv")) return original;
				const int song = RunwayDump::ReadInt(selection, "songId");
				void* scene = RunwayDump::ReadPtr(branch, "cutScene");
				if (!scene) return original;
				const int sceneId = RunwayDump::ReadInt(scene, "<Id>k__BackingField");
				void* idol = SelectedCenter(selection);
				const int actor = idol ? RunwayDump::ReadInt(idol, "charaId") : 0;
				if (actor > 28) return 0;
				if (actor <= 0) return original;

				if (song == 167 && sceneId == 10)
					return NightParadiseHasSwitchableHair(idol) ? (uint64_t(static_cast<uint32_t>(actor)) << 32) | 1 : 0;

				const bool anyCostume = MvCenterCloseupsAnyCostume();
				if (!CenterCutSceneAllowsCostumeList(song, scene, anyCostume)) return original;
				if (!CenterCutSceneHasActorAsset(sceneId, actor)) return original;
				const auto center = CenterCutSceneEligibleIdol(idol, song, anyCostume || (original & 0xff));
				if (!center.actor) return original;
				if (song == 167 && sceneId == 14 && g_lastMvSongId == 167) {
					g_nightParadiseHideCoatProp = !NightParadiseOriginalCoats().empty() && !center.nativeNightParadiseCoat;
					Log(std::format("[night-paradise-coat] actor={} costume={} originalCoat={} hide={}",
						center.actor, center.costumeId, center.nativeNightParadiseCoat ? 1 : 0, g_nightParadiseHideCoatProp ? 1 : 0));
				}
				if (original & 0xff) return original;
				Log(std::format("[center-cutscene] song={} scene={} actor={} costume={}", song,
					sceneId, center.actor, center.costumeId));
				// The IL2CPP x64 Nullable<int> holds hasValue at byte 0 and value at byte 4.
				return (uint64_t(static_cast<uint32_t>(center.actor)) << 32) | 1;
			} catch (...) { return original; }
		}

		HOOK_ORIG_TYPE LiveCutSceneSelector_IsBranchCandidate_orig;
		bool LiveCutSceneSelector_IsBranchCandidate_hook(void* selection, void* scene, void* method) {
			const bool original = HOOK_CAST_CALL(bool, LiveCutSceneSelector_IsBranchCandidate)(selection, scene, method);
			if (!original || !g_centerCostumePredicateInstalled || !selection || !scene) return original;
			try {
				const int song = RunwayDump::ReadInt(selection, "songId");
				if (!LipReadBool(selection, "isMv") ||
					RunwayDump::ReadInt(scene, "<MstSongId>k__BackingField") != song ||
					RunwayDump::ReadInt(scene, "<ConditionType>k__BackingField") != 3) return original;
				const int id = RunwayDump::ReadInt(scene, "<Id>k__BackingField");
				const bool anyCostume = MvCenterCloseupsAnyCostume();
				// The alternate shots in these two songs overlap the center shots.
				if ((song == 167 && id == 15) || (song == 181 && id == 22 && anyCostume)) {
					const auto center = CenterCutSceneEligibleIdol(SelectedCenter(selection), song, anyCostume);
					if (center.actor && (song == 167 || CenterCutSceneHasActorAsset(23, center.actor)))
						return false;
				}
			} catch (...) {}
			return original;
		}

		void NightParadiseApplyCoatProp(void* cutScene) {
			if (g_lastMvSongId != 167 || !g_centerCostumePredicateInstalled || !cutScene) return;
			auto* scene = reflection::Component_get_gameObject((Il2CppObject*)cutScene);
			auto* root = scene ? reflection::GameObject_get_transform(scene) : nullptr;
			if (!root) return;
			static auto* find = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "Transform", "Find", 1);
			static auto* setActive = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "GameObject", "SetActive", 1);
			static auto* getActive = il2cpp_symbols_logged::get_method("UnityEngine.CoreModule.dll", "UnityEngine", "GameObject", "get_activeSelf", 0);
			if (!find || !setActive || !getActive) return;
			auto* dress = find->Invoke<Il2CppObject*>(root, { (Il2CppObject*)il2cpp_string_new("ForMV/Dress") });
			if (!dress || !find->Invoke<Il2CppObject*>(dress, { (Il2CppObject*)il2cpp_string_new("offset/167_NightP_SimDress/coat_BS_b2") })) return;
			auto* prop = reflection::Component_get_gameObject(dress);
			if (!prop) return;
			bool visible = !g_nightParadiseHideCoatProp;
			setActive->Invoke(prop, { reinterpret_cast<Il2CppObject*>(&visible) });
			auto* actual = getActive->Invoke(prop, {});
			Log(std::format("[night-paradise-coat] UCS_04_A prop active={} expected={}",
				actual ? (actual->unbox_value<bool>() ? 1 : 0) : -1, visible ? 1 : 0));
		}

		HOOK_ORIG_TYPE CutScene_OnEnable_orig;
		void CutScene_OnEnable_hook(void* _this, void* mtd) {
			if (g_lipCsEnable) try {
				if (g_csActive < 8) ++g_csActive;
				if (g_lipStateLogs++ < 500) {
					Log(std::format("[v73] CutScene.OnEnable {}", CutSceneInfo(_this)));
					Log(std::format("[v76] CutScene.OnEnable data {}", CutSceneDataInfo(_this)));
				}
				CutSceneForceLip(_this);
				CutSceneDataForceSolo(_this);
			}
			catch (...) {}
			HOOK_CAST_CALL(void, CutScene_OnEnable)(_this, mtd);
			try { NightParadiseApplyCoatProp(_this); } catch (...) { Log("[night-paradise-coat] prop update failed"); }
			if (g_lipCsEnable) Log("[v74] < CutScene.OnEnable done");
		}

		HOOK_ORIG_TYPE CutScene_OnDisable_orig;
		void CutScene_OnDisable_hook(void* _this, void* mtd) {
			try { if (g_csActive > 0) --g_csActive; } catch (...) {}
			HOOK_CAST_CALL(void, CutScene_OnDisable)(_this, mtd);
		}

		HOOK_ORIG_TYPE CutScene_ResetLipSync_orig;
		void CutScene_ResetLipSync_hook(void* _this, void* mtd) {
			try {
				if (g_lipStateLogs++ < 500)
					Log(std::format("[v73] CutScene.ResetLipSync {}", CutSceneInfo(_this)));
				CutSceneForceLip(_this);
			}
			catch (...) {}
			HOOK_CAST_CALL(void, CutScene_ResetLipSync)(_this, mtd);
			Log("[v74] < CutScene.ResetLipSync done");
		}

		HOOK_ORIG_TYPE CutScene_SetLipSync_orig;
		void CutScene_SetLipSync_hook(void* _this, int mode, int soloIndex, void* name, float startTime, void* mtd) {
			if (g_lastSoloVocalMode != 2) return HOOK_CAST_CALL(void, CutScene_SetLipSync)(_this, mode, soloIndex, name, startTime, mtd);
			void* useName = name;
			Log(std::format("[v74] > CutScene.SetLipSync enter this={} nameRaw={}",
				ViewDiag::ptr_str(_this), ViewDiag::ptr_str(name)));
			try {
				const std::string nm = LipStrOf(name);
				if (g_lipStateLogs++ < 500) {
					Log(std::format("[v73] CutScene.SetLipSync mode={} soloIndex={} name=\"{}\" startTime={:.3f} {}",
						mode, soloIndex, nm, startTime, CutSceneInfo(_this)));
				}
				CutSceneForceLip(_this);
				CutSceneDataForceSolo(_this);
				if (g_lipMode == "on" && nm.empty()) {
					// [v77] the cut scene has no name of its own (data shared="" solo=""),
					// but the MV already loaded one table per character.  soloIndex is a
					// slot in the sorted on-stage lineup, so map it back to the character
					// and reuse that character's own table - the game's own data.
					int cid = -1;
					std::string good;
					{
						std::lock_guard<std::mutex> lock(g_lipMutex);
						if (soloIndex >= 0 && soloIndex < (int)g_lastPostIds.size())
							cid = g_lastPostIds[soloIndex];
						if (cid > 0) {
							auto it = g_lipNameBySongChara.find(LipKey(cid));
							if (it != g_lipNameBySongChara.end()) good = it->second;
						}
					}
					if (good.empty()) good = CutSceneDataName(_this);
					if (good.empty()) {
						std::lock_guard<std::mutex> lock(g_lipMutex);
						auto it = g_lipGoodNameBySong.find(g_lastSongId);
						if (it != g_lipGoodNameBySong.end()) good = it->second;
					}
					if (!good.empty()) {
						useName = il2cpp_string_new(good.c_str());
						Log(std::format("[v77] CutScene.SetLipSync name <- \"{}\" (soloIndex={} chara={})",
							good, soloIndex, cid));
					}
					else {
						Log(std::format("[v77] CutScene.SetLipSync no name (soloIndex={} chara={} lineup={})",
							soloIndex, cid, (int)g_lastPostIds.size()));
					}
				}
			}
			catch (...) { useName = name; }
			Log(std::format("[v74] > CutScene.SetLipSync calling orig name={}", ViewDiag::ptr_str(useName)));
			HOOK_CAST_CALL(void, CutScene_SetLipSync)(_this, mode, soloIndex, useName, startTime, mtd);
			// [v79] the cut scene only ever lip-syncs its centre character.  Find the
			// character that actually sings and give it the same cut-scene table, so
			// the mouth that moves belongs to the voice that is heard.
			if (g_lipMode == "on") {
				try {
					const int singer = LipSingerChara();
					std::string chars;
					(void)CsCharacterFor(_this, -999, &chars);   // dump slots only
					try { CsRememberCharacters(_this); } catch (...) {}
					void* ch = CsCharacterAt(_this, soloIndex);
					if (!ch) ch = CsCharacterFor(_this, singer, nullptr);
					if (!chars.empty() && g_lipStateLogs < 500)
						Log(std::format("[v80] cut-scene characters [{}] singer={} slot={}", chars, singer, soloIndex));
					std::string csName = CsDataLipNameFor(_this, singer, g_lipStateLogs < 400);
					if (csName.empty()) csName = CutSceneDataName(_this);
					if (ch && !csName.empty()) {
						HOOK_CAST_CALL(void, Character_SetupLipName)(ch, il2cpp_string_new(csName.c_str()), 0.0f, 0.0f, g_setupLipStringMi);
						Log(std::format("[v80] singer SetupLip \"{}\" -> slot={} (chara={})", csName, soloIndex, singer));
						Log(std::format("[v80] slot {} controller {}", soloIndex, LipControllerState(LipControllerOf(ch))));
					}
					else if (!ch) {
						Log(std::format("[v80] cut-scene slot {} missing (count={})", soloIndex, (int)chars.size()));
					}
				}
				catch (...) {}
			}
			Log("[v74] < CutScene.SetLipSync done");
		}


		// Read-only diagnostics for the game's own swimsuit component switches.
		// Observe native calls; do not modify selected models or timeline data.
		int g_swDiagLines = 0;
		std::unordered_map<void*, int> g_swLastRequest;
		std::unordered_map<void*, int> g_swLastApplied;
		void ResetSwitchDiagnostics() { g_swDiagLines = 0; g_swLastRequest.clear(); g_swLastApplied.clear(); }
		void SwitchDiagList(void* character, const char* phase) {
			if (!character || g_lastMvSongId != 118 || g_swDiagLines >= 350) return;
			void* list = RunwayDump::ReadPtr(character, "switchModels");
			const char* klass = list ? RunwayDump::ClassNameOf(list) : nullptr;
			void* array = nullptr; int count = 0;
			if (klass && strstr(klass, "List`1")) {
				array = RunwayDump::ReadPtr(list, "_items");
				count = RunwayDump::ReadInt(list, "_size");
			} else if (klass && strstr(klass, "[]")) {
				array = list; count = RunwayDump::ArrayLength(array);
			}
			int slot = LipCharaId(character);
			int actor = LipCtlCharaId(LipControllerOf(character));
			Log(std::format("[swim-diag] {} slot={} actor={} list={} count={}",
				phase, slot, actor, klass ? klass : "null", count));
			++g_swDiagLines;
			if (!array || count < 0 || count > 64 || RunwayDump::ArrayLength(array) < count) return;
			for (int i = 0; i < count && g_swDiagLines < 350; ++i) {
				void* item = il2cpp_symbols::array_get_value(array, i);
				if (!item) continue;
				const char* name = RunwayDump::ClassNameOf(item);
				if (!name || strcmp(name, "SwitchModel") != 0) continue;
				std::string id = Il2CppStrOf(RunwayDump::ReadPtr(item, "switchID"));
				int current = RunwayDump::ReadInt(item, "currentTargetIndex");
				Log(std::format("[swim-diag]   switch={} current={}", id, current));
				++g_swDiagLines;
			}
		}
		HOOK_ORIG_TYPE Character_SetupSwitchModel_orig;
		void Character_SetupSwitchModel_hook(void* self, void* method) {
			HOOK_CAST_CALL(void, Character_SetupSwitchModel)(self, method);
			try { ApplyWetSwimsuit(self); } catch (...) {}
			try { SwitchDiagList(self, "setup"); } catch (...) {}
		}
		HOOK_ORIG_TYPE Character_SetSwitchModel_orig;
		int Character_SetSwitchModel_hook(void* self, int index, void* switchId, void* method) {
			const bool wetSwimsuit = IsWetSwimsuitCharacter(self);
			if (wetSwimsuit && index == 0 && Il2CppStrOf(switchId) == "Swimsuit") index = 1;
			int ret = HOOK_CAST_CALL(int, Character_SetSwitchModel)(self, index, switchId, method);
			try {
				auto alternate = ResolveSwimsuitSwitch(self, index, switchId);
				if (alternate.id) {
					if (wetSwimsuit && alternate.state == 0 && Il2CppStrOf(alternate.id) == "Swimsuit")
						alternate.state = 1;
					return HOOK_CAST_CALL(int, Character_SetSwitchModel)(self, alternate.state, alternate.id, method);
				}
			} catch (...) {}
			try {
				if (g_lastMvSongId == 118 && self && g_swDiagLines < 350) {
					std::string id = Il2CppStrOf(switchId);
					if (id == "Swimsuit") {
						auto it = g_swLastRequest.find(self);
						if (it == g_swLastRequest.end() || it->second != index) {
							g_swLastRequest[self] = index;
							Log(std::format("[swim-diag] request slot={} actor={} id={} state={} result={}",
								LipCharaId(self), LipCtlCharaId(LipControllerOf(self)), id, index, ret));
							++g_swDiagLines;
							SwitchDiagList(self, "after-request");
						}
					}
				}
			} catch (...) {}
			return ret;
		}
		HOOK_ORIG_TYPE SwitchModel_DoSwitch_orig;
		void SwitchModel_DoSwitch_hook(void* self, int index, void* switchId, void* method) {
			HOOK_CAST_CALL(void, SwitchModel_DoSwitch)(self, index, switchId, method);
			try {
				if (g_lastMvSongId == 118 && self && g_swDiagLines < 350) {
					std::string id = Il2CppStrOf(RunwayDump::ReadPtr(self, "switchID"));
					if (id == "Swimsuit") {
						auto it = g_swLastApplied.find(self);
						if (it == g_swLastApplied.end() || it->second != index) {
							g_swLastApplied[self] = index;
							void* owner = RunwayDump::ReadPtr(self, "character");
							Log(std::format("[swim-diag] applied slot={} actor={} request={} current={}",
								owner ? LipCharaId(owner) : -1, owner ? LipCtlCharaId(LipControllerOf(owner)) : -1,
								index, RunwayDump::ReadInt(self, "currentTargetIndex")));
							++g_swDiagLines;
						}
					}
				}
			} catch (...) {}
		}

		// The nullable character/position parameters are two 8-byte value types.
		// The experimental owner substitution stays disabled unless explicitly
		// enabled with a local opt-in file; native behaviour is the default.
		HOOK_ORIG_TYPE MstCostumePartExtensions_GetLiveCutScenes_orig;
		void* MstCostumePartExtensions_GetLiveCutScenes_hook(void* costume, uint64_t characterArg, uint64_t positionArg, void* method) {
			uint64_t useCharacter = characterArg;
			try {
				if (g_lastMvSongId == 118 && costume) {
					int id = RunwayDump::ReadInt(costume, "<Id>k__BackingField");
					int owner = RunwayDump::ReadInt(costume, "<MstCharacterInfoId>k__BackingField");
					int resource = RunwayDump::ReadInt(costume, "<ResourceId>k__BackingField");
					uint32_t has = (uint32_t)characterArg; int actor = (int32_t)(characterArg >> 32);
					FILE* f = fopen("costume-owner-fix.txt", "r");
					bool enabled = false;
					if (f) { char buf[16] = {}; enabled = fgets(buf, sizeof(buf), f) && strncmp(buf, "on", 2) == 0; fclose(f); }
					// This first experiment is scoped to the tested Mei swimsuit.
					if (false && enabled && id == 219010 && owner == 19 && has == 1 && actor == 18)
						useCharacter = ((uint64_t)(uint32_t)owner << 32) | 1;
					Log(std::format("[costume-condition] id={} owner={} resource={} charRaw=0x{:x} posRaw=0x{:x} opt={} substituted={}",
						id, owner, resource, characterArg, positionArg, enabled ? 1 : 0, useCharacter != characterArg ? 1 : 0));
				}
			} catch (...) {}
			return HOOK_CAST_CALL(void*, MstCostumePartExtensions_GetLiveCutScenes)(costume, useCharacter, positionArg, method);
		}

		// Candidate: translate only the predicate input, only for the tested
		// cross-worn swimsuit. Restore the actual costume before returning.
		HOOK_ORIG_TYPE LiveCutSceneSelector_MoveNext_orig;
		bool LiveCutSceneSelector_MoveNext_hook(void* self, void* method) {
			void* idol = nullptr; void* original = nullptr; FieldInfo* field = nullptr;
			bool changed = false; int fromId = -1, toId = -1;
			static const int swimsuits[28] = { 201011, 202011, 203011, 204010, 205010, 206010, 207010, 208010, 209011, 210011, 211011, 212011, 213011, 214011, 215011, 216011, 217011, 218010, 219010, 220008, 221008, 222008, 223008, 224007, 225007, 226006, 227006, 228006 };
			try {
				if (!g_centerCostumePredicateInstalled && self && RunwayDump::ReadInt(self, "songId") == 118) {
					FILE* f = fopen("costume-owner-fix.txt", "r"); bool enabled = false;
					if (f) { char buf[16] = {}; enabled = fgets(buf, sizeof(buf), f) && strncmp(buf, "on", 2) == 0; fclose(f); }
					void* arr = RunwayDump::ReadPtr(self, "idols");
					if (enabled && arr && RunwayDump::ArrayLength(arr) > 0) {
						idol = il2cpp_symbols::array_get_value(arr, 0);
						int actor = idol ? RunwayDump::ReadInt(idol, "charaId") : -1;
						if (actor >= 1 && actor <= 28) {
							field = FieldOf(KlassOf(idol), "<MstCostume>k__BackingField");
							original = field ? il2cpp_symbols::read_field<void*>(idol, field) : nullptr;
							int owner = original ? RunwayDump::ReadInt(original, "<MstCharacterInfoId>k__BackingField") : -1;
							if (original && owner >= 1 && owner <= 28 && owner != actor &&
								RunwayDump::ReadInt(original, "<Id>k__BackingField") == swimsuits[owner - 1] &&
								RunwayDump::ReadInt(original, "<ResourceId>k__BackingField") == 342 + owner) {
								void* master = TryMasterData();
								void* table = master ? RunwayDump::ReadPtr(master, "Costumes") : nullptr;
								auto klass = table ? (Il2CppClass*)KlassOf(table) : nullptr;
								auto mi = klass ? il2cpp_class_get_method_from_name(klass, "GetValueOrDefault", 1) : nullptr;
								int candidateId = swimsuits[actor - 1];
								void* candidate = mi ? mi->Invoke<Il2CppObject*>((Il2CppObject*)table, { (Il2CppObject*)&candidateId }) : nullptr;
								if (candidate && RunwayDump::ReadInt(candidate, "<Id>k__BackingField") == candidateId &&
									RunwayDump::ReadInt(candidate, "<MstCharacterInfoId>k__BackingField") == actor &&
									RunwayDump::ReadInt(candidate, "<ResourceId>k__BackingField") == 342 + actor) {
									fromId = swimsuits[owner - 1]; toId = candidateId;
									il2cpp_field_set_value(idol, field, candidate);
									changed = il2cpp_symbols::read_field<void*>(idol, field) == candidate;
									if (!changed) il2cpp_field_set_value(idol, field, original);
								}
							}
						}
					}
				}
			} catch (...) {}
			bool result = false;
			try { result = HOOK_CAST_CALL(bool, LiveCutSceneSelector_MoveNext)(self, method); }
			catch (...) { if (changed) il2cpp_field_set_value(idol, field, original); throw; }
			if (changed) {
				il2cpp_field_set_value(idol, field, original);
				Log(std::format("[scene-select-fix] {} -> {} for check; restored={} yielded={}",
					fromId, toId, il2cpp_symbols::read_field<void*>(idol, field) == original ? 1 : 0, result ? 1 : 0));
			}
			return result;
		}

		// Observe the selector inputs before it chooses a special-performance branch.
		HOOK_ORIG_TYPE LiveCutSceneSelector_Select_orig;
		void* LiveCutSceneSelector_Select_hook(int song, void* idols, bool isMv, void* method) {
			try {
				if (isMv && g_centerCostumePredicateInstalled && CenterCutSceneSong(song))
					SeedCenterCutSceneCostumeList(TryMasterData());
				if (song == 118 && idols) {
					const char* klass = RunwayDump::ClassNameOf(idols);
					void* arr = nullptr; int count = 0;
					if (klass && strstr(klass, "List`1")) {
						arr = RunwayDump::ReadPtr(idols, "_items"); count = RunwayDump::ReadInt(idols, "_size");
					} else if (klass && strstr(klass, "[]")) {
						arr = idols; count = RunwayDump::ArrayLength(arr);
					}
					Log(std::format("[scene-select] song={} mv={} list={} count={}", song, isMv ? 1 : 0, klass ? klass : "null", count));
					if (arr && count >= 0 && count <= 32 && RunwayDump::ArrayLength(arr) >= count) {
						for (int i = 0; i < count; ++i) {
							void* idol = il2cpp_symbols::array_get_value(arr, i); if (!idol) continue;
							void* costume = RunwayDump::ReadPtr(idol, "<MstCostume>k__BackingField");
							Log(std::format("[scene-select] slot={} idol={} cloth={} costume={} costumeOwner={} resource={}", i,
								RunwayDump::ReadInt(idol, "charaId"), RunwayDump::ReadInt(idol, "clothId"),
								costume ? RunwayDump::ReadInt(costume, "<Id>k__BackingField") : -1,
								costume ? RunwayDump::ReadInt(costume, "<MstCharacterInfoId>k__BackingField") : -1,
								costume ? RunwayDump::ReadInt(costume, "<ResourceId>k__BackingField") : -1));
						}
					}
				}
			} catch (...) { Log("[scene-select] input logging failed"); }
			void* result = HOOK_CAST_CALL(void*, LiveCutSceneSelector_Select)(song, idols, isMv, method);
			try { if (song == 118) {
				const char* name = result ? RunwayDump::ClassNameOf(result) : nullptr;
				Log(std::format("[scene-select] result class={}", name ? name : "null"));
			} } catch (...) {}
			return result;
		}

		// Read-only diagnostic: capture the game-provided volume toggle schedule.
		// The original SetData remains responsible for all game behaviour.
		HOOK_ORIG_TYPE VocalSchedule_SetData_orig;
		void VocalSchedule_SetData_hook(void* self, void* dataList, void* method) {
			HOOK_CAST_CALL(void, VocalSchedule_SetData)(self, dataList, method);
			try {
				Log(std::format("[vocal-schedule] SetData song={} mode={} list={}",
					g_lastMvSongId, g_lastSoloVocalMode, ViewDiag::ptr_str(dataList)));
				if (!dataList) return;
				auto serialize = reinterpret_cast<Il2CppString* (*)(void*)>(
					il2cpp_symbols::get_method_pointer("Newtonsoft.Json.dll", "Newtonsoft.Json", "JsonConvert", "SerializeObject", 1));
				if (!serialize) { Log("[vocal-schedule] serializer unavailable"); return; }
				Il2CppString* json = serialize(dataList);
				if (json) Log(std::string("[vocal-schedule] data=") + json->ToUtf8String());
				else Log("[vocal-schedule] null JSON");
			} catch (...) { Log("[vocal-schedule] capture failed"); }
		}

		void InstallLipDiag(int& installed) {
			auto add = [&](const char* label, void* addr, void* detour, HOOK_ORIG_TYPE& orig) {
				if (!addr) { Log(std::format("[v71] {} not found", label)); return; }
				if (HookAt(label, addr, detour, orig)) {
					++installed;
					Log(std::format("[v71] {} hooked @ {}", label, ViewDiag::ptr_str(addr)));
				}
			};
			auto* selector = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "LiveCutSceneSelector");
			auto* condition = selector ? il2cpp_symbols::get_nested_class(selector, "<>c__DisplayClass0_2") : nullptr;
			auto* centerMethod = condition ? il2cpp_class_get_method_from_name(condition,
				"<Select>g__GetCenterCharacterIdIfMatched|3", 0) : nullptr;
			if (centerMethod && centerMethod->methodPointer && centerMethod->return_type) {
				const char* returnType = il2cpp_type_get_name(centerMethod->return_type);
				if (returnType && strstr(returnType, "Nullable") && strstr(returnType, "Int32")) {
					g_centerCostumePredicateInstalled = HookAt("LiveCutSceneSelector.GetCenterCharacterIdIfMatched",
						(void*)centerMethod->methodPointer, (void*)LiveCutSceneSelector_GetCenterCharacterIdIfMatched_hook,
						LiveCutSceneSelector_GetCenterCharacterIdIfMatched_orig);
					if (g_centerCostumePredicateInstalled) ++installed;
				}
			}
			Log(std::format("[center-cutscene] predicate installed={}", g_centerCostumePredicateInstalled ? 1 : 0));
			if (g_centerCostumePredicateInstalled) {
				auto* context = il2cpp_symbols::get_nested_class(selector, "<>c__DisplayClass0_0");
				auto* branchMethod = context ? il2cpp_class_get_method_from_name(context, "<Select>b__0", 1) : nullptr;
				if (branchMethod && branchMethod->methodPointer)
					g_nightParadiseAlternateFilterInstalled = HookAt("LiveCutSceneSelector.IsBranchCandidate",
						(void*)branchMethod->methodPointer, (void*)LiveCutSceneSelector_IsBranchCandidate_hook,
						LiveCutSceneSelector_IsBranchCandidate_orig);
				if (g_nightParadiseAlternateFilterInstalled) ++installed;
			}
			Log(std::format("[center-cutscene] Night Paradise late close-up filter installed={}", g_nightParadiseAlternateFilterInstalled ? 1 : 0));
			add("LiveCutSceneSelector.<Select>d__0.MoveNext",
				ViewDiag::find_nested_move_next("PRISM", "LiveCutSceneSelector", "<Select>d__0"),
				(void*)LiveCutSceneSelector_MoveNext_hook, LiveCutSceneSelector_MoveNext_orig);
			add("MstCostumePartExtensions.GetLiveCutScenes", ViewDiag::find_method_anywhere("PRISM.Definitions", "MstCostumePartExtensions", "GetLiveCutScenes", 3),
				(void*)MstCostumePartExtensions_GetLiveCutScenes_hook, MstCostumePartExtensions_GetLiveCutScenes_orig);
			add("LiveCutSceneSelector.Select", ViewDiag::find_method_anywhere("PRISM", "LiveCutSceneSelector", "Select", 3),
				(void*)LiveCutSceneSelector_Select_hook, LiveCutSceneSelector_Select_orig);
			add("Character.SetupSwitchModel", ViewDiag::find_method_anywhere("PRISM", "Character", "SetupSwitchModel", 0),
				(void*)Character_SetupSwitchModel_hook, Character_SetupSwitchModel_orig);
			add("Character.SetSwitchModel", ViewDiag::find_method_anywhere("PRISM", "Character", "SetSwitchModel", 2),
				(void*)Character_SetSwitchModel_hook, Character_SetSwitchModel_orig);
			add("SwitchModel.DoSwitch", ViewDiag::find_method_anywhere("PRISM", "SwitchModel", "DoSwitch", 2),
				(void*)SwitchModel_DoSwitch_hook, SwitchModel_DoSwitch_orig);
			add("VocalSeparatedController.SetData",
				ViewDiag::find_method_anywhere("PRISM.RhythmGame", "VocalSeparatedController", "SetData", 1),
				(void*)VocalSchedule_SetData_hook, VocalSchedule_SetData_orig);
			if (g_lipCsSetup) {
				add("CutScene.SetupControllers", ViewDiag::find_method_anywhere("PRISM", "CutScene", "SetupControllers", 0),
					(void*)CutScene_SetupControllers_hook, CutScene_SetupControllers_orig);
			}
			if (g_lipCsEnable || g_centerCostumePredicateInstalled) {
				add("CutScene.OnEnable", ViewDiag::find_method_anywhere("PRISM", "CutScene", "OnEnable", 0),
					(void*)CutScene_OnEnable_hook, CutScene_OnEnable_orig);
				add("CutScene.OnDisable", ViewDiag::find_method_anywhere("PRISM", "CutScene", "OnDisable", 0),
					(void*)CutScene_OnDisable_hook, CutScene_OnDisable_orig);
			}
			if (g_lipCsReset) {
				add("CutScene.ResetLipSync", ViewDiag::find_method_anywhere("PRISM", "CutScene", "ResetLipSync", 0),
					(void*)CutScene_ResetLipSync_hook, CutScene_ResetLipSync_orig);
			}
			if (g_lipCsSet) {
				add("CutScene.SetLipSync", ViewDiag::find_method_anywhere("PRISM", "CutScene", "SetLipSync", 4),
					(void*)CutScene_SetLipSync_hook, CutScene_SetLipSync_orig);
			}
			if (g_lipGroupSetup) {
				add("Character.SetupLip(LipSyncTable)", FindSetupLipOverload("LipSyncTable"),
					(void*)Character_SetupLipDiag_hook, Character_SetupLipDiag_orig);
				add("Character.SetupLip(String)", FindSetupLipOverload("String"),
					(void*)Character_SetupLipName_hook, Character_SetupLipName_orig);
			}
			if (g_lipGroupCtrlSetup) {
				add("LipSyncController.Setup", ViewDiag::find_method_anywhere("PRISM", "LipSyncController", "Setup", 3),
					(void*)LipSyncController_SetupDiag_hook, LipSyncController_SetupDiag_orig);
			}
			if (g_lipGroupExpIk) {
				add("ExpressionAndIkController.LateUpdate",
					ViewDiag::find_method_anywhere("", "ExpressionAndIkController", "LateUpdate", 0),
					(void*)ExpIk_LateUpdate_hook, ExpIk_LateUpdate_orig);
				add("ExpressionAndIkController.SetOverwriteLip",
					ViewDiag::find_method_anywhere("", "ExpressionAndIkController", "SetOverwriteLip", 2),
					(void*)ExpIk_SetOverwriteLip_hook, ExpIk_SetOverwriteLip_orig);
				add("ExpressionAndIkController.SetResetLip",
					ViewDiag::find_method_anywhere("", "ExpressionAndIkController", "SetResetLip", 2),
					(void*)ExpIk_SetResetLip_hook, ExpIk_SetResetLip_orig);
			}
			if (g_lipGroupUpdate) {
				add("LiveScene.Update",
					ViewDiag::find_method_anywhere("PRISM", "LiveScene", "Update", 0),
					(void*)LiveScene_Update_hook, LiveScene_Update_orig);
				add("LiveSubSequence.ProcessTime",
					ViewDiag::find_method_anywhere("PRISM", "LiveSubSequence", "ProcessTime", 1),
					(void*)LiveSubSequence_ProcessTime_hook, LiveSubSequence_ProcessTime_orig);
				add("LiveCharacterController.get_characters",
					ViewDiag::find_method_anywhere("PRISM", "LiveCharacterController", "get_characters", 0),
					(void*)LiveCharacterController_get_characters_hook, LiveCharacterController_get_characters_orig);
				try {
					auto* k = (Il2CppClass*)ViewDiag::find_class_anywhere("PRISM", "LipSyncController");
					if (k) g_lipSetOverwriteMi = il2cpp_class_get_method_from_name(k, "SetOverwrite", 1);
					Log(std::format("[v87] LipSyncController.SetOverwrite {}", g_lipSetOverwriteMi ? "found" : "MISSING"));
				} catch (...) {}
				try {
					LipSoloConfig();
					Log(std::format("[v87] lip-solo.txt overwrite={} lockexpik={} merge={} drivecs={}", g_lipSoloOverwrite, g_lipSoloLockExp, g_lipSoloMerge, g_lipSoloDriveCs));
				} catch (...) {}
			}
			if (g_lipGroupAsync) {
				add("LiveSubSequence.<AllocateAsync>d__20.MoveNext",
					ViewDiag::find_nested_move_next("PRISM", "LiveSubSequence", "<AllocateAsync>d__20"),
					(void*)AllocateAsync_MoveNext_hook, AllocateAsync_MoveNext_orig);
				add("LiveSubSequence.<_setupAsync>d__33.MoveNext",
					ViewDiag::find_nested_move_next("PRISM", "LiveSubSequence", "<_setupAsync>d__33"),
					(void*)SetupAsync_MoveNext_hook, SetupAsync_MoveNext_orig);
				add("LiveSubSequence.<_setupCutSceneAsync>d__37.MoveNext",
					ViewDiag::find_nested_move_next("PRISM", "LiveSubSequence", "<_setupCutSceneAsync>d__37"),
					(void*)SetupCutSceneAsync_MoveNext_hook, SetupCutSceneAsync_MoveNext_orig);
			}
		}

		void InstallLipHook(int& installed) {
			const std::string raw = ReadLipMode();
			std::string mode = raw;
			const size_t comma0 = mode.find(',');
			if (comma0 != std::string::npos) mode = mode.substr(0, comma0);
			g_lipMode = mode;
			ParseLipGroups(raw);
			Log(std::format("[v71] lip mode='{}' raw='{}' groups setup={} update={} async={} expik={}",
				mode, raw, g_lipGroupSetup ? 1 : 0, g_lipGroupUpdate ? 1 : 0,
				g_lipGroupAsync ? 1 : 0, g_lipGroupExpIk ? 1 : 0));
			Log(std::format("[v71] lip group ctrlsetup={} cutscene={} cs[setup={} enable={} reset={} setslip={}]", g_lipGroupCtrlSetup ? 1 : 0, g_lipGroupCutScene ? 1 : 0, g_lipCsSetup ? 1 : 0, g_lipCsEnable ? 1 : 0, g_lipCsReset ? 1 : 0, g_lipCsSet ? 1 : 0));

			if (mode != "diag" && mode != "on") {
				Log(std::format("[v34] lip hook off (lip.txt='{}')", raw));
				return;
			}
			const char* assemblies[] = { "PRISM.Legacy.dll", "PRISM.dll" };
			bool charDone = false, ctrlDone = false;
			if (g_lipGroupUpdate)
			for (const char* a : assemblies) {
				if (!charDone) {
					auto k = il2cpp_symbols_logged::get_class(a, "PRISM", "Character");
					auto mi = k ? il2cpp_class_get_method_from_name(k, "UpdateLip", 1) : nullptr;
					if (mi && mi->methodPointer) {
						const char* tn = il2cpp_method_get_param_count(mi) > 0
							? il2cpp_symbols::il2cpp_method_get_param_type_name(mi, 0) : "?";
						Log(std::format("[v34] {}.PRISM.Character::UpdateLip({}) @ {}",
							a, tn ? tn : "?", ViewDiag::ptr_str((void*)mi->methodPointer)));
						if (HookAt("Character.UpdateLip", (void*)mi->methodPointer,
							(void*)Character_UpdateLip_hook, Character_UpdateLip_orig)) {
							++installed;
							charDone = true;
						}
					}
				}
				if (!ctrlDone) {
					auto k = il2cpp_symbols_logged::get_class(a, "PRISM", "LipSyncController");
					auto mi = k ? il2cpp_class_get_method_from_name(k, "UpdateLip", 1) : nullptr;
					if (mi && mi->methodPointer) {
						g_lipUpdateMethod = mi;
						const char* tn = il2cpp_method_get_param_count(mi) > 0
							? il2cpp_symbols::il2cpp_method_get_param_type_name(mi, 0) : "?";
						Log(std::format("[v34] {}.PRISM.LipSyncController::UpdateLip({}) @ {}",
							a, tn ? tn : "?", ViewDiag::ptr_str((void*)mi->methodPointer)));
						if (HookAt("LipSyncController.UpdateLip", (void*)mi->methodPointer,
							(void*)LipSyncController_UpdateLip_hook, LipSyncController_UpdateLip_orig)) {
							++installed;
							ctrlDone = true;
						}
					}
				}
				if (charDone && ctrlDone) break;
			}
			InstallLipDiag(installed);
			Log(std::format("[v34] lip update hooks installed: Character={} Controller={} mode={}",
				charDone ? 1 : 0, ctrlDone ? 1 : 0, mode));
		}


		bool g_liveAutoInstalled = false;
		void* g_livePresenter = nullptr;
		void* g_musicSelectionPresenter = nullptr;
		void* g_liveButtonsPresenter = nullptr;
		void* g_liveCarousel = nullptr;
		void* g_liveVocalVm = nullptr;
		void* g_liveVocalPresenter = nullptr;
		void* g_liveOverlay = nullptr;
		MethodInfo* g_liveSkipMethod = nullptr;
		bool TryClickUnityButton(void* obj, int depth);
		void* g_titlePresenter = nullptr;
		MethodInfo* g_titleHomeMethod = nullptr;
		MethodInfo* g_liveStart2 = nullptr;
		MethodInfo* g_liveStartButtons = nullptr;
		MethodInfo* g_liveInvoke1 = nullptr;
		std::string g_lastLiveCmd;

		void* LiveClassNs(const char* ns, const char* name) {
			const char* as[] = { "PRISM.Legacy.dll", "PRISM.Adapters.dll", "PRISM.dll" };
			for (const char* a : as) {
				try {
					auto k = il2cpp_symbols_logged::get_class(a, ns, name);
					if (k) return k;
				}
				catch (...) {}
			}
			return nullptr;
		}

		void* LiveClass(const char* name) {
			return LiveClassNs("PRISM.Adapters", name);
		}

		bool LiveWriteBool(void* obj, const char* name, bool value) {
			if (!obj) return false;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return false;
			try { il2cpp_field_set_value(obj, fi, &value); return true; }
			catch (...) { return false; }
		}

		bool LiveWriteInt(void* obj, const char* name, int value) {
			if (!obj) return false;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return false;
			try { il2cpp_field_set_value(obj, fi, &value); return true; }
			catch (...) { return false; }
		}

		int LiveReadInt(void* obj, const char* name) {
			if (!obj) return -1;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return -1;
			try { return il2cpp_symbols::read_field<int>(obj, fi); }
			catch (...) { return -1; }
		}

		bool LiveReadBool(void* obj, const char* name) {
			if (!obj) return false;
			auto fi = FieldOf(KlassOf(obj), name);
			if (!fi) return false;
			try { return il2cpp_symbols::read_field<bool>(obj, fi); }
			catch (...) { return false; }
		}

		void LiveAck(const std::string& msg) {
			FILE* f = fopen("auto-live-ack.txt", "w");
			if (f) { fprintf(f, "%s\n", msg.c_str()); fclose(f); }
			Log("[v42] " + msg);
		}

		void LiveDump() {
			Log(std::format("[v42] dump presenter={} carousel={} vocal={}",
				ViewDiag::ptr_str(g_livePresenter), ViewDiag::ptr_str(g_liveCarousel),
				ViewDiag::ptr_str(g_liveVocalVm)));
			if (g_liveCarousel) {
				Log(std::format("[v42] carousel active={} mode={} solo={}",
					LiveReadBool(g_liveCarousel, "<IsActiveVocalSeparate>k__BackingField") ? 1 : 0,
					LiveReadInt(g_liveCarousel, "<VocalSeparatedMode>k__BackingField"),
					LiveReadInt(g_liveCarousel, "<VocalSeparatedSoloIndex>k__BackingField")));
			}
			if (g_liveVocalVm) {
				Log(std::format("[v42] vocal separated={} on={} satisfy={} locked={}",
					LiveReadBool(g_liveVocalVm, "<IsVocalSeparated>k__BackingField") ? 1 : 0,
					LiveReadBool(g_liveVocalVm, "<IsOn>k__BackingField") ? 1 : 0,
					LiveReadBool(g_liveVocalVm, "<IsSatisfy>k__BackingField") ? 1 : 0,
					LiveReadBool(g_liveVocalVm, "<IsLocked>k__BackingField") ? 1 : 0));
			}
			if (g_livePresenter) {
				try { RunwayDump::ReflectDump(g_livePresenter, 2, "LiveMvPresenter(v43)", true); }
				catch (...) {}
			}
			if (g_liveVocalPresenter) {
				try { RunwayDump::ReflectDump(g_liveVocalPresenter, 2, "VocalSeparatePresenter(v43)", true); }
				catch (...) {}
			}
			if (g_liveOverlay) {
				try { RunwayDump::ReflectDump(g_liveOverlay, 3, "OverlaySequencer(v57)", true); }
				catch (...) {}
				auto vfi = FieldOf(KlassOf(g_liveOverlay), "view");
				void* view = nullptr;
				if (vfi) try { view = il2cpp_symbols::read_field<void*>(g_liveOverlay, vfi); } catch (...) { view = nullptr; }
				if (view) {
					try { RunwayDump::ReflectDump(view, 3, "OverlayView(v56)", true); }
					catch (...) {}
				}
			}
		}

		bool LiveClickVocal(const char* field) {
			if (!g_liveVocalPresenter) return false;
			auto fi = FieldOf(KlassOf(g_liveVocalPresenter), field);
			if (!fi) return false;
			void* btn = nullptr;
			try { btn = il2cpp_symbols::read_field<void*>(g_liveVocalPresenter, fi); } catch (...) { return false; }
			if (!btn) return false;
			return TryClickUnityButton(btn, 1);
		}

		void LiveLipDump(int idx) {
			std::vector<void*> chars;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				chars = g_lipCharacters;
			}
			for (void* ch : chars) {
				if (!ch) continue;
				if (LipCharaId(ch) != idx) continue;
				auto controller = LipControllerOf(ch);
				Log(std::format("[v62] lipdump ch={} controller={} table={} lips={} lip={}",
					idx, ViewDiag::ptr_str(controller), ViewDiag::ptr_str(LipTableOf(controller)),
					ViewDiag::ptr_str(LipReadPtr(controller, "_lips")), ViewDiag::ptr_str(LipReadPtr(controller, "lip"))));
				if (controller) try { RunwayDump::ReflectDump(controller, 3, "LipController(v62)", true); } catch (...) {}
				LiveAck(std::format("lipdump done idx={}", idx));
				return;
			}
			LiveAck(std::format("lipdump missing idx={}", idx));
		}

		void LiveLipGet(int idx) {
			std::vector<void*> chars;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				chars = g_lipCharacters;
			}
			for (void* ch : chars) {
				if (!ch) continue;
				if (LipCharaId(ch) != idx) continue;
				void* anim = LipReadPtr(ch, "_faceAnimator");
				if (!anim) anim = LipReadPtr(LipControllerOf(ch), "_animator");
				auto k = anim ? KlassOf(anim) : nullptr;
				auto gf = k ? il2cpp_class_get_method_from_name(k, "GetFloat", 1) : nullptr;
				float a = -1, o = -1;
				if (gf) {
					auto sa = il2cpp_string_new("Mouth_A"); auto so = il2cpp_string_new("Mouth_O");
					using GetFloatFn = float(*)(void*, Il2CppString*);
					auto fn = (GetFloatFn)gf->methodPointer;
					a = fn(anim, sa);
					o = fn(anim, so);
				}
				Log(std::format("[v67] lipget ch={} anim={} A={} O={}", idx, ViewDiag::ptr_str(anim), a, o));
				LiveAck(std::format("lipget A={} O={}", a, o));
				return;
			}
			LiveAck("lipget missing");
		}

		void LiveLipAnim(int idx) {
			std::vector<void*> chars;
			{
				std::lock_guard<std::mutex> lock(g_lipMutex);
				chars = g_lipCharacters;
			}
			for (void* ch : chars) {
				if (!ch) continue;
				if (LipCharaId(ch) != idx) continue;
				auto controller = LipControllerOf(ch);
				void* anim = LipReadPtr(controller, "_animator");
				if (!anim) anim = LipReadPtr(ch, "_faceAnimator");
				auto k = anim ? KlassOf(anim) : nullptr;
				auto get = k ? il2cpp_class_get_method_from_name(k, "get_parameters", 0) : nullptr;
				if (!get) { LiveAck("lipanim no parameters"); return; }
				auto arr = get->Invoke<Il2CppObject*>((Il2CppObject*)anim, {});
				int len = arr ? (int)il2cpp_array_length(arr) : 0;
				Log(std::format("[v65] lipanim ch={} anim={} params={}", idx, ViewDiag::ptr_str(anim), len));
				for (int i = 0; i < len; ++i) {
					auto p = (Il2CppObject*)il2cpp_symbols::array_get_value(arr, i);
					if (!p) continue;
					auto pk = KlassOf(p);
					auto gn = pk ? il2cpp_class_get_method_from_name(pk, "get_name", 0) : nullptr;
					auto gh = pk ? il2cpp_class_get_method_from_name(pk, "get_nameHash", 0) : nullptr;
					std::string name;
					if (gn) { auto s = gn->Invoke<Il2CppString*>((Il2CppObject*)p, {}); if (s) name = s->ToUtf8String(); }
					int hash = gh ? gh->Invoke<int>((Il2CppObject*)p, {}) : 0;
					Log(std::format("[v65] param[{}] name={} hash={}", i, name, hash));
				}
				LiveAck(std::format("lipanim done idx={} params={}", idx, len));
				return;
			}
			LiveAck("lipanim missing");
		}

		void LiveVocalToggle() {
			bool ok = LiveClickVocal("toggle");
			LiveAck(std::format("vocal toggle clicked={}", ok ? 1 : 0));
		}

		void LiveVocalSetting() {
			bool ok = LiveClickVocal("settingButton");
			LiveAck(std::format("vocal setting clicked={}", ok ? 1 : 0));
		}

		void LiveApply(int mode, int soloIndex) {
			g_autoLiveModeOverride = mode;
			g_autoLiveSoloIndexOverride = soloIndex;
			if (SoloUnlock::g_lastStartData) {
				auto k = KlassOf(SoloUnlock::g_lastStartData);
				auto fm = FieldOf(k, "<VocalSeparatedMode>k__BackingField");
				auto fs = FieldOf(k, "<VocalSeparatedSoloIndex>k__BackingField");
				if (fm) { int v = mode; il2cpp_field_set_value(SoloUnlock::g_lastStartData, fm, &v); }
				if (fs) { int v = soloIndex; il2cpp_field_set_value(SoloUnlock::g_lastStartData, fs, &v); }
				Log(std::format("[v64] LiveApply startData mode={} solo={}", mode, soloIndex));
			}
			bool car = false, voc = false;
			if (g_liveCarousel) {
				car |= LiveWriteBool(g_liveCarousel, "<IsActiveVocalSeparate>k__BackingField", true);
				car |= LiveWriteInt(g_liveCarousel, "<VocalSeparatedMode>k__BackingField", mode);
				car |= LiveWriteInt(g_liveCarousel, "<VocalSeparatedSoloIndex>k__BackingField", soloIndex);
			}
			if (g_liveVocalVm) {
				voc |= LiveWriteBool(g_liveVocalVm, "<IsVocalSeparated>k__BackingField", true);
				voc |= LiveWriteBool(g_liveVocalVm, "<IsOn>k__BackingField", true);
				voc |= LiveWriteBool(g_liveVocalVm, "<IsSatisfy>k__BackingField", true);
				voc |= LiveWriteBool(g_liveVocalVm, "<IsLimited>k__BackingField", false);
			}
			LiveAck(std::format("mode={} solo={} carousel={} vocal={} override={}",
				mode, soloIndex, car ? 1 : 0, voc ? 1 : 0, g_autoLiveModeOverride));
		}

		void LiveStart() {
			void* presenter = g_livePresenter;
			void* buttonsPresenter = g_liveButtonsPresenter;
			if (!presenter && !buttonsPresenter) { LiveAck("start failed: presenter=null"); return; }
			try {
				if (g_liveInvoke1 && presenter) {
					alignas(16) unsigned char arg[32]{};
					g_liveInvoke1->InvokeAsVoid((Il2CppObject*)presenter, { (Il2CppObject*)arg });
					LiveAck("invoke1 invoked");
				}
				if (g_liveStartButtons && buttonsPresenter) {
					bool a = false, b = false;
					g_liveStartButtons->InvokeAsVoid((Il2CppObject*)buttonsPresenter,
						{ (Il2CppObject*)&a, (Il2CppObject*)&b });
					LiveAck("button start invoked");
				}
				else if (g_liveStart2 && presenter) {
					bool a = false, b = false;
					g_liveStart2->InvokeAsVoid((Il2CppObject*)presenter,
						{ (Il2CppObject*)&a, (Il2CppObject*)&b });
					LiveAck("start2 invoked");
				}
			}
			catch (...) { LiveAck("start threw"); return; }
			if (!g_liveInvoke1 && !g_liveStart2 && !g_liveStartButtons) LiveAck("start failed: no method");
		}

		void LiveOpenMusic() {
			if (!g_liveViewManager) { LiveAck("open failed: viewManager=null"); return; }
			Il2CppReflectionType* t = g_liveMusicSelectionType;
			if (!t) {
				const char* as[] = { "PRISM.Legacy.dll", "PRISM.Adapters.dll", "PRISM.dll" };
				for (const char* a : as) {
					try { t = reflection::typeof(a, "PRISM.Adapters", "ILiveMusicSelectionConnector"); }
					catch (...) { t = nullptr; }
					if (t) break;
				}
			}
			if (!t) { LiveAck("open failed: type=null"); return; }
			try {
				auto fn = reinterpret_cast<void(*)(void*, Il2CppReflectionType*, bool, void*, int)>(
					ViewDiag::ViewManager_JumpView_orig);
				fn(g_liveViewManager, t, false, nullptr, 0);
				LiveAck("open invoked");
			}
			catch (...) { LiveAck("open threw"); }
		}

		void LiveOpenConfirm() {
			if (!g_liveViewManager) { LiveAck("confirm failed: viewManager=null"); return; }
			Il2CppReflectionType* t = g_liveMvConfirmType;
			if (!t) {
				const char* as[] = { "PRISM.Legacy.dll", "PRISM.Adapters.dll", "PRISM.dll" };
				for (const char* a : as) {
					try { t = reflection::typeof(a, "PRISM.Adapters", "ILiveMvUnitConfirmationConnector"); }
					catch (...) { t = nullptr; }
					if (t) break;
				}
			}
			if (!t) { LiveAck("confirm failed: type=null"); return; }
			if (!g_liveMvConfirmParam) { LiveAck("confirm failed: param=null"); return; }
			try {
				auto fn = reinterpret_cast<void(*)(void*, Il2CppReflectionType*, bool, void*, int)>(
					ViewDiag::ViewManager_JumpView_orig);
				fn(g_liveViewManager, t, false, g_liveMvConfirmParam, 0);
				LiveAck("confirm invoked");
			}
			catch (...) { LiveAck("confirm threw"); }
		}

		void LiveQuit() {
			try {
				auto quit = il2cpp_symbols::get_method_pointer(
					"UnityEngine.CoreModule.dll", "UnityEngine", "Application", "Quit", 0);
				if (!quit) { LiveAck("quit failed: method=null"); return; }
				reinterpret_cast<void(*)()>(quit)();
				LiveAck("quit invoked");
			}
			catch (...) { LiveAck("quit threw"); }
		}

		void LiveSkip() {
			if (!g_liveOverlay) { LiveAck("skip failed: overlay=null"); return; }
			auto vfi = FieldOf(KlassOf(g_liveOverlay), "view");
			void* view = nullptr;
			if (vfi) try { view = il2cpp_symbols::read_field<void*>(g_liveOverlay, vfi); } catch (...) { view = nullptr; }
			if (view) {
				Log(std::format("[v55] skip view class={}", il2cpp_class_get_name(KlassOf(view))));
				auto sfi = FieldOf(KlassOf(view), "skipButton");
				if (sfi) {
					void* btn = nullptr;
					try { btn = il2cpp_symbols::read_field<void*>(view, sfi); } catch (...) { btn = nullptr; }
					Log(std::format("[v55] skipButton={}", ViewDiag::ptr_str(btn)));
					if (btn && TryClickUnityButton(btn, 1)) { LiveAck("skip button clicked"); return; }
				}
			}
			if (!g_liveSkipMethod) { LiveAck("skip failed: method=null"); return; }
			try {
				g_liveSkipMethod->InvokeAsVoid((Il2CppObject*)g_liveOverlay, {});
				LiveAck("skip invoked");
			}
			catch (...) { LiveAck("skip threw"); }
		}

		void LiveSkip2() {
			if (!g_liveOverlay) { LiveAck("skip2 failed: overlay=null"); return; }
			if (!g_liveSkipMethod) { LiveAck("skip2 failed: method=null"); return; }
			try {
				g_liveSkipMethod->InvokeAsVoid((Il2CppObject*)g_liveOverlay, {});
				LiveAck("skip2 invoked");
			}
			catch (...) { LiveAck("skip2 threw"); }
		}

		void LiveOpenHome() {
			if (!g_titlePresenter) { LiveAck("home failed: presenter=null"); return; }
			if (!g_titleHomeMethod) { LiveAck("home failed: method=null"); return; }
			try {
				alignas(16) unsigned char token[32]{};
				g_titleHomeMethod->InvokeAsVoid((Il2CppObject*)g_titlePresenter,
					{ (Il2CppObject*)token });
				LiveAck("home invoked");
			}
			catch (...) { LiveAck("home threw"); }
		}

		bool TryClickUnityButton(void* obj, int depth) {
			if (!obj || depth < 0) return false;
			auto k = KlassOf(obj);
			if (!k) return false;
			const char* cn = il2cpp_class_get_name(k);
			if (cn && strstr(cn, "Subject")) {
				auto onNext = il2cpp_class_get_method_from_name(k, "OnNext", 1);
				if (onNext && onNext->methodPointer) {
					try {
						alignas(16) unsigned char unit[16]{};
						onNext->InvokeAsVoid((Il2CppObject*)obj, { (Il2CppObject*)unit });
						return true;
					}
					catch (...) {}
				}
			}
			auto get = il2cpp_class_get_method_from_name(k, "get_onClick", 0);
			if (get && get->methodPointer) {
				try {
					auto ev = get->Invoke<Il2CppObject*>((Il2CppObject*)obj, {});
					if (ev) {
						auto inv = il2cpp_class_get_method_from_name(KlassOf(ev), "Invoke", 0);
						if (inv && inv->methodPointer) { inv->InvokeAsVoid(ev, {}); return true; }
					}
				}
				catch (...) {}
			}
			auto invSelf = il2cpp_class_get_method_from_name(k, "Invoke", 0);
			if (invSelf && invSelf->methodPointer) {
				try { invSelf->InvokeAsVoid((Il2CppObject*)obj, {}); return true; }
				catch (...) {}
			}
			if (depth == 0) return false;
			void* iter = nullptr;
			while (void* fiRaw = RunwayDump::API().class_get_fields(k, &iter)) {
				auto f = reinterpret_cast<FieldInfo*>(fiRaw);
				const char* tn = f->type ? il2cpp_type_get_name(f->type) : "";
				const char* fn = f->name ? f->name : "";
				if (!tn || !fn) continue;
				const bool candidate = strstr(tn, "Button") || strstr(tn, "UnityEvent") ||
					strstr(fn, "onClick") || strstr(fn, "button");
				if (!candidate) continue;
				void* child = nullptr;
				try { child = il2cpp_symbols::read_field<void*>(obj, f); }
				catch (...) { child = nullptr; }
				if (!child) continue;
				Log(std::format("[v51] button leaf {} type={}", fn, tn));
				if (TryClickUnityButton(child, depth - 1)) return true;
			}
			return false;
		}

		void LiveWatchMv() {
			if (!g_musicSelectionPresenter) { LiveAck("watchmv failed: presenter=null"); return; }
			auto fi = FieldOf(KlassOf(g_musicSelectionPresenter), "view");
			if (!fi) { LiveAck("watchmv failed: view-field=null"); return; }
			void* view = nullptr;
			try { view = il2cpp_symbols::read_field<void*>(g_musicSelectionPresenter, fi); }
			catch (...) { view = nullptr; }
			if (!view) { LiveAck("watchmv failed: view=null"); return; }
			auto getButtons = il2cpp_class_get_method_from_name(KlassOf(view), "get_Buttons", 0);
			if (!getButtons || !getButtons->methodPointer) { LiveAck("watchmv failed: get_Buttons=null"); return; }
			try {
				auto buttons = getButtons->Invoke<Il2CppObject*>((Il2CppObject*)view, {});
				if (!buttons) { LiveAck("watchmv failed: buttons=null"); return; }
				auto getPlay = il2cpp_class_get_method_from_name(KlassOf(buttons), "get_OnClickPlayMvButton", 0);
				if (!getPlay || !getPlay->methodPointer) { LiveAck("watchmv failed: get_OnClickPlayMvButton=null"); return; }
				auto subject = getPlay->Invoke<Il2CppObject*>((Il2CppObject*)buttons, {});
				if (!subject) { LiveAck("watchmv failed: subject=null"); return; }
				if (TryClickUnityButton(subject, 0)) LiveAck("watchmv invoked");
				else LiveAck("watchmv failed: subject not fired");
			}
			catch (...) { LiveAck("watchmv threw"); }
		}

		void LiveTitleClick() {
			if (!g_titlePresenter) { LiveAck("title-click failed: presenter=null"); return; }
			auto fi = FieldOf(KlassOf(g_titlePresenter), "view");
			if (!fi) { LiveAck("title-click failed: view field=null"); return; }
			void* view = nullptr;
			try { view = il2cpp_symbols::read_field<void*>(g_titlePresenter, fi); }
			catch (...) { view = nullptr; }
			if (!view) { LiveAck("title-click failed: view=null"); return; }
			auto vk = KlassOf(view);
			if (!vk) { LiveAck("title-click failed: view class=null"); return; }
			int found = 0, clicked = 0;
			void* iter = nullptr;
			while (void* fiRaw = RunwayDump::API().class_get_fields(vk, &iter)) {
				auto f = reinterpret_cast<FieldInfo*>(fiRaw);
				const char* tn = f->type ? il2cpp_type_get_name(f->type) : "";
				if (!tn || !strstr(tn, "Button")) continue;
				const char* fn = f->name ? f->name : "?";
				void* btn = nullptr;
				try { btn = il2cpp_symbols::read_field<void*>(view, f); }
				catch (...) { btn = nullptr; }
				if (!btn) continue;
				++found;
				const bool nameHit = strstr(fn, "hole") || strstr(fn, "creen") ||
					strstr(fn, "ouch") || strstr(fn, "tart");
				Log(std::format("[v50] title button {} type={}", fn, tn));
				if (!nameHit && found > 1) continue;
				if (nameHit || found == 1) {
					if (TryClickUnityButton(btn, 2)) ++clicked;
					else Log("[v51] title button leaf not clickable");
				}
			}
			LiveAck(std::format("title-click found={} clicked={}", found, clicked));
		}

		HOOK_ORIG_TYPE LiveMusicSelectionPresenter_ctor_orig;
		void LiveMusicSelectionPresenter_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* mtd) {
			HOOK_CAST_CALL(void, LiveMusicSelectionPresenter_ctor)(_this, a1, a2, a3, mtd);
			MvTools::ClearGroupDressSnapshots();
			g_musicSelectionPresenter = _this;
			MvTools::Remember(MvTools::selectionHandle, _this);
			Log(std::format("[v53] music selection presenter captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE TitlePresenter_ctor_orig;
		void TitlePresenter_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* a4, void* a5, void* mtd) {
			HOOK_CAST_CALL(void, TitlePresenter_ctor)(_this, a1, a2, a3, a4, a5, mtd);
			g_titlePresenter = _this;
			Log(std::format("[v43] title presenter captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE LiveOverlay_ctor_orig;
		void LiveOverlay_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* a4, void* mtd) {
			HOOK_CAST_CALL(void, LiveOverlay_ctor)(_this, a1, a2, a3, a4, mtd);
			g_liveOverlay = _this;
			MvTools::OverlayOpened(_this);
			Log(std::format("[v43] overlay sequencer captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE LiveMvPresenter_ctor_orig;
		void LiveMvPresenter_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* mtd) {
			HOOK_CAST_CALL(void, LiveMvPresenter_ctor)(_this, a1, a2, a3, mtd);
			g_livePresenter = _this;
				MvTools::RememberPresenter(_this);
			Log(std::format("[v42] presenter captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE LiveUnitPresenter_ctor_orig;
		void LiveUnitPresenter_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* mtd) {
			HOOK_CAST_CALL(void, LiveUnitPresenter_ctor)(_this, a1, a2, a3, mtd);
			g_livePresenter = _this;
			Log(std::format("[v47] unit presenter captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE LiveUnitButtons_ctor_orig;
		void LiveUnitButtons_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* mtd) {
			HOOK_CAST_CALL(void, LiveUnitButtons_ctor)(_this, a1, a2, a3, mtd);
			g_liveButtonsPresenter = _this;
			Log(std::format("[v47] unit buttons presenter captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE LiveMvCarousel_ctor_orig;
		void LiveMvCarousel_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* a4,
			void* a5, void* a6, void* a7, void* a8, void* mtd) {
			HOOK_CAST_CALL(void, LiveMvCarousel_ctor)(_this, a1, a2, a3, a4, a5, a6, a7, a8, mtd);
			g_liveCarousel = _this;
			Log(std::format("[v42] carousel captured {} mode={} solo={}",
				ViewDiag::ptr_str(_this),
				LiveReadInt(_this, "<VocalSeparatedMode>k__BackingField"),
				LiveReadInt(_this, "<VocalSeparatedSoloIndex>k__BackingField")));
		}

		HOOK_ORIG_TYPE LiveVocalVm_ctor_orig;
		void LiveVocalVm_ctor_hook(void* _this, void* a1, void* mtd) {
			HOOK_CAST_CALL(void, LiveVocalVm_ctor)(_this, a1, mtd);
			g_liveVocalVm = _this;
			Log(std::format("[v42] vocal vm captured {} separated={} on={}",
				ViewDiag::ptr_str(_this),
				LiveReadBool(_this, "<IsVocalSeparated>k__BackingField") ? 1 : 0,
				LiveReadBool(_this, "<IsOn>k__BackingField") ? 1 : 0));
		}

		HOOK_ORIG_TYPE LiveUnitCarousel_ctor_orig;
		void LiveUnitCarousel_ctor_hook(void* _this, void* a1, void* a2, void* a3, void* a4,
			void* a5, void* a6, void* a7, void* a8, void* a9, void* a10, void* a11, void* a12, void* mtd) {
			HOOK_CAST_CALL(void, LiveUnitCarousel_ctor)(_this, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, mtd);
			g_liveCarousel = _this;
			Log(std::format("[v43] unit carousel captured {}", ViewDiag::ptr_str(_this)));
		}

		HOOK_ORIG_TYPE LiveVocalPresenter_Initialize_orig;
		void LiveVocalPresenter_Initialize_hook(void* _this, void* a1, void* a2, void* a3, void* mtd) {
			HOOK_CAST_CALL(void, LiveVocalPresenter_Initialize)(_this, a1, a2, a3, mtd);
			g_liveVocalPresenter = _this;
			Log(std::format("[v43] vocal presenter captured {}", ViewDiag::ptr_str(_this)));
		}

		void InstallLiveAutoHooks(int& installed) {
			const auto capture = [&](const char* ns, const char* name, int count, void* hook, HOOK_ORIG_TYPE& original) {
				const auto* ctor = ExtraSpreadVocals::Method(ns, name, ".ctor", count);
				if (ctor && HookAt(name, (void*)ctor->methodPointer, hook, original)) ++installed;
			};
			capture("PRISM.Adapters", "LiveMvUnitConfirmationPresenter", 3,
				(void*)LiveMvPresenter_ctor_hook, LiveMvPresenter_ctor_orig);
			capture("PRISM.Adapters", "LiveMusicSelectionPresenter", 3,
				(void*)LiveMusicSelectionPresenter_ctor_hook, LiveMusicSelectionPresenter_ctor_orig);
			capture("PRISM.Adapters.Live", "LiveMVOverlaySequencer", 4,
				(void*)LiveOverlay_ctor_hook, LiveOverlay_ctor_orig);
			auto pk = LiveClass("LiveMvUnitConfirmationPresenter");
			if (pk) {
				g_liveStart2 = il2cpp_class_get_method_from_name(pk, "_startLiveAsync", 2);
				g_liveInvoke1 = il2cpp_class_get_method_from_name(pk, "_invokeStartLiveAsync", 1);
			}
			auto up = LiveClass("LiveUnitConfirmationPresenter");
			if (up) {
				auto ctor = il2cpp_class_get_method_from_name(up, ".ctor", 3);
				if (ctor && HookAt("LiveUnitConfirmationPresenter.ctor", (void*)ctor->methodPointer,
					(void*)LiveUnitPresenter_ctor_hook, LiveUnitPresenter_ctor_orig)) ++installed;
			}
			auto ub = LiveClass("LiveUnitConfirmationButtonsPresenter");
			if (ub) {
				auto ctor = il2cpp_class_get_method_from_name(ub, ".ctor", 3);
				if (ctor && HookAt("LiveUnitConfirmationButtonsPresenter.ctor", (void*)ctor->methodPointer,
					(void*)LiveUnitButtons_ctor_hook, LiveUnitButtons_ctor_orig)) ++installed;
				g_liveStartButtons = il2cpp_class_get_method_from_name(ub, "_startLiveAsync", 2);
				if (!g_liveInvoke1) g_liveInvoke1 = il2cpp_class_get_method_from_name(ub, "_invokeStartLiveAsync", 1);
			}
			Log(std::format("[v42] start methods mvInvoke={} mvStart={} buttonsStart={} buttonsInstance={}",
				g_liveInvoke1 && g_liveInvoke1->methodPointer ? 1 : 0,
				g_liveStart2 && g_liveStart2->methodPointer ? 1 : 0,
				g_liveStartButtons && g_liveStartButtons->methodPointer ? 1 : 0,
				g_liveButtonsPresenter ? 1 : 0));
			if (GetFileAttributesA("auto-live.txt") == INVALID_FILE_ATTRIBUTES) {
				Log("[v42] live auto off (auto-live.txt missing)");
				return;
			}
			if (pk) {
				auto logm = [&](const char* n, MethodInfo* m) {
					if (!m) { Log(std::format("[v42] {} not found", n)); return; }
					std::string ps;
					for (uint32_t i = 0; i < il2cpp_method_get_param_count(m); ++i) {
						const char* t = il2cpp_symbols::il2cpp_method_get_param_type_name(m, i);
						if (i) ps += ",";
						ps += t ? t : "?";
					}
					Log(std::format("[v42] {} ({}) @ {}", n, ps, ViewDiag::ptr_str((void*)m->methodPointer)));
				};
				logm("_startLiveAsync", g_liveStart2);
				logm("_invokeStartLiveAsync", g_liveInvoke1);
			}
			else Log("[v42] LiveMvUnitConfirmationPresenter class not found");
			auto ck = LiveClass("LiveMvUnitEditCarouselViewModel");
			if (ck) {
				auto ctor = il2cpp_class_get_method_from_name(ck, ".ctor", 8);
				if (ctor && HookAt("LiveMvUnitEditCarouselViewModel.ctor",
					(void*)ctor->methodPointer, (void*)LiveMvCarousel_ctor_hook, LiveMvCarousel_ctor_orig))
					++installed;
			}
			auto vk = LiveClass("VocalSeparateViewModel");
			if (vk) {
				auto ctor = il2cpp_class_get_method_from_name(vk, ".ctor", 1);
				if (ctor && HookAt("VocalSeparateViewModel.ctor",
					(void*)ctor->methodPointer, (void*)LiveVocalVm_ctor_hook, LiveVocalVm_ctor_orig))
					++installed;
			}
			auto uk = LiveClass("LiveUnitEditCarouselViewModel");
			if (uk) {
				auto ctor = il2cpp_class_get_method_from_name(uk, ".ctor", 12);
				if (ctor && HookAt("LiveUnitEditCarouselViewModel.ctor",
					(void*)ctor->methodPointer, (void*)LiveUnitCarousel_ctor_hook, LiveUnitCarousel_ctor_orig))
					++installed;
			}
			auto vp = LiveClass("VocalSeparatePresenter");
			if (vp) {
				auto init = il2cpp_class_get_method_from_name(vp, "Initialize", 3);
				if (init && HookAt("VocalSeparatePresenter.Initialize",
					(void*)init->methodPointer, (void*)LiveVocalPresenter_Initialize_hook, LiveVocalPresenter_Initialize_orig))
					++installed;
			}
			auto tk = LiveClassNs("PRISM.Adapters.Title", "TitlePresenter");
			if (tk) {
				auto ctor = il2cpp_class_get_method_from_name(tk, ".ctor", 5);
				if (ctor && HookAt("TitlePresenter.ctor",
					(void*)ctor->methodPointer, (void*)TitlePresenter_ctor_hook, TitlePresenter_ctor_orig))
					++installed;
				g_titleHomeMethod = il2cpp_class_get_method_from_name(tk, "_jumpHomeAsync", 1);
				Log(std::format("[v43] title presenter class found, _jumpHomeAsync={}",
					g_titleHomeMethod ? ViewDiag::ptr_str((void*)g_titleHomeMethod->methodPointer) : "(null)"));
			}
			auto ok = LiveClassNs("PRISM.Adapters.Live", "LiveMVOverlaySequencer");
			if (ok) {
				g_liveSkipMethod = il2cpp_class_get_method_from_name(ok, "_skip", 0);
				Log(std::format("[v43] overlay class found, _skip={}",
					g_liveSkipMethod ? ViewDiag::ptr_str((void*)g_liveSkipMethod->methodPointer) : "(null)"));
			}
			g_liveAutoInstalled = true;
			Log("[v42] live auto hooks installed");
		}

		void TickLiveAuto() {
			if (!g_liveAutoInstalled) return;
			static ULONGLONG last = 0;
			ULONGLONG now = GetTickCount64();
			if (now - last < 150) return;
			last = now;
			FILE* f = fopen("auto-live.txt", "r");
			if (!f) return;
			char buf[128]{};
			if (!fgets(buf, sizeof(buf), f)) buf[0] = '\0';
			fclose(f);
			std::string s = buf;
			while (!s.empty() && (s.back() == '\r' || s.back() == '\n' || s.back() == ' ' || s.back() == '\t'))
				s.pop_back();
			size_t p = s.find_first_not_of(" \t");
			if (p == std::string::npos) s.clear(); else s = s.substr(p);
			if (s.empty() || s == g_lastLiveCmd) return;
			g_lastLiveCmd = s;
			std::string verb = s, args;
			auto sp = s.find(' ');
			if (sp != std::string::npos) { verb = s.substr(0, sp); args = s.substr(sp + 1); }
			int arg = args.empty() ? -1 : atoi(args.c_str());
			if (verb == "solo") LiveApply(2, arg >= 0 ? arg : 0);
			else if (verb == "chorus") LiveApply(1, 0);
			else if (verb == "start") LiveStart();
			else if (verb == "open") LiveOpenMusic();
			else if (verb == "confirm") LiveOpenConfirm();
			else if (verb == "home") LiveOpenHome();
			else if (verb == "tclick") LiveTitleClick();
			else if (verb == "watchmv") LiveWatchMv();
			else if (verb == "skip") LiveSkip();
			else if (verb == "skip2") LiveSkip2();
			else if (verb == "lipdump") LiveLipDump(arg);
			else if (verb == "lipanim") LiveLipAnim(arg);
			else if (verb == "lipget") LiveLipGet(arg);
			else if (verb == "full") LiveApply(0, -1);
			else if (verb == "full1") LiveApply(1, -1);
			else if (verb == "vocaltoggle") LiveVocalToggle();
			else if (verb == "vocalsetting") LiveVocalSetting();
			else if (verb == "quit") LiveQuit();
			else if (verb == "dump") { LiveDump(); LiveAck("dump"); }
			else LiveAck("unknown command: " + verb);
		}

		void InstallOutfitHooks() {
			auto hook = [](const char* name, const char* ns, const char* klass, const char* method,
				int count, void* detour, HOOK_ORIG_TYPE& original) {
				void* address = ViewDiag::find_method_anywhere(ns, klass, method, count);
				if (address && HookAt(name, address, detour, original))
					Log(std::format("[mv-outfits] {} installed", name));
			};
			constexpr const char* ns = "PRISM.Service.Live";
			constexpr const char* changer = "LiveUnitEasyCostumeChanger";
			hook("LiveUnitEasyCostumeChanger.MvOriginalCostumeExists", ns, changer, "MvOriginalCostumeExists", 0,
				(void*)LiveUnitEasyCostumeChanger_MvOriginalCostumeExists_hook, LiveUnitEasyCostumeChanger_MvOriginalCostumeExists_orig);
			hook("LiveUnitEasyCostumeChanger.ChangeLiveIdolCostume", ns, changer, "ChangeLiveIdolCostume", 3,
				(void*)LiveUnitEasyCostumeChanger_ChangeLiveIdolCostume_hook, LiveUnitEasyCostumeChanger_ChangeLiveIdolCostume_orig);
			hook("RunwayUnitIdol.HasCutScene", "PRISM.Adapters", "RunwayUnitIdol", "HasCutScene", 2,
				(void*)RunwayUnitIdol_HasCutScene_hook, RunwayUnitIdol_HasCutScene_orig);
			hook("CasualCostumeChangeBehaviour.get_CostumeType", "PRISM.Adapters",
				"CasualCostumeChangeBehaviour", "get_CostumeType", 0,
				(void*)CasualCostumeChangeBehaviour_GetCostumeType_hook, CasualCostumeChangeBehaviour_GetCostumeType_orig);
			hook("CasualCostumeChangeBehaviour.CreateViewModel", "PRISM.Adapters",
				"CasualCostumeChangeBehaviour", "CreateViewModel", 2,
				(void*)CasualCostumeChangeBehaviour_CreateViewModel_hook, CasualCostumeChangeBehaviour_CreateViewModel_orig);
			InstallWardrobeHooks();
		}

		void Install() {
			InstallOutfitHooks();
			ExtraSpreadVocals::Install();
			MvTools::Install();
			FocusFraming::Install();
			FocusCamera::Install();
			const char* e1 = getenv("SCSP_SOLO_UNLOCK");
			if (e1 && *e1 == '0') {
				g_enabled = false;
				Log("[v24] SCSP_SOLO_UNLOCK=0 -> vocal-separated unlock disabled, nothing installed");
				return;
			}
			const char* e2 = getenv("SCSP_SOLO_ALL");
			if (e2 && *e2 == '1') g_forceAll = true;
			const char* e3 = getenv("SCSP_SOLO_ALL_SONGS");
			if (e3 && *e3 == '1') g_allSongs = true;

			Log(std::format("[v27] installing solo unlock (master-field write + v24 detours): allSongs={} forceAll={} pid={}",
				g_allSongs ? 1 : 0, g_forceAll ? 1 : 0, GetCurrentProcessId()));

			int installed = 0;
			installed += HookAt("MusicData.get_IsLimitedVocalSeparatedLocked",
				MethodAddr("PRISM.Legacy.dll", "PRISM.Live", "MusicData", "get_IsLimitedVocalSeparatedLocked", 0),
				(void*)SoloLocked_get_hook, SoloLocked_get_orig) ? 1 : 0;
			installed += HookAt("MusicData.IsLimitedVocalSeparatedLocked",
				MethodAddr("PRISM.Legacy.dll", "PRISM.Live", "MusicData", "IsLimitedVocalSeparatedLocked", 1),
				(void*)SoloLocked_arg_hook, SoloLocked_arg_orig) ? 1 : 0;
			installed += HookAt("MusicData.CheckLimitedVocalSeparatedSatisfy",
				MethodAddr("PRISM.Legacy.dll", "PRISM.Live", "MusicData", "CheckLimitedVocalSeparatedSatisfy", 1),
				(void*)SoloSatisfy_music_hook, SoloSatisfy_music_orig) ? 1 : 0;
			installed += HookAt("MstSong.CheckLimitedVocalSeparatedSatisfy",
				MethodAddr("PRISM.Definitions.dll", "PRISM.Definitions", "MstSong", "CheckLimitedVocalSeparatedSatisfy", 0),
				(void*)SoloSatisfy_mst_hook, SoloSatisfy_mst_orig) ? 1 : 0;
			installed += HookAt("MstSong.get_IsSongPartsSolo",
				MethodAddr("PRISM.Definitions.dll", "PRISM.Definitions", "MstSong", "get_IsSongPartsSolo", 0),
				(void*)MstSong_get_IsSongPartsSolo_hook, MstSong_get_IsSongPartsSolo_orig) ? 1 : 0;
			installed += HookAt("MusicData.GetValidVocalSeparatedMode",
				MethodAddr("PRISM.Legacy.dll", "PRISM.Live", "MusicData", "GetValidVocalSeparatedMode", 0),
				(void*)MusicData_GetValidVocalSeparatedMode_hook, MusicData_GetValidVocalSeparatedMode_orig) ? 1 : 0;
			if (g_forceAll) {
				installed += HookAt("MusicData.get_IsAllCharacterVocalSeparated",
					MethodAddr("PRISM.Legacy.dll", "PRISM.Live", "MusicData", "get_IsAllCharacterVocalSeparated", 0),
					(void*)SoloAllCharas_hook, SoloAllCharas_orig) ? 1 : 0;
			}
			InstallLipHook(installed);   // [v29] lip-table fallback (signature-gated)
			InstallLiveAutoHooks(installed);
			Log(std::format("[v27] {} hook(s) installed", installed));
		}

		void Tick() {
			static int tries = 0;
			static int tableTries = 0;
			if (!g_installed) {
				if (++tries < 3) return;   // let the il2cpp domain settle first
				if (tries > 600) { g_installed = true; return; }
				if (!il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstSong"))
					return;
				g_installed = true;
				try { Install(); }
				catch (...) { Log("[v24] Install threw"); }
				try { DumpClassFieldsOnce(); }
				catch (...) { Log("[v24] DumpClassFieldsOnce threw"); }
				return;
			}
			if (g_tablesDumped && g_songsPatched) return;
			if (++tableTries > 3600) { g_tablesDumped = true; g_songsPatched = true; return; }
			if ((tableTries % 60) != 1) return;   // one probe per second, no busy loop
			if (!g_songsPatched) {
				try { PatchAllSongs(); }
				catch (...) { Log("[v26] PatchAllSongs threw"); }
			}
			if (!g_tablesDumped) {
				try { DumpPartsCharactersOnce(); }
				catch (...) { Log("[v24] DumpPartsCharactersOnce threw"); }
			}
		}
	}





	void MainThreadDispatcher_LateUpdate_hook(void* _this, void* method) {
		if (!g_saveAuditScanComplete) {
			g_saveAuditScanComplete = true;
			DumpSaveAuditMethodSignatures();
		}
		try {
			auto it = mainThreadTasks.begin();
			while (it != mainThreadTasks.end()) {
				try {
					bool result = (*it)();
					if (result) {
						it = mainThreadTasks.erase(it);
					}
					else {
						++it;
					}
				}
				catch (std::exception& e) {
					printf("MainThreadDispatcher Tasks Error: %s\n", e.what());
					it = mainThreadTasks.erase(it);
				}
			}
		}
		catch (std::exception& ex) {
			printf("MainThreadDispatcher Error: %s\n", ex.what());
		}
		OverrideAllTransforms();
		EventDates::TryDumpTable();  // [PATCH] v14 - master dump + one-shot "never ends" date patch
		RunwayDump::TryDumpMasters();  // [DIAG] v21 - one-shot runway master dump
		RunwaySceneScan::TickSceneScan();  // [DIAG] v23 - runway scene texture/TMP discovery
		ViewDiag::Tick();            // [DIAG] v15 - periodic viewMapping dumps
		SoloUnlock::Tick();          // [PATCH] v24 - unlock every song's 分唱/solo parts
		SoloUnlock::TickLiveAuto();  // [v42] file-driven live start
		SoloUnlock::MvTools::Tick();
		return HOOK_CAST_CALL(void, MainThreadDispatcher_LateUpdate)(_this, method);
	}

	// =====================================================================
	// [DIAG] v17 - unlock decision tracing.
	//   Records how many statuses the reply hooks force to isUnlocked_=true
	//   and lets CostumePartViewModel log what the UI actually sees while
	//   it builds its parts (incl. the raw status object it holds).  All
	//   lines go to unlock-diag.txt in the game root.
	// =====================================================================
	namespace UnlockDiag {
		int g_forcedCos = 0, g_forcedHair = 0, g_forcedAcc = 0;
		int g_trueCos = 0, g_trueHair = 0, g_trueAcc = 0;
		int g_partCalls = 0, g_partLogs = 0;
		int g_ctorLogs = 0, g_svcLogs = 0;
		int g_svcProbe = 0;
		// [PATCH] v20
		int g_accCtorLogs = 0, g_decide0Logs = 0, g_decide2Logs = 0, g_footLogs = 0;

		std::string objDesc(void* obj) {
			if (!obj) return "(null)";
			try {
				auto k = il2cpp_symbols::get_class_from_instance(obj);
				const char* ns = il2cpp_class_get_namespace(k);
				const char* nm = il2cpp_class_get_name(k);
				auto f = il2cpp_class_get_field_from_name(k, "isUnlocked_");
				const bool u = f ? il2cpp_symbols::read_field<bool>(obj, f) : false;
				return std::format("{}.{}(isUnlocked_={})", ns && *ns ? ns : "?", nm ? nm : "?", u ? 1 : 0);
			}
			catch (...) { return "(err)"; }
		}

		int objId(void* obj) {
			if (!obj) return 0;
			try {
				auto k = il2cpp_symbols::get_class_from_instance(obj);
				for (const char* name : { "get_MstCostumeId", "get_MstHairstyleId", "get_MstAccessoryId", "get_Id" }) {
					auto m = il2cpp_class_get_method_from_name(k, name, 0);
					if (m && m->methodPointer) {
						return reinterpret_cast<int(*)(void*)>(m->methodPointer)(obj);
					}
				}
			}
			catch (...) {}
			return 0;
		}

		// [DIAG+PATCH] v18 - dump the cached costume service list contents and
		// force every item's isUnlocked_ to true in place.
		void DumpAndForceList(void* list, const char* label) {
			if (!list) { ViewDiag::appendLog("unlock-diag.txt", std::format("cached {} list=null", label)); return; }
			int total = 0, unlockedBefore = 0;
			std::string lockedSamples;
			il2cpp_symbols::iterate_IEnumerable(list, [&](void* item) {
				total++;
				auto k = il2cpp_symbols::get_class_from_instance(item);
				auto f = il2cpp_class_get_field_from_name(k, "isUnlocked_");
				const bool u = f ? il2cpp_symbols::read_field<bool>(item, f) : false;
				if (u) { unlockedBefore++; return; }
				if (lockedSamples.size() < 220 && total < 2000) lockedSamples += std::format(" [{} {}]", objId(item), objDesc(item));
				if (f) il2cpp_symbols::write_field(item, f, true);
			});
			ViewDiag::appendLog("unlock-diag.txt", std::format("cached {} total={} unlockedBefore={} lockedSamples:{}", label, total, unlockedBefore, lockedSamples));
		}
	}

	// [PATCH] __OBSOLETE_HOOK__ guard removed - THIS IS THE REAL UNLOCK.
	// checkAndAddCostume() writes isUnlocked_ = true on every CostumeStatus the client
	// receives, and the GetCostumeListReply_get_* hooks below feed it the whole list.
	void checkAndAddCostume(int key, void* value) {
		static auto CostumeStatus_klass = il2cpp_symbols::get_class("PRISM.Module.Networking.dll",
			"PRISM.Module.Networking.Stub.Status", "CostumeStatus");
		static auto HairstyleStatus_klass = il2cpp_symbols::get_class("PRISM.Module.Networking.dll",
			"PRISM.Module.Networking.Stub.Status", "HairstyleStatus");
		static auto AccessoryStatus_klass = il2cpp_symbols::get_class("PRISM.Module.Networking.dll",
			"PRISM.Module.Networking.Stub.Status", "AccessoryStatus");
		auto value_klass = il2cpp_symbols::get_class_from_instance(value);

#define unlockAndAddToMap(klass, cacheMap, tag) \
		static auto klass##_isUnlocked_field = il2cpp_class_get_field_from_name(klass, "isUnlocked_"); \
		if (il2cpp_symbols::read_field<bool>(value, klass##_isUnlocked_field)) UnlockDiag::g_true##tag++; \
		else UnlockDiag::g_forced##tag++; \
		il2cpp_symbols::write_field(value, klass##_isUnlocked_field, true); \
		cacheMap.emplace(key, value)

		if (value_klass == CostumeStatus_klass) {
			// wprintf(L"dic_int_ICostumeStatus_add: this: %p, key: %d\n", _this, key);
			unlockAndAddToMap(CostumeStatus_klass, cacheDressMap, Cos);
		}
		else if (value_klass == HairstyleStatus_klass) {
			if (g_unlock_all_headwear) {
				unlockAndAddToMap(HairstyleStatus_klass, cacheHairMap, Hair);
			}
		}
		else if (value_klass == AccessoryStatus_klass) {
			if (g_unlock_all_headwear) {
				unlockAndAddToMap(AccessoryStatus_klass, cacheAccessoryMap, Acc);
			}
		}
	}

	HOOK_ORIG_TYPE dic_int_ICostumeStatus_add_orig;
	void dic_int_ICostumeStatus_add_hook(void* _this, int key, void* value, MethodInfo* method) {  // 添加服装到缓存表(失效)
		if ((g_unlock_all_dress || g_allow_use_tryon_costume) && confirmationingModel) checkAndAddCostume(key, value);
		return HOOK_CAST_CALL(void, dic_int_ICostumeStatus_add)(_this, key, value, method);
	}

	void checkCostumeListReply(void* _this, void* ret, const char* costumeIdFieldName) {
		if (g_unlock_all_dress || g_allow_use_tryon_costume) {
			static auto GetCostumeListReply_klass = il2cpp_symbols::get_class("PRISM.Module.Networking.dll",
				"PRISM.Module.Networking.Stub.Api", "GetCostumeListReply");
			auto this_klass = il2cpp_symbols::get_class_from_instance(_this);

			if (this_klass == GetCostumeListReply_klass) {
				void* CostumeStatus_klass = NULL;
				FieldInfo* mstCostumeId_field;
				int itemCount = 0;

				if (ret) {
					Utils::CSListEditor retList(ret);
					for (auto i : retList) {
						if (CostumeStatus_klass == NULL) {
							CostumeStatus_klass = il2cpp_symbols::get_class_from_instance(i);
							mstCostumeId_field = il2cpp_class_get_field_from_name(CostumeStatus_klass, costumeIdFieldName);
						}
						const auto mstCostumeId = il2cpp_symbols::read_field<int>(i, mstCostumeId_field);
						checkAndAddCostume(mstCostumeId, i);
						itemCount++;
					}
				}
				ViewDiag::appendLog("unlock-diag.txt", std::format(
					"reply-list field={} items={} forced(cos/hair/acc)={}/{}/{} alreadyTrue={}/{}/{}",
					costumeIdFieldName, itemCount,
					UnlockDiag::g_forcedCos, UnlockDiag::g_forcedHair, UnlockDiag::g_forcedAcc,
					UnlockDiag::g_trueCos, UnlockDiag::g_trueHair, UnlockDiag::g_trueAcc));
			}
		}
	}

	HOOK_ORIG_TYPE GetCostumeListReply_get_CostumeList_orig;
	void* GetCostumeListReply_get_CostumeList_hook(void* _this) {  // 添加服装到缓存表
		auto ret = HOOK_CAST_CALL(void*, GetCostumeListReply_get_CostumeList)(_this);
		try { SoloUnlock::AddWetSwimsuitEntries(ret); } catch (...) {}
		checkCostumeListReply(_this, ret, "mstCostumeId_");
		return ret;
	}

	// The first registered auto getter
	HOOK_ORIG_TYPE GetCostumeListReply_get_HairstyleList_orig;
	void* GetCostumeListReply_get_HairstyleList_hook(void* _this) {  // 添加服装到缓存表
		auto ret = HOOK_CAST_CALL(void*, GetCostumeListReply_get_HairstyleList)(_this);
		checkCostumeListReply(_this, ret, "mstHairstyleId_");
		return ret;
	}

	HOOK_ORIG_TYPE GetCostumeListReply_get_AccessoryList_orig;
	void* GetCostumeListReply_get_AccessoryList_hook(void* _this) {  // 添加服装到缓存表
		auto ret = HOOK_CAST_CALL(void*, GetCostumeListReply_get_AccessoryList)(_this);
		checkCostumeListReply(_this, ret, "mstAccessoryId_");
		return ret;
	}
	// [PATCH] #endif removed (matching the #ifdef __OBSOLETE_HOOK__ that was deleted above)

	// [DIAG] v17 - what the costume-change UI sees per part.
	// [PATCH] v18 - accessory parts (2..7) are forced to Unlocked for display.
	// (v18's cache-service probe was removed in v19: invoking those service
	//  methods through raw method pointers crashed the client.)
	HOOK_ORIG_TYPE CostumePartViewModel_getStatus_orig;
	int CostumePartViewModel_getStatus_hook(void* _this, bool isUnlocked, void* unlockableIds) {
		const auto ret = HOOK_CAST_CALL(int, CostumePartViewModel_getStatus)(_this, isUnlocked, unlockableIds);
		int out_ret = ret;
		try {
			static auto part_klass = ViewDiag::find_class_anywhere("PRISM.Adapters.CostumeChange", "CostumePartViewModel");
			static auto type_field = part_klass ? il2cpp_class_get_field_from_name((Il2CppClass*)part_klass, "CostumePartType") : nullptr;
			static auto isDefault_field = part_klass ? il2cpp_class_get_field_from_name((Il2CppClass*)part_klass, "IsDefault") : nullptr;
			static auto raw_field = part_klass ? il2cpp_class_get_field_from_name((Il2CppClass*)part_klass, "rawStatus") : nullptr;
			static auto master_field = part_klass ? il2cpp_class_get_field_from_name((Il2CppClass*)part_klass, "Master") : nullptr;
			const int partType = type_field ? il2cpp_symbols::read_field<int>(_this, type_field) : -1;
			if (ret != 0 && partType >= 2 && partType <= 7) out_ret = 0;
			const int callNo = UnlockDiag::g_partCalls++;
			const bool interesting = ret != 0;   // 1=NotDressOrdered 2=Unlockable 3=Locked
			if (UnlockDiag::g_partLogs < 800 || (interesting && UnlockDiag::g_partLogs < 6000)) {
				UnlockDiag::g_partLogs++;
				const bool isDefault = isDefault_field ? il2cpp_symbols::read_field<bool>(_this, isDefault_field) : false;
				void* raw = raw_field ? il2cpp_symbols::read_field<void*>(_this, raw_field) : nullptr;
				void* master = master_field ? il2cpp_symbols::read_field<void*>(_this, master_field) : nullptr;
				ViewDiag::appendLog("unlock-diag.txt", std::format(
					"part#{} type={} unlockedArg={} status={} forced={} isDefault={} id={} raw={}",
					callNo, partType, isUnlocked ? 1 : 0, ret, out_ret, isDefault ? 1 : 0,
					UnlockDiag::objId(master), UnlockDiag::objDesc(raw)));
			}
		}
		catch (...) {}
		return out_ret;
	}

	// [DIAG] v18/v19 - the cached-service probe (DumpAndForceList) is currently
	// NOT called because invoking the service methods crashed the client.


	// [DIAG] v17 - fallback probe: the costume part .ctor (5 params) directly.
	HOOK_ORIG_TYPE CostumePartViewModel_ctor5_orig;
	void CostumePartViewModel_ctor5_hook(void* _this, void* status, int characterId, int defaultCostumeId, void* unlockableIds, bool isAllDressOrdered) {
		HOOK_CAST_CALL(void, CostumePartViewModel_ctor5)(_this, status, characterId, defaultCostumeId, unlockableIds, isAllDressOrdered);
		try {
			if (UnlockDiag::g_ctorLogs < 40) {
				UnlockDiag::g_ctorLogs++;
				const int sid = UnlockDiag::objId(status);
				void* cached = nullptr;
				{
					auto it = cacheDressMap.find(sid);
					if (it != cacheDressMap.end()) cached = it->second;
				}
				ViewDiag::appendLog("unlock-diag.txt", std::format(
					"ctor5 #{} status={} id={} ptrMatchesCache={} isAllDressOrdered={} charId={} defaultId={}",
					UnlockDiag::g_ctorLogs, UnlockDiag::objDesc(status), sid,
					(cached && cached == status) ? 1 : 0, isAllDressOrdered ? 1 : 0, characterId, defaultCostumeId));
			}
		}
		catch (...) {}
		return;
	}

	// [PATCH] v20 - accessory parts (CostumePartType 2..7) are constructed from
	// an accessory status whose isUnlocked flag reads false, so their Status
	// field starts as Unlockable/Locked and the costume-change footer shows the
	// "解放" (unlock) button instead of "決定".  We force the field to 0
	// (Unlocked) right after construction so every reader - icon badges, the
	// footer button, decide checks - sees the part as unlocked.
	HOOK_ORIG_TYPE CostumePartViewModel_ctorAcc_orig;
	void CostumePartViewModel_ctorAcc_hook(void* _this, void* status, void* defaultAccessoryIds, void* unlockableAccessoryIds) {
		HOOK_CAST_CALL(void, CostumePartViewModel_ctorAcc)(_this, status, defaultAccessoryIds, unlockableAccessoryIds);
		try {
			static auto part_klass = ViewDiag::find_class_anywhere("PRISM.Adapters.CostumeChange", "CostumePartViewModel");
			static auto type_field = part_klass ? il2cpp_class_get_field_from_name((Il2CppClass*)part_klass, "CostumePartType") : nullptr;
			static auto status_field = part_klass ? il2cpp_class_get_field_from_name((Il2CppClass*)part_klass, "Status") : nullptr;
			const int partType = type_field ? il2cpp_symbols::read_field<int>(_this, type_field) : -1;
			const int st = status_field ? il2cpp_symbols::read_field<int>(_this, status_field) : 0;
			if (status_field && partType >= 2 && partType <= 7 && st != 0) {
				il2cpp_symbols::write_field(_this, status_field, 0);
				if (UnlockDiag::g_accCtorLogs < 60) {
					UnlockDiag::g_accCtorLogs++;
					ViewDiag::appendLog("unlock-diag.txt", std::format(
						"ctorAcc #{} type={} status={}->0 id={} raw={}",
						UnlockDiag::g_accCtorLogs, partType, st,
						UnlockDiag::objId(status), UnlockDiag::objDesc(status)));
				}
			}
		}
		catch (...) {}
		return;
	}

	// =====================================================================
	// [PATCH] Master row dump v5 - ZERO I/O in the hot path.
	//
	//   v4 wrote one file line per getter call, which produced 182 MB /
	//   4.2 M lines and made the idol list screen hang forever.  v5 only
	//   records *distinct* values in memory and dumps the contiguous
	//   MstProduceIdol row array as raw bytes, once every 64 KB of newly
	//   discovered range.  Total disk traffic stays around 25 MB and no
	//   file is ever touched from inside a getter that the UI calls in a
	//   loop.
	// =====================================================================
	namespace MasterDump {
		std::mutex g_mtx;
		std::set<std::string> g_seen;        // dedupe key "what:v=N"
		std::set<int> g_idolIds;             // every distinct MstIdolId
		std::set<int> g_rowIds;              // every distinct Id
		void* g_lo = nullptr;                // lowest row address seen
		void* g_hi = nullptr;                // highest row address seen
		size_t g_dumped = 0;                 // range already written out

		// Record a distinct value.  Returns true if it is new.
		bool Note(const char* what, bool isIdolId, int value) {
			if (value <= 0) return false;
			std::lock_guard<std::mutex> lk(g_mtx);
			char key[80];
			snprintf(key, sizeof(key), "%s:v=%d", what, value);
			if (!g_seen.insert(key).second) return false;
			(isIdolId ? g_idolIds : g_rowIds).insert(value);
			std::ofstream f("master-dump.txt", std::ios::app);
			if (f.is_open()) f << what << " v=" << value << "\n";
			return true;
		}

		// Track the row address.  Returns true when the discovered range
		// grew by at least 64 KB since the last dump (so DumpRows is due).
		bool Track(void* row) {
			if (!row) return false;
			const uintptr_t r = (uintptr_t)row;
			std::lock_guard<std::mutex> lk(g_mtx);
			const uintptr_t lo = (uintptr_t)g_lo;
			const uintptr_t hi = (uintptr_t)g_hi;
			if (!g_lo || r < lo) g_lo = row;
			if (!g_hi || r > hi) g_hi = row;
			if (!g_lo || !g_hi) return false;
			const uintptr_t nlo = (uintptr_t)g_lo;
			const uintptr_t nhi = (uintptr_t)g_hi;
			if (nhi <= nlo) return false;
			const size_t span = (size_t)(nhi - nlo);
			if (span >= g_dumped + (64u << 10)) {
				g_dumped = span;
				return true;
			}
			return false;
		}

		// Write the discovered row array as raw bytes (capped at 4 MB).
		void DumpRows() {
			void* lo = nullptr;
			size_t n = 0;
			{
				std::lock_guard<std::mutex> lk(g_mtx);
				if (!g_lo || !g_hi) return;
				const uintptr_t nlo = (uintptr_t)g_lo;
				const uintptr_t nhi = (uintptr_t)g_hi;
				if (nhi <= nlo) return;
				lo = g_lo;
				n = (size_t)(nhi - nlo) + 1024;
				const size_t CAP = 4u << 20;
				if (n > CAP) n = CAP;
			}
			std::ofstream f("master-rows.bin", std::ios::binary | std::ios::trunc);
			if (f.is_open()) {
				f.write((const char*)lo, (std::streamsize)n);
				f.flush();
			}
		}
	}

	// =====================================================================
	// [PATCH] v6 - targeted master row dump.
	//
	//   Adding a produce-idol entry for a collab character (378001 ..) makes
	//   the client reject the WHOLE reply with ErrorCode[BF65431C], which is
	//   the client's "this field does not match my own master" check (the
	//   same code the costume work hit when CostumeType was wrong).
	//
	//   So the real values have to come from the master row.  This dumps the
	//   raw bytes of the MstProduceIdol object for a few MstIdolId values
	//   whose "group" (the reply's f3.f1 / f22.f2) is known from real server
	//   data: 101 -> 1, 201 -> 2, 301 -> 3.  Diffing those against 378/379/
	//   383 shows which field carries the group, and what it is for the
	//   collab characters.
	// =====================================================================
	namespace MasterRowDump {
		std::mutex g_mtx;
		std::map<int, int> g_count;

		bool wanted(int idolId) {
			switch (idolId) {
			case 101: case 102: case 201: case 202: case 301: case 302:
			case 378: case 379: case 380: case 381: case 383: case 484:
				return true;
			default:
				return false;
			}
		}

		// at most 3 objects per MstIdolId (the variants)
		bool ShouldDump(int idolId) {
			if (!wanted(idolId)) return false;
			std::lock_guard<std::mutex> lk(g_mtx);
			int& c = g_count[idolId];
			if (c >= 3) return false;
			++c;
			return true;
		}

		void Dump(void* obj, int idolId) {
			std::ofstream f("master-rows2.txt", std::ios::app);
			if (!f.is_open()) return;
			f << "=== MstIdolId " << idolId << " ptr=" << obj << "\n";
			const unsigned char* p = (const unsigned char*)obj;
			for (int i = 0; i < 256; i += 16) {
				char line[160];
				int n = snprintf(line, sizeof(line), "  +%03d ", i);
				char ascii[17];
				ascii[16] = 0;
				for (int j = 0; j < 16; ++j) {
					const unsigned char c = p[i + j];
					n += snprintf(line + n, sizeof(line) - n, "%02X ", c);
					ascii[j] = (c >= 32 && c < 127) ? (char)c : '.';
				}
				snprintf(line + n, sizeof(line) - n, " %s", ascii);
				f << line << "\n";
			}
			f.flush();
		}
	}

	// =====================================================================
	// [PATCH] v7 - limited-time gate bypass + master field dump.
	//
	//   The collab characters (78..89) and their produce idols (378xxx..389xxx)
	//   are "limited time" (期間限定) content.  The client refuses any reply
	//   entry that points at them with ErrorCode[BF65431C] because the period
	//   is over - this is why adding their P cards crashed the character list.
	//
	//   The master rows expose IsLimitedTimeUnlock / UnlockPremise /
	//   DressOrderBeginDate (confirmed in global-metadata.dat).  The old mod
	//   NOP'ed the check at a fixed RVA (revertgate 0x03DCA0E9) which no longer
	//   matches, so instead we force the flag OFF on every master row that has
	//   it - build independent.
	// =====================================================================
#define LIMITED_TIME_GATE_HOOK(klass) \
	HOOK_ORIG_TYPE klass##_get_IsLimitedTimeUnlock_orig; \
	bool klass##_get_IsLimitedTimeUnlock_hook(void* _this) { \
		(void)HOOK_CAST_CALL(bool, klass##_get_IsLimitedTimeUnlock)(_this); \
		return false; \
	}

	LIMITED_TIME_GATE_HOOK(MstCostume)
	LIMITED_TIME_GATE_HOOK(MstHairstyle)
	LIMITED_TIME_GATE_HOOK(MstAccessory)
	LIMITED_TIME_GATE_HOOK(MstProduceIdol)
	LIMITED_TIME_GATE_HOOK(MstIdol)
	LIMITED_TIME_GATE_HOOK(MstCharacterInfo)

	// dump the method names of the interesting master classes (once)
	void DumpMasterFields() {
		static const char* kDump[] = { "MstProduceIdol", "MstIdol", "MstCharacterInfo", "MstCostume", "MstAccessory" };
		std::ofstream f("mst-fields.txt", std::ios::app);
		if (!f.is_open()) return;
		for (const char* cn : kDump) {
			f << "=== " << cn << " methods ===\n";
			auto k = il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", cn);
			if (!k) { f << "  (class not found)\n"; continue; }
			void* iter = nullptr;
			while (auto mi = il2cpp_class_get_methods(k, &iter)) {
				const char* mn = il2cpp_method_get_name(mi);
				f << "  " << (mn ? mn : "?") << " /" << il2cpp_method_get_param_count(mi) << "\n";
			}
		}
		// [PATCH] v8 - the networking side (error handling + the reply entry type)
		struct NetType { const char* dll; const char* ns; const char* cls; };
		static const NetType kNet[] = {
			{ "PRISM.Module.Networking.dll", "PRISM.Module.Networking", "ErrorHandler" },
			{ "PRISM.Module.Networking.dll", "PRISM.Module.Networking.Stub.Status", "ProduceIdolStatus" },
		};
		for (const auto& nt : kNet) {
			f << "=== " << nt.cls << " methods ===\n";
			auto k = il2cpp_symbols_logged::get_class(nt.dll, nt.ns, nt.cls);
			if (!k) { f << "  (class not found)\n"; continue; }
			void* iter = nullptr;
			while (auto mi = il2cpp_class_get_methods(k, &iter)) {
				const char* mn = il2cpp_method_get_name(mi);
				f << "  " << (mn ? mn : "?") << " /" << il2cpp_method_get_param_count(mi) << "\n";
			}
		}
		f.flush();
	}

	// =====================================================================
	// [PATCH] v8 - dump the master field VALUES of a few MstProduceIdol rows.
	//
	//   Adding a produce-idol entry for a collab character (378001 ..) makes the
	//   client reject the whole reply (ErrorCode[BF65431C]).  MstProduceIdol has
	//   no IsLimitedTimeUnlock field, so the check is on one of its real fields.
	//   Dumping the getters of a working row (301/302, type 3) and of the collab
	//   rows (378/379/381, whatever type they really are) shows the difference.
	// =====================================================================
	namespace MasterFieldDump {
		std::mutex g_mtx;
		std::set<int> g_done;

		bool wanted(int idolId) {
			switch (idolId) {
			case 202: case 301: case 302: case 378: case 379: case 381: case 484:
				return true;
			default:
				return false;
			}
		}

		bool ShouldDump(int idolId) {
			if (!wanted(idolId)) return false;
			std::lock_guard<std::mutex> lk(g_mtx);
			return g_done.insert(idolId).second;
		}

		void Dump(void* obj, int idolId) {
			// only real MstProduceIdol instances (compare by class NAME; the
			// class pointer from get_class() is not the same instance-cache one)
			auto inst = il2cpp_symbols::get_class_from_instance(obj);
			if (!inst) return;
			const char* clsName = il2cpp_class_get_name(inst);
			if (!clsName || strcmp(clsName, "MstProduceIdol") != 0) return;
			auto klass = inst;

			std::ofstream f("mst-values.txt", std::ios::app);
			if (!f.is_open()) return;
			f << "=== MstIdolId " << idolId << " ===\n";

			static const char* kIntGetters[] = {
				"get_Id", "get_ProduceIdolType", "get_MstIdolId", "get_InitialStar",
				"get_InitialVocal", "get_InitialDance", "get_InitialVisual", "get_InitialMental",
				"get_LimitVocal", "get_LimitDance", "get_LimitVisual", "get_LimitMental",
				"get_MaxLevelVocal", "get_MaxLevelDance", "get_MaxLevelVisual", "get_MaxLevelMental",
				"get_Attribute", "get_MstLiveCenterEffectId", "get_MstLiveSkillId",
				"get_LimitBreakRecipeProductId", "get_EvolutionRecipeGroupId",
				"get_GashaVoiceMstVoiceResourceId", "get_GashaSeMstVoiceResourceId",
				"get_SignPositionIndex",
			};
			for (const char* gn : kIntGetters) {
				auto mi = il2cpp_class_get_method_from_name(klass, gn, 0);
				if (!mi || !mi->methodPointer) { f << "  " << gn << " : (missing)\n"; continue; }
				const int v = reinterpret_cast<int(*)(void*)>(mi->methodPointer)(obj);
				f << "  " << gn << " = " << v << "\n";
			}

			// get_ReleaseDate returns a DateTime (one 8-byte ulong) -> RAX on x64
			auto rd = il2cpp_class_get_method_from_name(klass, "get_ReleaseDate", 0);
			if (rd && rd->methodPointer) {
				const long long v = reinterpret_cast<long long(*)(void*)>(rd->methodPointer)(obj);
				f << "  get_ReleaseDate(ticks) = " << v << "\n";
			}

			auto nameM = il2cpp_class_get_method_from_name(klass, "get_Name", 0);
			if (nameM && nameM->methodPointer) {
				auto s = reinterpret_cast<Il2CppString * (*)(void*)>(nameM->methodPointer)(obj);
				if (s) f << "  get_Name = " << utility::conversions::to_utf8string(std::wstring(s->start_char)) << "\n";
			}
			f.flush();
		}
	}

	// =====================================================================
	// [PATCH] v9 - capture the client's own error report.
	//
	//   Everything points at the client rejecting the reply during its own
	//   validation (ErrorCode[BF65431C] -> PRISM.Global._systemReset ->
	//   Limelight SoftReset).  PRISM.Module.Networking.ErrorHandler is the class
	//   that turns a failure into that error, so hooking it prints the real
	//   reason (class + ToString + raw bytes of the argument).
	// =====================================================================
	HOOK_ORIG_TYPE ErrorHandler_Handle_orig;
	void* ErrorHandler_Handle_hook(void* _this, void* arg, MethodInfo* method) {
		try {
			std::ofstream f("errhandler.txt", std::ios::app);
			if (f.is_open() && arg) {
				auto k = il2cpp_symbols::get_class_from_instance(arg);
				const char* kn = k ? il2cpp_class_get_name(k) : "?";
				f << "=== ErrorHandler.Handle arg class=" << (kn ? kn : "?") << "\n";
				if (k) {
					auto ts = il2cpp_class_get_method_from_name(k, "ToString", 0);
					if (ts && ts->methodPointer) {
						auto s = reinterpret_cast<Il2CppString * (*)(void*)>(ts->methodPointer)(arg);
						if (s) f << "  ToString = " << utility::conversions::to_utf8string(std::wstring(s->start_char)) << "\n";
					}
				}
				const unsigned char* p = (const unsigned char*)arg;
				for (int i = 0; i < 128; i += 16) {
					char line[160];
					int n = snprintf(line, sizeof(line), "  +%03d ", i);
					char ascii[17];
					ascii[16] = 0;
					for (int j = 0; j < 16; ++j) {
						const unsigned char c = p[i + j];
						n += snprintf(line + n, sizeof(line) - n, "%02X ", c);
						ascii[j] = (c >= 32 && c < 127) ? (char)c : '.';
					}
					snprintf(line + n, sizeof(line) - n, " %s", ascii);
					f << line << "\n";
				}
				f.flush();
			}
		}
		catch (...) {}
		return HOOK_CAST_CALL(void*, ErrorHandler_Handle)(_this, arg, method);
	}

	HOOK_ORIG_TYPE MstProduceIdol_get_Id_orig;
	int MstProduceIdol_get_Id_hook(void* _this) {
		int v = HOOK_CAST_CALL(int, MstProduceIdol_get_Id)(_this);
		if (v > 0) {
			if (MasterDump::Note("get_Id", false, v) || MasterDump::Track(_this)) {
				MasterDump::DumpRows();
			}
		}
		return v;
	}

	HOOK_ORIG_TYPE MstProduceIdol_get_MstIdolId_orig;
	int MstProduceIdol_get_MstIdolId_hook(void* _this) {
		int v = HOOK_CAST_CALL(int, MstProduceIdol_get_MstIdolId)(_this);
		if (v > 0) {
			// [PATCH] v6 targeted row dump (see MasterRowDump above)
			if (MasterRowDump::ShouldDump(v)) MasterRowDump::Dump(_this, v);
			// [PATCH] v8 field values (see MasterFieldDump above)
			if (MasterFieldDump::ShouldDump(v)) MasterFieldDump::Dump(_this, v);
			if (MasterDump::Note("get_MstIdolId", true, v) || MasterDump::Track(_this)) {
				MasterDump::DumpRows();
			}
		}
		return v;
	}

	HOOK_ORIG_TYPE MstProduceIdol_set_Id_orig;
	HOOK_ORIG_TYPE MstProduceIdol_set_MstIdolId_orig;
	void MstProduceIdol_set_Id_hook(void* _this, int value) {
		HOOK_CAST_CALL(void, MstProduceIdol_set_Id)(_this, value);
		if (value > 0) {
			if (MasterDump::Note("set_Id", false, value) || MasterDump::Track(_this)) {
				MasterDump::DumpRows();
			}
		}
	}
	void MstProduceIdol_set_MstIdolId_hook(void* _this, int value) {
		HOOK_CAST_CALL(void, MstProduceIdol_set_MstIdolId)(_this, value);
		if (value > 0) {
			if (MasterDump::Note("set_MstIdolId", true, value) || MasterDump::Track(_this)) {
				MasterDump::DumpRows();
			}
		}
	}

	HOOK_ORIG_TYPE LiveMVUnitConfirmationModel_ctor_orig;
	void LiveMVUnitConfirmationModel_ctor_hook(void* _this, void* musicData, void* saveData, void* unitListReply, void* costumeService, void* autoCoordinateFlag) {
		MstCostumeSnapshot::ResetAllRecords();
		HOOK_CAST_CALL(void, LiveMVUnitConfirmationModel_ctor)(_this, musicData, saveData, unitListReply, costumeService, autoCoordinateFlag);
		return;

		//confirmationingModel = true;
		//cacheDressMap.clear();
		//cacheHairMap.clear();
		//cacheAccessoryMap.clear();
		//
		//HOOK_CAST_CALL(void, LiveMVUnitConfirmationModel_ctor)(_this, musicData, saveData, unitListReply, costumeService);
		//confirmationingModel = false;
		//return;
	}

	HOOK_ORIG_TYPE RunwayUnitConfirmationModel_ctor_orig;
	void RunwayUnitConfirmationModel_ctor_hook(void* _this, int eventId, int stageId, void* saveData, void* unitListReply, void* costumeService, void* historyReply) {
		RunwayDump::g_lastEventId = eventId;   // [DIAG] v22
		MstCostumeSnapshot::ResetAllRecords();
		try {
			if (UnlockDiag::g_svcLogs < 4) {
				UnlockDiag::g_svcLogs++;
				ViewDiag::appendLog("unlock-diag.txt", std::format(
					"runway-model#{} ctor: svcClass={} eventId={} stageId={}",
					UnlockDiag::g_svcLogs, UnlockDiag::objDesc(costumeService), eventId, stageId));
			}
		}
		catch (...) {}
		HOOK_CAST_CALL(void, RunwayUnitConfirmationModel_ctor)(_this, eventId, stageId, saveData, unitListReply, costumeService, historyReply);
		return;
	}

	void updateSwayStringPoint(void* _this) {
		if (!g_enable_chara_param_edit) return;

		static auto SwayString_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "PRISM", "SwayString");
		static auto swayType_field = il2cpp_class_get_field_from_name(SwayString_klass, "swayType");
		static auto swaySubType_field = il2cpp_class_get_field_from_name(SwayString_klass, "swaySubType");
		static auto forceParam_field = il2cpp_class_get_field_from_name(SwayString_klass, "forceParam");

		static auto SetTest = reinterpret_cast<void (*)(void*, int swayType, float bendStrength, float baseGravity, float inertiaMoment, float airResistance)>(
			il2cpp_symbols::get_method_pointer("PRISM.Legacy.dll", "PRISM", "SwayString", "SetupForEditor", 5)
			);
		static auto SetRate = reinterpret_cast<void (*)(void*, float)>(
			il2cpp_symbols::get_method_pointer("PRISM.Legacy.dll", "PRISM", "SwayString", "SetRate", 1)
			);
		static auto GetRate = reinterpret_cast<float (*)(void*)>(
			il2cpp_symbols::get_method_pointer("PRISM.Legacy.dll", "PRISM", "SwayString", "GetRate", 0)
			);

		static std::unordered_set<int> targetTypes{ 0x7, 0x8 };
		const auto swayType = il2cpp_symbols::read_field<int>(_this, swayType_field);
		const auto swaySubType = il2cpp_symbols::read_field<int>(_this, swaySubType_field);
		if (!charaSwayStringOffset.contains(swayType)) return;
		const auto& currConfig = charaSwayStringOffset[swayType];
		if (!currConfig.isEdited()) return;

		const auto rate = GetRate(_this);
		SetRate(_this, rate + currConfig.rate);

		auto forceParam = il2cpp_field_get_value_object(forceParam_field, _this);
		int currIndex = 0;
		il2cpp_symbols::iterate_IEnumerable(forceParam, [&](void* param) {
			if (currIndex == swayType) {
				if (!param) {
					// printf("Invalid param.\n");
					return;
				}
				static auto forceParam_klass = il2cpp_symbols::get_class_from_instance(param);
				static auto bendStrength_field = il2cpp_class_get_field_from_name(forceParam_klass, "bendStrength");
				static auto baseGravity_field = il2cpp_class_get_field_from_name(forceParam_klass, "baseGravity");
				static auto inertiaMoment_field = il2cpp_class_get_field_from_name(forceParam_klass, "inertiaMoment");
				static auto airResistance_field = il2cpp_class_get_field_from_name(forceParam_klass, "airResistance");
				static auto deformResistance_field = il2cpp_class_get_field_from_name(forceParam_klass, "deformResistance");

				const auto bendStrength = il2cpp_symbols::read_field<float>(param, bendStrength_field);
				const auto baseGravity = il2cpp_symbols::read_field<float>(param, baseGravity_field);
				const auto inertiaMoment = il2cpp_symbols::read_field<float>(param, inertiaMoment_field);
				const auto airResistance = il2cpp_symbols::read_field<float>(param, airResistance_field);
				const auto deformResistance = il2cpp_symbols::read_field<float>(param, deformResistance_field);

				printf("SwayString original: swayType: %d, swaySubType: %d, rate: %f, bendStrength: %f, baseGravity: %f, "
					"inertiaMoment: %f, airResistance: %f, deformResistance: %f\n",
					swayType, swaySubType, rate, bendStrength, baseGravity, inertiaMoment, airResistance, deformResistance);

				il2cpp_symbols::write_field(param, bendStrength_field, bendStrength + currConfig.P_bendStrength);
				il2cpp_symbols::write_field(param, baseGravity_field, baseGravity + currConfig.P_baseGravity);
				il2cpp_symbols::write_field(param, inertiaMoment_field, inertiaMoment + currConfig.P_inertiaMoment);
				il2cpp_symbols::write_field(param, airResistance_field, airResistance + currConfig.P_airResistance);
				il2cpp_symbols::write_field(param, deformResistance_field, deformResistance + currConfig.P_deformResistance);
			}

			currIndex++;
			});
	}

	HOOK_ORIG_TYPE SwayString_SetupPoint_orig;
	void SwayString_SetupPoint_hook(void* _this) {
		if (g_enable_chara_param_edit) {
			static auto SwayString_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "PRISM", "SwayString");
			auto this_klass = il2cpp_symbols::get_class_from_instance(_this);
			if (this_klass == SwayString_klass) {
				updateSwayStringPoint(_this);
			}
		}
		HOOK_CAST_CALL(void, SwayString_SetupPoint)(_this);
	}

	HOOK_ORIG_TYPE LiveMVUnit_GetMemberChangeRequestData_orig;
	void* LiveMVUnit_GetMemberChangeRequestData_hook(void* _this, int position, void* idol, int exchangePosition) {
		if (g_allow_same_idol) {  // 此方法已过时
			exchangePosition = -1;
		}
		return HOOK_CAST_CALL(void*, LiveMVUnit_GetMemberChangeRequestData)(_this, position, idol, exchangePosition);
	}

	int slotNewCount = 0;
	bool settingLiveIdolSlot = false;
	void* lastIdol = NULL;

	HOOK_ORIG_TYPE MvUnitSlotGenerator_NewMvUnitSlot_orig;
	void* MvUnitSlotGenerator_NewMvUnitSlot_hook(int slot, void* idol, void* method) {
		if (g_allow_same_idol && settingLiveIdolSlot) {
			if (slotNewCount >= 1) {
				printf("catch exchange.\n");
				idol = lastIdol;
			}
			else {
				slotNewCount++;
				lastIdol = idol;
			}
		}
		return HOOK_CAST_CALL(void*, MvUnitSlotGenerator_NewMvUnitSlot)(slot, idol, method);
	}

	//bool checkMusicDataSatisfy(void* _this, void* unit, int pos = -1) {
	//	static auto musicData_klass = il2cpp_symbols_logged::get_class("PRISM.Legacy.dll", "PRISM.Live", "MusicData");
	//	static auto master_klass = il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstSong");
	//
	//	static auto masterData_field = il2cpp_symbols_logged::il2cpp_class_get_field_from_name(musicData_klass, "<Master>k__BackingField");
	//	static auto isSongParts_field = il2cpp_symbols_logged::il2cpp_class_get_field_from_name(master_klass, "<IsSongParts>k__BackingField");
	//
	//	const auto masterData = il2cpp_symbols::read_field(_this, masterData_field);
	//	const auto isSongParts = il2cpp_symbols::read_field<bool>(masterData, isSongParts_field);
	//	if (!isSongParts) return false;
	//
	//	static auto klass_LiveUnit = il2cpp_symbols::get_class_from_instance(unit);
	//	static auto mtd_LiveUnit_get_Idols = il2cpp_class_get_method_from_name(klass_LiveUnit, "get_Idols", 0);
	//	static auto func_LiveUnit_get_Idols = reinterpret_cast<void* (*)(void*, MethodInfo*)>(mtd_LiveUnit_get_Idols->methodPointer);
	//
	//	static auto MusicData_IsOriginalMember = reinterpret_cast<bool (*)(void*, int)>(
	//		il2cpp_symbols_logged::get_method_pointer("PRISM.Legacy.dll", "PRISM.Live", "MusicData", "IsOriginalMember", 1)
	//		);
	//
	//	auto idols = func_LiveUnit_get_Idols(unit, mtd_LiveUnit_get_Idols);
	//	bool ret = true;
	//	int currentSlot = 0;
	//	il2cpp_symbols::iterate_IEnumerable(idols, [&](void* idol) {
	//		__try {
	//			const auto idol_klass = il2cpp_symbols::get_class_from_instance(idol);
	//			const auto characterId_field = il2cpp_class_get_field_from_name(idol_klass, "<CharacterId>k__BackingField");
	//			//const auto characterId = il2cpp_symbols::read_field<int>(idol, characterId_field);
	//			const auto get_CharacterId = reinterpret_cast<int (*)(void*)>(
	//				il2cpp_symbols::get_method_pointer("PRISM.Legacy.dll", "PRISM.Live", "LiveIdol", "get_CharacterId", 0)
	//				);
	//			const auto characterId = get_CharacterId(idol);
	//			const auto isOrigMember = MusicData_IsOriginalMember(_this, characterId);
	//			if (!isOrigMember) {
	//				if (pos == -1) {
	//					ret = false;
	//				}
	//				else {
	//					if (currentSlot == pos) ret = false;
	//				}
	//			}
	//			currentSlot++;
	//		}
	//		__except (seh_filter(GetExceptionInformation())) {
	//			printf("SEH exception detected in `checkMusicDataSatisfy|iterate_IEnumerable`.\n");
	//		}
	//		});
	//
	//	return ret;
	//}
	//
	//HOOK_ORIG_TYPE CheckVocalSeparatedSatisfy_orig;
	//bool CheckVocalSeparatedSatisfy_hook(void* _this, void* unit, void* mtd) {
	//	if (!g_allow_same_idol) {
	//		return HOOK_CAST_CALL(bool, CheckVocalSeparatedSatisfy)(
	//			_this, unit, mtd);
	//	}
	//
	//	return checkMusicDataSatisfy(_this, unit);
	//}
	//
	//HOOK_ORIG_TYPE CheckLimitedVocalSeparatedSatisfy_2_orig;
	//bool CheckLimitedVocalSeparatedSatisfy_2_hook(void* _this, void* unit, int pos, void* mtd) {
	//	if (!g_allow_same_idol) {
	//		return HOOK_CAST_CALL(bool, CheckLimitedVocalSeparatedSatisfy_2)(
	//			_this, unit, pos, mtd);
	//	}
	//	// printf("CheckLimitedVocalSeparatedSatisfy: %d\n", pos);
	//	return checkMusicDataSatisfy(_this, unit, pos);
	//}

	HOOK_ORIG_TYPE LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_orig;
	void LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_hook(void* _this, MethodInfo* method) {
		slotNewCount = 0;
		settingLiveIdolSlot = true;

		HOOK_CAST_CALL(void, LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext)(_this, method);
		slotNewCount = 0;
		settingLiveIdolSlot = false;
	}

	HOOK_ORIG_TYPE CriWareErrorHandler_HandleMessage_orig;
	void CriWareErrorHandler_HandleMessage_hook(void* _this, Il2CppString* msg) {
		// wprintf(L"CriWareErrorHandler_HandleMessage: %ls\n%ls\n\n", msg->start_char, environment_get_stacktrace()->start_char);
		environment_get_stacktrace();
		return HOOK_CAST_CALL(void, CriWareErrorHandler_HandleMessage)(_this, msg);
	}

	HOOK_ORIG_TYPE UnsafeLoadBytesFromKey_orig;
	void* UnsafeLoadBytesFromKey_hook(void* _this, Il2CppString* tagName, Il2CppString* assetKey) {
		auto ret = HOOK_CAST_CALL(void*, UnsafeLoadBytesFromKey)(_this, tagName, assetKey);
		// wprintf(L"UnsafeLoadBytesFromKey: tag: %ls, assetKey: %ls\n", tagName->start_char, assetKey->start_char);
		// dumpByteArray(tagName->start_char, assetKey->start_char, ret);
		return ret;
	}

	HOOK_ORIG_TYPE TextLog_AddLog_orig;
	void TextLog_AddLog_hook(void* _this, int speakerFlag, Il2CppString* textID, Il2CppString* text, bool isChoice) {
		return HOOK_CAST_CALL(void, TextLog_AddLog)(_this, speakerFlag, textID, text, isChoice);

		static auto TextLog_klass = il2cpp_symbols::get_class_from_instance(_this);
		static auto dicConvertID_field = il2cpp_class_get_field_from_name(TextLog_klass, "dicConvertID");
		static auto speakerTable_field = il2cpp_class_get_field_from_name(TextLog_klass, "speakerTable");
		static auto listTextLogData_field = il2cpp_class_get_field_from_name(TextLog_klass, "listTextLogData");
		static auto unitIdol_field = il2cpp_class_get_field_from_name(TextLog_klass, "unitIdol");
		static auto convertList_field = il2cpp_class_get_field_from_name(TextLog_klass, "convertList");

		static auto toJsonStr = reinterpret_cast<Il2CppString * (*)(void*)>(
			il2cpp_symbols::get_method_pointer("Newtonsoft.Json.dll", "Newtonsoft.Json",
				"JsonConvert", "SerializeObject", 1)
			);

		auto dicConvertID = il2cpp_field_get_value_object(dicConvertID_field, _this);
		auto speakerTable = il2cpp_field_get_value_object(speakerTable_field, _this);
		auto listTextLogData = il2cpp_field_get_value_object(listTextLogData_field, _this);
		auto unitIdol = il2cpp_field_get_value_object(unitIdol_field, _this);
		auto convertList = il2cpp_field_get_value_object(convertList_field, _this);

		wprintf(L"TextLog_AddLog: speakerFlag: %d, textID: %ls, text: %ls\ndicConvertID:\n%ls\n\nspeakerTable:\n%ls\n\nlistTextLogData:\n%ls\n\nunitIdol:\n%ls\n\nconvertList:\n%ls\n\n",
			speakerFlag, textID->start_char, text->start_char,
			toJsonStr(dicConvertID)->start_char,
			toJsonStr(speakerTable)->start_char,
			toJsonStr(listTextLogData)->start_char,
			toJsonStr(unitIdol)->start_char,
			toJsonStr(convertList)->start_char
		);
	}

	void* baseCameraTransform = nullptr;
	void* baseCamera = nullptr;

	HOOK_ORIG_TYPE Unity_set_fieldOfView_orig;
	void Unity_set_fieldOfView_hook(void* _this, float single) {
		return HOOK_CAST_CALL(void, Unity_set_fieldOfView)(_this, single);
	}
	HOOK_ORIG_TYPE Unity_get_fieldOfView_orig;
	float Unity_get_fieldOfView_hook(void* _this) {
		const auto origFov = HOOK_CAST_CALL(float, Unity_get_fieldOfView)(_this);
		if (_this == baseCamera) {
			if (guiStarting) {
				SCGUIData::sysCamFov = origFov;
			}
			if (g_enable_free_camera) {
				const auto fov = SCCamera::baseCamera.fov;
				Unity_set_fieldOfView_hook(_this, fov);
				return fov;
			}
		}
		// printf("get_fov: %f\n", ret);
		return origFov;
	}

	HOOK_ORIG_TYPE Unity_InternalLookAt_orig;
	void Unity_InternalLookAt_hook(void* _this, Vector3_t worldPosition, Vector3_t worldUp) {
		if (_this == baseCameraTransform) {
			if (g_enable_free_camera) {
				auto pos = SCCamera::baseCamera.getLookAt();
				worldPosition.x = pos.x;
				worldPosition.y = pos.y;
				worldPosition.z = pos.z;
			}
		}
		return HOOK_CAST_CALL(void, Unity_InternalLookAt)(_this, worldPosition, worldUp);
	}

	HOOK_ORIG_TYPE Unity_set_nearClipPlane_orig;
	void Unity_set_nearClipPlane_hook(void* _this, float single) {
		if (_this == baseCamera) {
			if (g_enable_free_camera && g_reenable_clipPlane) {
				single = g_nearClipPlane;
			}
		}
		return HOOK_CAST_CALL(void, Unity_set_nearClipPlane)(_this, single);
	}

	HOOK_ORIG_TYPE Unity_get_nearClipPlane_orig;
	float Unity_get_nearClipPlane_hook(void* _this) {
		auto ret = HOOK_CAST_CALL(float, Unity_get_nearClipPlane)(_this);
		if (_this == baseCamera) {
			if (g_enable_free_camera && g_reenable_clipPlane) {
				ret = g_nearClipPlane;
			}
		}
		return ret;
	}
	HOOK_ORIG_TYPE Unity_get_farClipPlane_orig;
	float Unity_get_farClipPlane_hook(void* _this) {
		auto ret = HOOK_CAST_CALL(float, Unity_get_farClipPlane)(_this);
		if (_this == baseCamera) {
			if (g_enable_free_camera && g_reenable_clipPlane) {
				ret = g_farClipPlane;
			}
		}
		return ret;
	}

	HOOK_ORIG_TYPE Unity_set_farClipPlane_orig;
	void Unity_set_farClipPlane_hook(void* _this, float value) {
		if (_this == baseCamera) {
			if (g_enable_free_camera && g_reenable_clipPlane) {
				value = g_farClipPlane;
			}
		}
		HOOK_CAST_CALL(void, Unity_set_farClipPlane)(_this, value);
	}

	HOOK_ORIG_TYPE Unity_set_rotation_orig;
	void Unity_set_rotation_hook(void* _this, Quaternion_t value) {
		return HOOK_CAST_CALL(void, Unity_set_rotation)(_this, value);
	}
	HOOK_ORIG_TYPE Unity_get_rotation_orig;
	Quaternion_t Unity_get_rotation_hook(void* _this) {
		auto ret = HOOK_CAST_CALL(Quaternion_t, Unity_get_rotation)(_this);

		if (_this == baseCameraTransform) {
			if (guiStarting) {
				SCGUIData::sysCamRot.w = ret.w;
				SCGUIData::sysCamRot.x = ret.x;
				SCGUIData::sysCamRot.y = ret.y;
				SCGUIData::sysCamRot.z = ret.z;
				SCGUIData::updateSysCamLookAt();
			}
			if (g_enable_free_camera) {
				ret.w = 0;
				ret.x = 0;
				ret.y = 0;
				ret.z = 0;
				Unity_set_rotation_hook(_this, ret);

				static auto Vector3_klass = il2cpp_symbols::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");
				Vector3_t* pos = reinterpret_cast<Vector3_t*>(il2cpp_object_new(Vector3_klass));
				Vector3_t* up = reinterpret_cast<Vector3_t*>(il2cpp_object_new(Vector3_klass));
				up->x = 0;
				up->y = 1;
				up->z = 0;
				Unity_InternalLookAt_hook(_this, *pos, *up);
			}
		}

		return ret;
	}

	HOOK_ORIG_TYPE Unity_set_position_orig;
	void Unity_set_position_hook(void* _this, Vector3_t value) {
		return HOOK_CAST_CALL(void, Unity_set_position)(_this, value);
	}

	HOOK_ORIG_TYPE Unity_get_position_orig;
	Vector3_t Unity_get_position_hook(void* _this) {
		auto data = HOOK_CAST_CALL(Vector3_t, Unity_get_position)(_this);
		if (_this == baseCameraTransform) {
			auto ret = Unity_get_rotation_hook(_this);
			if (guiStarting) {
				SCGUIData::sysCamPos.x = data.x;
				SCGUIData::sysCamPos.y = data.y;
				SCGUIData::sysCamPos.z = data.z;

				SCGUIData::sysCamRot.w = ret.w;
				SCGUIData::sysCamRot.x = ret.x;
				SCGUIData::sysCamRot.y = ret.y;
				SCGUIData::sysCamRot.z = ret.z;
				SCGUIData::updateSysCamLookAt();
			}
			if (g_enable_free_camera) {
				SCCamera::baseCamera.updateOtherPos(&data);
				Unity_set_position_hook(_this, data);

				ret.w = 0;
				ret.x = 0;
				ret.y = 0;
				ret.z = 0;
				Unity_set_rotation_hook(_this, ret);

				static auto Vector3_klass = il2cpp_symbols::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");
				Vector3_t* pos = reinterpret_cast<Vector3_t*>(il2cpp_object_new(Vector3_klass));
				Vector3_t* up = reinterpret_cast<Vector3_t*>(il2cpp_object_new(Vector3_klass));
				up->x = 0;
				up->y = 1;
				up->z = 0;
				Unity_InternalLookAt_hook(_this, *pos, *up);
			}
		}

		return data;
	}


	HOOK_ORIG_TYPE get_baseCamera_orig;
	void* get_baseCamera_hook(void* _this) {
		// printf("get_baseCamera\n");
		auto ret = HOOK_CAST_CALL(void*, get_baseCamera)(_this);  // UnityEngine.Camera

		// always save the camera as users may enable the gui option after the init
		static auto GetComponent = reinterpret_cast<void* (*)(void*, Il2CppReflectionType*)>(
			il2cpp_symbols::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine",
				"Component", "GetComponent", 1));

		static auto transClass = il2cpp_symbols::get_class("UnityEngine.CoreModule.dll", "UnityEngine", "Transform");
		static auto transType = il2cpp_type_get_object(il2cpp_class_get_type(transClass));

		auto transform = GetComponent(ret, transType);  // UnityEngine.Transform
		if (transform) {
			baseCameraTransform = transform;
			baseCamera = ret;
		}

		return ret;
	}

	uintptr_t GetSubject_OnNext_addr() {
		// var managedGenericArguments = [typeof(PRISM.Adapters.CostumeChange.CostumeChangeViewModel)];
		auto refltype_CostumeChangeViewModel = reflection::typeof("PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange", "CostumeChangeViewModel");
		auto managedGenericArguments = reflection::CreateManagedTypeArray({ refltype_CostumeChangeViewModel });

		// var refltype_Subject_closed = RuntimeType.MakeGenericType(typeof(UniRx.Subject<>), managedGenericArguments);
		auto method_RuntimeType_MakeGenericType_2 = il2cpp_symbols_logged::get_method_corlib("System", "RuntimeType", "MakeGenericType", 2);
		auto refltype_Subject_T = reflection::typeof("UniRx.dll", "UniRx", "Subject`1");
		Il2CppObject* args_RuntimeType_MakeGenericType_2[2]{ refltype_Subject_T, managedGenericArguments };
		auto refltype_Subject_closed = (Il2CppReflectionType*)reflection::Invoke(method_RuntimeType_MakeGenericType_2, nullptr, args_RuntimeType_MakeGenericType_2, "RuntimeType::MakeGenericType(2)");

		// var method_Subject_OnNext = refltype_Subject_closed.GetMethod("OnNext");
		auto method_Subject_OnNext = il2cpp_class_get_method_from_name(il2cpp_class_from_system_type(refltype_Subject_closed), "OnNext", 1);

		return method_Subject_OnNext->methodPointer;
	}

	void ReadPreviewCostumeStatus(Il2CppObject* viewModel, UnitIdol& unitIdol) {
		static auto method_get_PreviewCostumeSet = il2cpp_symbols_logged::get_method(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", "get_PreviewCostumeSet", 0
		);
		static auto method_get_Costume = il2cpp_symbols_logged::get_method(
			"PRISM.Legacy.dll", "PRISM.Domain",
			"CostumeSetData", "get_Costume", 0
		);

		static auto klass_CostumeStatus = il2cpp_symbols_logged::get_class(
			"PRISM.Module.Networking.dll", "PRISM.Module.Networking.Stub.Status", "CostumeStatus"
		);
		static auto method_get_MstCostumeId = il2cpp_symbols_logged::get_method(klass_CostumeStatus, "get_MstCostumeId", 0);
		static auto method_get_MstCharacterInfoId = il2cpp_symbols_logged::get_method(klass_CostumeStatus, "get_MstCharacterInfoId", 0);
		static auto method_get_CostumeType = il2cpp_symbols_logged::get_method(klass_CostumeStatus, "get_CostumeType", 0);
		static auto method_get_ResourceId = il2cpp_symbols_logged::get_method(klass_CostumeStatus, "get_ResourceId", 0);

		auto previewCostumeSet = method_get_PreviewCostumeSet->Invoke(viewModel, {});
		auto costume = method_get_Costume->Invoke(previewCostumeSet, {});

		unitIdol.CostumeStatusLoaded = true;
		unitIdol.CostumeMstCostumeId = method_get_MstCostumeId->Invoke(costume, {})->unbox_value<int>();
		unitIdol.CostumeMstCharacterInfoId = method_get_MstCharacterInfoId->Invoke(costume, {})->unbox_value<int>();
		unitIdol.CostumeType = method_get_CostumeType->Invoke(costume, {})->unbox_value<int>();
		unitIdol.CostumeResourceId = method_get_ResourceId->Invoke(costume, {})->unbox_value<int>();
	}

	void ReplaceAutoAppliedCostume(managed::UnitIdol* idol) {
		auto it = autoAppliedCostumes.find(UnitIdol::GetCharaId(idol));
		if (it != autoAppliedCostumes.end())
			it->second.ApplyTo(idol, false);
	}

	HOOK_DEF(void, AssembleCharacter_AssembleFileCache)(void* downloadKeyContainer, managed::UnitIdol* idol) {
		if (g_apply_costumes_automatically) ReplaceAutoAppliedCostume(idol);
		HOOK_CAST_CALL(void, AssembleCharacter_AssembleFileCache)(downloadKeyContainer, idol);
	}

	HOOK_DEF(void*, SpawnCharacter_CreateCharacter)(void* _this, managed::UnitIdol* idol) {
		if (g_apply_costumes_automatically) ReplaceAutoAppliedCostume(idol);
		return HOOK_CAST_CALL(void*, SpawnCharacter_CreateCharacter)(_this, idol);
	}

	void (*fp_CostumeChangeViewModel_Apply)(void* _this);
	namespace SoloUnlock { namespace MvTools { void PreserveGroupDressAfterManualChange(int actor); } }

	HOOK_ORIG_TYPE Subject_OnNext_orig;
	void Subject_OnNext_hook(void* _this, void* value, void* mi) {
		static auto method_GetPreviewUnitIdol = il2cpp_symbols_logged::get_method(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", "GetPreviewUnitIdol", 0
		);

		auto klass = value != nullptr ? il2cpp_object_get_class((Il2CppObject*)value) : nullptr;
		const bool isCostumeChangeViewModel = klass != nullptr &&
			0 == strcmp("CostumeChangeViewModel", il2cpp_class_get_name(klass));

		if (isCostumeChangeViewModel && g_apply_costumes_automatically)
		{
			fp_CostumeChangeViewModel_Apply(value);

			auto idol = method_GetPreviewUnitIdol->Invoke<managed::UnitIdol*>(((Il2CppObject*)value), {});
			int charaId = UnitIdol::GetCharaId(idol);
			if (charaId >= 0)
				autoAppliedCostumes[charaId].ReadFrom(idol);
		}

		HOOK_CAST_CALL(void, Subject_OnNext)(_this, value, mi);

		if (!isCostumeChangeViewModel) return;
		int editedActor = -1;
		if (method_GetPreviewUnitIdol && method_GetPreviewUnitIdol->methodPointer) {
			auto* idol = method_GetPreviewUnitIdol->Invoke<managed::UnitIdol*>((Il2CppObject*)value, {});
			editedActor = UnitIdol::GetCharaId(idol);
		}

		static MethodInfo* mtd_CostumeChangeViewModel_GetPreviewUnitIdol;
		static managed::UnitIdol* (*func_CostumeChangeViewModel_GetPreviewUnitIdol)(void* _this, void* mtd);

		if (g_save_and_replace_costume_changes) {
			if (mtd_CostumeChangeViewModel_GetPreviewUnitIdol == nullptr) {
				mtd_CostumeChangeViewModel_GetPreviewUnitIdol = il2cpp_class_get_method_from_name(klass, "GetPreviewUnitIdol", 0);
				func_CostumeChangeViewModel_GetPreviewUnitIdol = reinterpret_cast<managed::UnitIdol * (*)(void* _this, void* mtd)>(mtd_CostumeChangeViewModel_GetPreviewUnitIdol->methodPointer);
			}

			auto idol = func_CostumeChangeViewModel_GetPreviewUnitIdol(value, mtd_CostumeChangeViewModel_GetPreviewUnitIdol);

			UnitIdol data;
			data.ReadFrom(idol);
			// `GetPreviewUnitIdol` only returns a base UnitIdol without MstCostume
			// an extra call to fill `MstCostumeId` is required
			ReadPreviewCostumeStatus((Il2CppObject*)value, data);

			std::cout << "Saved UnitIdel = ";
			data.Print(std::cout);

			if (data.CharaId >= 0)
				savedCostumes[data.CharaId] = data;

			lastSavedCostume = data;
		}

		SoloUnlock::MvTools::PreserveGroupDressAfterManualChange(editedActor);
	}


#define MAGICACLOTH_GET_CLASS(_str_name_) \
	((Il2CppClass*)il2cpp_symbols_logged::get_class("MagicaClothV2.dll", "MagicaCloth2", _str_name_))
#define MAGICACLOTH_SET_INERTIA_LIMIT(_txt_field_name_, _val_value_) \
	static auto field_InertiaConstraint_SerializeData_##_txt_field_name_ = il2cpp_class_get_field_from_name(klass_InertiaConstraint_SerializeData, #_txt_field_name_); \
	auto _txt_field_name_ = (managed::MagicaCloth2::CheckSliderSerializeData*)il2cpp_field_get_value_object(field_InertiaConstraint_SerializeData_##_txt_field_name_, inertiaConstraint); \
	_txt_field_name_->value = _val_value_;

	void ModifyMagicaCloth(Il2CppObject* cloth) {
		if (g_magicacloth_output_cloth) {
			auto name = il2cpp_symbols::get_unity_gameobject_fullname(cloth);
			std::cout << "ModifyMagicaCloth: " << name << std::endl;
		}

		if (!g_magicacloth_override) return;

		static auto klass_MagicaCloth = MAGICACLOTH_GET_CLASS("MagicaCloth");
		static auto klass_ClothSerializeData = MAGICACLOTH_GET_CLASS("ClothSerializeData");
		static auto klass_InertiaConstraint = MAGICACLOTH_GET_CLASS("InertiaConstraint");
		static auto klass_InertiaConstraint_SerializeData = klass_InertiaConstraint->GetNestedClass("SerializeData");
		static auto klass_AngleConstraint = MAGICACLOTH_GET_CLASS("AngleConstraint");
		static auto klass_AngleConstraint_LimitSerializeData = il2cpp_symbols::get_nested_class(klass_AngleConstraint, "LimitSerializeData");

		static auto field_MagicaCloth_serializeData = klass_MagicaCloth->GetField("serializeData");
		auto sdata = field_MagicaCloth_serializeData->GetValueObject(cloth);

		static auto field_ClothSerializeData_damping = klass_ClothSerializeData->GetField("damping");

		auto damping = field_ClothSerializeData_damping->GetValueObject<managed::MagicaCloth2::CurveSerializeData*>(sdata);
		damping->value = g_magicacloth_damping;

		static auto field_ClothSerializeData_inertiaConstraint = klass_ClothSerializeData->GetField("inertiaConstraint");
		auto inertiaConstraint = field_ClothSerializeData_inertiaConstraint->GetValueObject<managed::MagicaCloth2::InertiaConstraintSerializeData*>(sdata);
		MAGICACLOTH_SET_INERTIA_LIMIT(movementSpeedLimit, g_magicacloth_movementSpeedLimit);
		MAGICACLOTH_SET_INERTIA_LIMIT(rotationSpeedLimit, g_magicacloth_rotationSpeedLimit);
		MAGICACLOTH_SET_INERTIA_LIMIT(localMovementSpeedLimit, g_magicacloth_localMovementSpeedLimit);
		MAGICACLOTH_SET_INERTIA_LIMIT(localRotationSpeedLimit, g_magicacloth_localRotationSpeedLimit);
		MAGICACLOTH_SET_INERTIA_LIMIT(particleSpeedLimit, g_magicacloth_particleSpeedLimit);

		static auto field_ClothSerializeData_angleLimitConstraint = klass_ClothSerializeData->GetField("angleLimitConstraint");
		auto angleLimitConstraint = field_ClothSerializeData_angleLimitConstraint->GetValueObject(sdata);
		static auto field_AngleConstraint_LimitSerializeData_limitAngle = klass_AngleConstraint_LimitSerializeData->GetField("limitAngle");
		auto limitAngle = field_AngleConstraint_LimitSerializeData_limitAngle->GetValueObject<managed::MagicaCloth2::CurveSerializeData*>(angleLimitConstraint);
		limitAngle->value = g_magicacloth_limitAngle;

		static auto field_ClothSerializeData_springConstraint = klass_ClothSerializeData->GetField("springConstraint");
		auto springConstraint = field_ClothSerializeData_springConstraint->GetValueObject<managed::MagicaCloth2::SpringConstraintSerializeData*>(sdata);
		springConstraint->limitDistance = g_magicacloth_springLimitDistance;
		springConstraint->springNoise = g_magicacloth_springNoise;
	}

	HOOK_ORIG_TYPE MagicaCloth_BuildAndRun_orig;
	bool MagicaCloth_BuildAndRun_hook(void* _this) {
		ModifyMagicaCloth((Il2CppObject*)_this);
		return HOOK_CAST_CALL(bool, MagicaCloth_BuildAndRun)(_this);
	}

	HOOK_ORIG_TYPE MagicaCloth_SetParameterChange_orig;
	void MagicaCloth_SetParameterChange_hook(void* _this) {
		ModifyMagicaCloth((Il2CppObject*)_this);
		HOOK_CAST_CALL(void, MagicaCloth_SetParameterChange)(_this);
	}

	HOOK_ORIG_TYPE MagicaClothController_get_Inertia_orig;
	void* MagicaClothController_get_Inertia_hook(void* _this, MethodInfo* mi) {
		auto value = (managed::MagicaCloth2::BodyParamFloatProperty*)HOOK_CAST_CALL(void*, MagicaClothController_get_Inertia)(_this, mi);
		if (mi->IsName("get_Inertia")) {
			if (g_magicacloth_output_controller) {
				printf("MagicaClothController_get_Inertia_hook\n");
			}
			if (g_magicacloth_override) {
				value->MinValue = g_magicacloth_inertia_min;
				value->MaxValue = g_magicacloth_inertia_max;
			}
		}
		return value;
	}

	HOOK_ORIG_TYPE MagicaClothController_get_Radius_orig;
	void* MagicaClothController_get_Radius_hook(void* _this, MethodInfo* mi) {
		auto value = (managed::MagicaCloth2::BodyParamFloatProperty*)HOOK_CAST_CALL(void*, MagicaClothController_get_Radius)(_this, mi);
		if (mi->IsName("get_Radius")) {
			if (g_magicacloth_output_controller) {
				printf("MagicaClothController_get_Radius_hook\n");
			}
			if (g_magicacloth_override) {
				value->MinValue = g_magicacloth_radius_min;
				value->MaxValue = g_magicacloth_radius_max;
			}
		}
		return value;
	}

	HOOK_ORIG_TYPE MagicaClothController_Awake_orig;
	void MagicaClothController_Awake_hook(Il2CppObject* _this) {
		HOOK_CAST_CALL(void, MagicaClothController_Awake)(_this);

		if (g_magicacloth_output_controller) {
			printf("MagicaClothController_Awake_hook\n");
		}

		if (g_magicacloth_override) {
			static auto klass = il2cpp_symbols_logged::get_class("PRISM.Module.CustomMagicaCloth.dll", "PRISM.Module.CustomMagicaCloth", "MagicaClothController");
			static auto method_get_Inertia = il2cpp_class_get_method_from_name(klass, "get_Inertia", 0);
			auto method_get_Radius = il2cpp_class_get_method_from_name(klass, "get_Radius", 0);

			auto inertia = method_get_Inertia->Invoke<managed::MagicaCloth2::BodyParamFloatProperty*>(_this, {});
			inertia->MinValue = g_magicacloth_inertia_min;
			inertia->MaxValue = g_magicacloth_inertia_max;

			auto radius = method_get_Radius->Invoke<managed::MagicaCloth2::BodyParamFloatProperty*>(_this, {});
			radius->MinValue = g_magicacloth_radius_min;
			radius->MaxValue = g_magicacloth_radius_max;
		}
	}


	HOOK_DEF(void, CostumeChangeViewModel__ctor)(void* _this, void* parameter, int characterId, void* settingCostumeSet, bool isAllDressOrdered, bool isEnableDressOrderTab, void* defaultCostumeSet) {
		if (g_show_hidden_costumes) {
			isAllDressOrdered = true;
		}
		if (SoloUnlock::g_creatingHomeWardrobe || SoloUnlock::IsCollaborationWardrobeActor(characterId)) {
			isAllDressOrdered = true;
			isEnableDressOrderTab = true;
		}
		HOOK_CAST_CALL(void, CostumeChangeViewModel__ctor)(_this, parameter, characterId, settingCostumeSet, isAllDressOrdered, isEnableDressOrderTab, defaultCostumeSet);
		SoloUnlock::MvTools::Remember(SoloUnlock::MvTools::previewHandle, _this);
	}

	// [PATCH] v20 - the footer's "決定 / 解放" button is driven by these checks.
	// With every costume unlocked in the data, the only false results come from
	// accessory parts whose Status was built as Unlockable/Locked, so we let
	// the decide button win there (and log what happens for the next round).
	HOOK_DEF(bool, CostumeChangeViewModel_CanDecide0)(void* _this) {
		if (g_apply_costumes_automatically) {
			return false;
		}
		bool ret = HOOK_CAST_CALL(bool, CostumeChangeViewModel_CanDecide0)(_this);
		if (!ret || UnlockDiag::g_decide0Logs < 60) {
			if (UnlockDiag::g_decide0Logs < 200) {
				UnlockDiag::g_decide0Logs++;
				ViewDiag::appendLog("unlock-diag.txt", std::format("candecide0 ret={}{}", ret ? 1 : 0, ret ? "" : "->1"));
			}
		}
		return true;
	}

	HOOK_DEF(bool, CostumeChangeViewModel_CanDecide2)(void* _this, int partType, bool isAllDressOrdered) {
		if (g_apply_costumes_automatically) {
			return false;
		}
		bool ret = HOOK_CAST_CALL(bool, CostumeChangeViewModel_CanDecide2)(_this, partType, isAllDressOrdered);
		const bool accType = partType >= 2 && partType <= 7;
		if (!ret || (accType && UnlockDiag::g_decide2Logs < 60)) {
			if (UnlockDiag::g_decide2Logs < 200) {
				UnlockDiag::g_decide2Logs++;
				ViewDiag::appendLog("unlock-diag.txt", std::format(
					"candecide2 type={} allDress={} ret={}{}",
					partType, isAllDressOrdered ? 1 : 0, ret ? 1 : 0, ret ? "" : "->1"));
			}
		}
		if (!ret && accType) ret = true;
		return ret;
	}

	// [DIAG] v20 - which flag the footer actually flips on selection changes.
	HOOK_DEF(void, CostumeChangeFooterView_SetShowDecide)(void* _this, bool isShow) {
		if (UnlockDiag::g_footLogs < 300) {
			UnlockDiag::g_footLogs++;
			ViewDiag::appendLog("unlock-diag.txt", std::format("footer isShow={}", isShow ? 1 : 0));
		}
		HOOK_CAST_CALL(void, CostumeChangeFooterView_SetShowDecide)(_this, isShow);
	}

	HOOK_DEF(void, CostumeChangeViewModel_RefreshViewModels)(void* _this) {

		auto method_GetPreviewUnitIdol = il2cpp_symbols_logged::get_method(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", "GetPreviewUnitIdol", 0
		);
		auto previewUnitIdol = (managed::UnitIdol*)method_GetPreviewUnitIdol->Invoke((Il2CppObject*)_this, {});
		auto it = savedCostumes.find(UnitIdol::GetCharaId(previewUnitIdol));
		if (it != savedCostumes.end()) {
			it->second.ApplyTo(previewUnitIdol, false);
			std::cout << "CharaId " << it->first << " has been modified." << std::endl;
		}

		HOOK_CAST_CALL(void, CostumeChangeViewModel_RefreshViewModels)(_this);
	}


	void readDMMGameGuardData();

	HOOK_ORIG_TYPE GGIregualDetector_ShowPopup_orig;
	void GGIregualDetector_ShowPopup_hook(void* _this, int code) {
		static auto End = reinterpret_cast<void (*)(void*)>(
			il2cpp_symbols::get_method_pointer(
				"PRISM.Legacy.dll", "PRISM",
				"GGIregualDetector", "End", 0
			));

		//printf("GGIregualDetector_ShowPopup: code: %d\n%ls\n\n", code, environment_get_stacktrace()->start_char);
		//readDMMGameGuardData();

		return End(_this);

		static auto this_klass = il2cpp_symbols::get_class_from_instance(_this);
		static FieldInfo* isShowPopup_field = il2cpp_class_get_field_from_name(this_klass, "_isShowPopup");
		static FieldInfo* isError_field = il2cpp_class_get_field_from_name(this_klass, "_isError");
		auto fieldData = il2cpp_class_get_static_field_data(this_klass);
		auto isError = il2cpp_symbols::read_field<bool>(_this, isError_field);

		if (isError) {
			// if (code == 0) return;
		}

		return HOOK_CAST_CALL(void, GGIregualDetector_ShowPopup)(_this, code);
	}

	HOOK_ORIG_TYPE DMMGameGuard_NPGameMonCallback_orig;
	int DMMGameGuard_NPGameMonCallback_hook(UINT dwMsg, UINT dwArg) {
		// printf("DMMGameGuard_NPGameMonCallback: dwMsg: %u, dwArg: %u\n%ls\n\n", dwMsg, dwArg, environment_get_stacktrace()->start_char);
		return 1;
		// return HOOK_CAST_CALL(void, DMMGameGuard_NPGameMonCallback)(dwMsg, dwArg);
	}

	HOOK_ORIG_TYPE set_vsync_count_orig;
	void set_vsync_count_hook(int value) {
		return HOOK_CAST_CALL(void, set_vsync_count)(g_vsync_count == -1 ? value : g_vsync_count);
	}

	HOOK_ORIG_TYPE set_fps_orig;
	void set_fps_hook(int value) {
		return HOOK_CAST_CALL(void, set_fps)(g_max_fps == -1 ? value : g_max_fps);
	}

	HOOK_ORIG_TYPE Unity_Quit_orig;
	void Unity_Quit_hook(int code) {
		printf("Quit code: %d\n", code);
		TerminateProcess(GetCurrentProcess(), 0);
		// printf("Quit code: %d\n%ls\n\n", code, environment_get_stacktrace()->start_char);
		// return HOOK_CAST_CALL(void, Unity_Quit)(code);
	}

	HOOK_ORIG_TYPE SetCallbackToGameMon_orig;
	int SetCallbackToGameMon_hook(void* DMMGameGuard_NPGameMonCallback_addr) {
		// printf("SetCallbackToGameMon: %p\n%ls\n\n", DMMGameGuard_NPGameMonCallback_addr, environment_get_stacktrace()->start_char);
		ADD_HOOK(DMMGameGuard_NPGameMonCallback, "DMMGameGuard_NPGameMonCallback at %p");
		return HOOK_CAST_CALL(int, SetCallbackToGameMon)(DMMGameGuard_NPGameMonCallback_addr);
	}

	HOOK_ORIG_TYPE DMMGameGuard_Setup_orig;
	void DMMGameGuard_Setup_hook() {
		// printf("\n\nDMMGameGuard_Setup\n\n");
		readDMMGameGuardData();
	}

	HOOK_ORIG_TYPE DMMGameGuard_SetCheckMode_orig;
	void DMMGameGuard_SetCheckMode_hook(bool isCheck) {
		// printf("DMMGameGuard_SetCheckMode before\n");
		// readDMMGameGuardData();
		HOOK_CAST_CALL(void, DMMGameGuard_SetCheckMode)(isCheck);
		// printf("DMMGameGuard_SetCheckMode after\n");
		// readDMMGameGuardData();
	}

	HOOK_ORIG_TYPE PreInitNPGameMonW_orig;
	void PreInitNPGameMonW_hook(int64_t v) {
		// printf("PreInitNPGameMonW\n");
		// readDMMGameGuardData();
	}
	HOOK_ORIG_TYPE PreInitNPGameMonA_orig;
	void PreInitNPGameMonA_hook(int64_t v) {
		// printf("PreInitNPGameMonA\n");
		// readDMMGameGuardData();
	}

	HOOK_ORIG_TYPE InitNPGameMon_orig;
	UINT InitNPGameMon_hook() {
		// printf("InitNPGameMon\n");
		// readDMMGameGuardData();
		return 1877;
	}

	HOOK_ORIG_TYPE SetHwndToGameMon_orig;
	void SetHwndToGameMon_hook(int64_t v) {
		// printf("SetHwndToGameMon\n");
		// readDMMGameGuardData();
	}

	void* DMMGameGuard_klass;
	FieldInfo* isCheck_field;
	FieldInfo* isInit_field;
	FieldInfo* bAppExit_field;
	FieldInfo* errCode_field;

	void readDMMGameGuardData() {
		if (!DMMGameGuard_klass) return;
		if (!isCheck_field) {
			printf("isCheck_field invalid: %p\n", isCheck_field);
			return;
		}

		auto staticData = il2cpp_class_get_static_field_data(DMMGameGuard_klass);
		auto isCheck = il2cpp_symbols::read_field<bool>(staticData, isCheck_field);
		auto isInit = il2cpp_symbols::read_field<bool>(staticData, isInit_field);
		auto bAppExit = il2cpp_symbols::read_field<bool>(staticData, bAppExit_field);
		auto errCode = il2cpp_symbols::read_field<int>(staticData, errCode_field);
		if (bAppExit) {
			il2cpp_symbols::write_field(staticData, bAppExit_field, false);
		}

		printf("DMMGameGuardData: isCheck: %d, isInit: %d, bAppExit: %d, errCode: %d\n\n", isCheck, isInit, bAppExit, errCode);
	}

	bool pathed = false;
	bool npPatched = false;

	void patchNP(HMODULE module) {
		if (npPatched) return;
		npPatched = true;
		// auto np_module = GetModuleHandle("NPGameDLL");
		if (module) {
			auto SetCallbackToGameMon_addr = GetProcAddress(module, "SetCallbackToGameMon");
			auto PreInitNPGameMonW_addr = GetProcAddress(module, "PreInitNPGameMonW");
			auto PreInitNPGameMonA_addr = GetProcAddress(module, "PreInitNPGameMonA");
			auto InitNPGameMon_addr = GetProcAddress(module, "InitNPGameMon");
			auto SetHwndToGameMon_addr = GetProcAddress(module, "SetHwndToGameMon");

			ADD_HOOK(SetCallbackToGameMon, "SetCallbackToGameMon ap %p");
			ADD_HOOK(PreInitNPGameMonW, "PreInitNPGameMonW ap %p");
			ADD_HOOK(PreInitNPGameMonA, "PreInitNPGameMonA ap %p");
			ADD_HOOK(InitNPGameMon, "InitNPGameMon ap %p");
			ADD_HOOK(SetHwndToGameMon, "SetHwndToGameMon ap %p");
		}
		else {
			printf("NPGameDLL Get failed.\n");
		}
	}

	int retryCount = 0;
	void path_game_assembly()
	{
		if (!mh_inited)
			return;

		auto il2cpp_module = GetModuleHandle("GameAssembly.dll");
		if (!il2cpp_module) {
			printf("GameAssembly.dll not loaded.\n");
			retryCount++;
			if (retryCount == 15) {
				reopen_self();
				return;
			}
		}

		if (pathed) return;
		pathed = true;

		printf("Trying to patch GameAssembly.dll...\n");
		initcharaSwayStringOffset();

		// load il2cpp exported functions
		il2cpp_symbols::init(il2cpp_module);

#pragma region HOOK_ADDRESSES

		environment_get_stacktrace = reinterpret_cast<decltype(environment_get_stacktrace)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System",
				"Environment", "get_StackTrace", 0)
			);

		DMMGameGuard_klass = il2cpp_symbols::get_class("PRISM.Legacy.dll", "PRISM", "DMMGameGuard");
		isCheck_field = il2cpp_class_get_field_from_name(DMMGameGuard_klass, "_isCheck");
		isInit_field = il2cpp_class_get_field_from_name(DMMGameGuard_klass, "_isInit");
		bAppExit_field = il2cpp_class_get_field_from_name(DMMGameGuard_klass, "_bAppExit");
		errCode_field = il2cpp_class_get_field_from_name(DMMGameGuard_klass, "_errCode");
		initEncoding();
		ReadAllBytes = reinterpret_cast<decltype(ReadAllBytes)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.IO", "File", "ReadAllBytes", 1)
			);

		AssetBundle_LoadFromFile = reinterpret_cast<decltype(AssetBundle_LoadFromFile)>(
			il2cpp_symbols::get_method_pointer(
				"UnityEngine.AssetBundleModule.dll", "UnityEngine",
				"AssetBundle", "LoadFromFile", 3
			)
			);
		Object_IsNativeObjectAlive = reinterpret_cast<bool(*)(void*)>(
			il2cpp_symbols::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine",
				"Object", "IsNativeObjectAlive", 1)
			);
		AssetBundle_LoadAsset = reinterpret_cast<decltype(AssetBundle_LoadAsset)>(
			il2cpp_symbols_logged::get_method_pointer("UnityEngine.AssetBundleModule.dll", "UnityEngine", "AssetBundle", "LoadAsset_Internal", 2)
			);
		const auto FontClass = il2cpp_symbols::get_class("UnityEngine.TextRenderingModule.dll", "UnityEngine", "Font");
		Font_Type = il2cpp_type_get_object(il2cpp_class_get_type(FontClass));
		TMP_FontAsset_CreateFontAsset = reinterpret_cast<decltype(TMP_FontAsset_CreateFontAsset)>(il2cpp_symbols::get_method_pointer(
			"Unity.TextMeshPro.dll", "TMPro",
			"TMP_FontAsset", "CreateFontAsset", 1
		));
		TMP_Text_set_font = reinterpret_cast<decltype(TMP_Text_set_font)>(il2cpp_symbols::get_method_pointer(
			"Unity.TextMeshPro.dll", "TMPro",
			"TMP_Text", "set_font", 1
		));
		TMP_Text_get_font = reinterpret_cast<decltype(TMP_Text_get_font)>(il2cpp_symbols::get_method_pointer(
			"Unity.TextMeshPro.dll", "TMPro",
			"TMP_Text", "get_font", 0
		));

		const auto TMP_Text_set_text_addr = il2cpp_symbols::get_method_pointer(
			"Unity.TextMeshPro.dll", "TMPro",
			"TMP_Text", "set_text", 1
		);
		const auto UITextMeshProUGUI_Awake_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "ENTERPRISE.UI",
			"UITextMeshProUGUI", "Awake", 0
		);

		auto ScenarioManager_Init_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM.Scenario",
			"ScenarioManager", "_initializeAsync", 1
		);
		auto DataFile_GetBytes_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"DataFile", "GetBytes", 1
		);
		DataFile_IsKeyExist = reinterpret_cast<decltype(DataFile_IsKeyExist)>(
			il2cpp_symbols::get_method_pointer(
				"PRISM.Legacy.dll", "PRISM",
				"DataFile", "IsKeyExist", 1
			)
			);

		auto SetResolution_addr = il2cpp_symbols::get_method_pointer(
			"UnityEngine.CoreModule.dll", "UnityEngine",
			"Screen", "SetResolution", 3
		);

		//auto UnsafeLoadBytesFromKey_addr = il2cpp_symbols::get_method_pointer(
		//	"PRISM.ResourceManagement.dll", "PRISM.ResourceManagement",
		//	"ResourceLoader", "UnsafeLoadBytesFromKey", 2
		//);

		auto TextLog_AddLog_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM.Scenario",
			"TextLog", "AddLog", 4
		);

		auto StoryExtensions_IsLocked_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM.Domain",
			"StoryExtensions", "IsLocked", 1
		);
		auto DioramaProductViewModel_IsLocked_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"DioramaProductViewModel", "IsLocked", 0
		);

		auto RunwayPoseSettingContentViewModel_ctor_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"RunwayPoseSettingContentViewModel", ".ctor", 2
		);
		auto LocalizationManager_GetTextOrNull_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "ENTERPRISE.Localization",
			"LocalizationManager", "GetTextOrNull", 2
		);
		auto GetResolutionSize_addr = il2cpp_symbols::get_method_pointer(
			"Prism.Rendering.Runtime.dll", "PRISM.Rendering",
			"RenderManager", "GetResolutionSize", 1
		);
		auto LiveMVOverlayView_UpdateLyrics_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Interactions.Live.dll", "PRISM.Interactions.Live",
			"LiveMVOverlayView", "UpdateLyrics", 1
		);
		auto TimelineController_SetLyric_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"TimelineController", "SetLyric", 1
		);

		auto get_baseCamera_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"CameraController", "get_BaseCamera", 0
		);

		const auto AssetBundle_LoadAsset_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.AssetBundleModule.dll", "UnityEngine", "AssetBundle", "LoadAsset_Internal", 2);

		auto Unity_get_position_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Transform", "get_position", 0);
		auto Unity_set_position_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Transform", "set_position", 1);

		auto Unity_get_fieldOfView_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Camera", "get_fieldOfView", 0);
		auto Unity_set_fieldOfView_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Camera", "set_fieldOfView", 1);
		auto Unity_InternalLookAt_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Transform", "Internal_LookAt", 2);
		auto Unity_set_nearClipPlane_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Camera", "set_nearClipPlane", 1);
		auto Unity_get_nearClipPlane_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Camera", "get_nearClipPlane", 0);
		auto Unity_get_farClipPlane_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Camera", "get_farClipPlane", 0);
		auto Unity_set_farClipPlane_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Camera", "set_farClipPlane", 1);
		auto Unity_get_rotation_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Transform", "get_rotation", 0);
		auto Unity_set_rotation_addr = il2cpp_symbols_logged::get_method_pointer("UnityEngine.CoreModule.dll", "UnityEngine", "Transform", "set_rotation", 1);

		auto InvokeMoveNext_addr = il2cpp_symbols::get_method_pointer(
			"UnityEngine.CoreModule.dll", "UnityEngine",
			"SetupCoroutine", "InvokeMoveNext", 2
		);
		/*
		auto Live_SetEnableDepthOfField_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"LiveScene", "SetEnableDepthOfField", 1
		);*/

		auto DepthOfFieldClip_CreatePlayable_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"DepthOfFieldClip", "CreatePlayable", 2
		);

		/*auto PostProcess_DepthOfFieldClip_CreatePlayable_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "UnityEngine.Rendering.Universal.PostProcess",
			"DepthOfFieldClip", "CreatePlayable", 2
		);*/

		auto Live_Update_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"LiveScene", "Update", 0
		);
		/*auto LiveCostumeChangeView_setTryOnMode_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Interactions.Live.dll", "PRISM.Interactions",
			"LiveCostumeChangeView", "_setTryOnMode", 2
		);
		auto LiveCostumeChangeView_setIdolCostume_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Interactions.Live.dll", "PRISM.Interactions",
			"LiveCostumeChangeView", "_setIdolCostume", 3
		);

		LiveCostumeChangeModel_get_Idol = reinterpret_cast<decltype(LiveCostumeChangeModel_get_Idol)>(il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"LiveCostumeChangeModel", "get_Idol", 0
		));

		auto LiveCostumeChangeModel_GetDress_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"LiveCostumeChangeModel", "GetDress", 1
		);
		auto LiveCostumeChangeModel_GetHairstyle_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"LiveCostumeChangeModel", "GetHairstyle", 1
		);
		auto LiveCostumeChangeModel_GetAccessory_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"LiveCostumeChangeModel", "GetAccessory", 1
		);
		auto LiveCostumeChangeModel_ctor_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"LiveCostumeChangeModel", ".ctor", 4
		);*/

		auto AssembleCharacter_AssembleFileCache_method = il2cpp_symbols::find_method(
			"PRISM.Legacy.dll", "PRISM", "AssembleCharacter",
			[](const MethodInfo* method) {
				if (method == nullptr || method->name == nullptr || method->parameters_count != 2)
					return false;
				const auto parameterType = il2cpp_symbols::il2cpp_method_get_param_type_name(method, 1);
				return 0 == strcmp(method->name, "AssembleFileCache") &&
					parameterType != nullptr && 0 == strcmp(parameterType, "UnitIdol");
			});
		auto AssembleCharacter_AssembleFileCache_addr = AssembleCharacter_AssembleFileCache_method != nullptr
			? AssembleCharacter_AssembleFileCache_method->methodPointer : 0;

		auto SpawnCharacter_CreateCharacter_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Interactions.dll", "PRISM.Interactions",
			"SpawnCharacter", "CreateCharacter", 1
		);

		auto AssembleCharacter_ApplyParam_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"AssembleCharacter", "ApplyParam", 6
		);
		/*
		auto AssembleCharacter_ApplyParam_addr = il2cpp_symbols::find_method("PRISM.Legacy.dll", "PRISM", "AssembleCharacter", [=](const MethodInfo* mtd) {
			const std::string mtdName = mtd->name;

			if ((mtdName == "ApplyParam") && (mtd->parameters_count == 6)) {
				if (mtd->methodPointer != AssembleCharacter_ApplyParam_mdl_addr) {
					return true;
				}
			}

			return false;
			});*/

		auto MainThreadDispatcher_LateUpdate_addr = il2cpp_symbols::get_method_pointer(
			"UniRx.dll", "UniRx",
			"MainThreadDispatcher", "LateUpdate", 0
		);

		auto LiveMVUnit_GetMemberChangeRequestData_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM.Live",
			"LiveMVUnit", "GetMemberChangeRequestData", 3
		);

		auto LiveMVUnitMemberChangePresenter_klass = il2cpp_symbols::get_class("PRISM.Adapters.dll", "PRISM.Adapters", "LiveMvUnitMemberChangePresenter");
		auto LiveMVUnitMemberChangePresenter_c__DisplayClass7_0_klass
			= il2cpp_symbols::find_nested_class_from_name(LiveMVUnitMemberChangePresenter_klass, "<>c__DisplayClass5_0");
		auto LiveMVUnitMemberChangePresenter_c__DisplayClass7_0_klass_initializeAsync_b__4_d_klass
			= il2cpp_symbols::find_nested_class_from_name(LiveMVUnitMemberChangePresenter_c__DisplayClass7_0_klass, "<<InitializeAsync>b__0>d");
		auto LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_method =
			il2cpp_class_get_method_from_name(LiveMVUnitMemberChangePresenter_c__DisplayClass7_0_klass_initializeAsync_b__4_d_klass, "MoveNext", 0);
		uintptr_t LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_addr = NULL;

		if (LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_method) {
			LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_addr = LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_method->methodPointer;
		}
		else {
			printf("LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext_method not found.\n");
		}

		auto MvUnitSlotGenerator_NewMvUnitSlot_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"MvUnitSlotGenerator", "NewMvUnitSlot", 2
		);

		//auto CheckVocalSeparatedSatisfy_addr = il2cpp_symbols::get_method_pointer(
		//	"PRISM.Legacy.dll", "PRISM.Live",
		//	"MusicData", "CheckVocalSeparatedSatisfy", 1
		//);
		//auto CheckLimitedVocalSeparatedSatisfy_2_addr = il2cpp_symbols::get_method_pointer(
		//	"PRISM.Legacy.dll", "PRISM.Live",
		//	"MusicData", "CheckLimitedVocalSeparatedSatisfy", 2
		//);

		auto CriWareErrorHandler_HandleMessage_addr = il2cpp_symbols::get_method_pointer(
			"CriMw.CriWare.Runtime.dll", "CriWare",
			"CriWareErrorHandler", "HandleMessage", 1
		);

		auto GGIregualDetector_ShowPopup_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"GGIregualDetector", "ShowPopup", 1
		);
		auto DMMGameGuard_NPGameMonCallback_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"DMMGameGuard", "NPGameMonCallback", 2
		);
		auto DMMGameGuard_Setup_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"DMMGameGuard", "Setup", 0
		);
		auto DMMGameGuard_SetCheckMode_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"DMMGameGuard", "SetCheckMode", 1
		);
		/*
		CloseNPGameMon = reinterpret_cast<decltype(CloseNPGameMon)>(il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"DMMGameGuard", "CloseNPGameMon", 0
		));*/

		auto set_fps_addr = il2cpp_symbols_logged::il2cpp_resolve_icall("UnityEngine.Application::set_targetFrameRate(System.Int32)");
		auto set_vsync_count_addr = il2cpp_symbols_logged::il2cpp_resolve_icall("UnityEngine.QualitySettings::set_vSyncCount(System.Int32)");
		auto Unity_Quit_addr = il2cpp_symbols_logged::il2cpp_resolve_icall("UnityEngine.Application::Quit(System.Int32)");


		auto assemblyLoad = reinterpret_cast<void* (*)(Il2CppString*)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.Reflection",
				"Assembly", "Load", 1)
			);
		auto assemblyGetType = reinterpret_cast<Il2CppReflectionType * (*)(void*, Il2CppString*)>(
			il2cpp_symbols::get_method_pointer("mscorlib.dll", "System.Reflection",
				"Assembly", "GetType", 1)
			);
		auto reflectionAssembly = assemblyLoad(il2cpp_string_new("mscorlib"));
		auto reflectionType = assemblyGetType(
			reflectionAssembly, il2cpp_string_new("System.Collections.Generic.Dictionary`2[System.Int32, PRISM.Module.Networking.ICostumeStatus]"));
		auto dic_klass = il2cpp_class_from_system_type(reflectionType);
		auto dic_int_ICostumeStatus_add_addr = il2cpp_class_get_method_from_name(dic_klass, "Add", 2)->methodPointer;

		auto GetCostumeListReply_get_CostumeList_addr = il2cpp_symbols::get_method_pointer("PRISM.Module.Networking.dll",
			"PRISM.Module.Networking.Stub.Api", "GetCostumeListReply", "get_CostumeList", 0);
		auto GetCostumeListReply_get_HairstyleList_addr = il2cpp_symbols::get_method_pointer("PRISM.Module.Networking.dll",
			"PRISM.Module.Networking.Stub.Api", "GetCostumeListReply", "get_HairstyleList", 0);
		auto GetCostumeListReply_get_AccessoryList_addr = il2cpp_symbols::get_method_pointer("PRISM.Module.Networking.dll",
			"PRISM.Module.Networking.Stub.Api", "GetCostumeListReply", "get_AccessoryList", 0);

		// [DIAG] v17
		auto CostumePartViewModel_getStatus_addr = il2cpp_symbols::get_method_pointer("PRISM.Adapters.dll",
			"PRISM.Adapters.CostumeChange", "CostumePartViewModel", "_getStatus", 2);
		auto CostumePartViewModel_ctor5_addr = il2cpp_symbols::get_method_pointer("PRISM.Adapters.dll",
			"PRISM.Adapters.CostumeChange", "CostumePartViewModel", ".ctor", 5);

		// [PATCH] v20 - find the accessory ctor (IAccessoryStatus, ISet<int>, ISet<int>).
		// The hairstyle ctor has the same name/arity, so disambiguate by the first
		// parameter's type name.
		uintptr_t CostumePartViewModel_ctorAcc_addr = 0;
		try {
			auto cpvm_klass = ViewDiag::find_class_anywhere("PRISM.Adapters.CostumeChange", "CostumePartViewModel");
			if (cpvm_klass) {
				void* iter = nullptr;
				while (auto mtd = il2cpp_class_get_methods(cpvm_klass, &iter)) {
					if (!mtd->methodPointer) continue;
					const char* nm = il2cpp_method_get_name(mtd);
					if (!nm || strcmp(nm, ".ctor") != 0) continue;
					if (il2cpp_method_get_param_count(mtd) != 3) continue;
					const char* p0n = il2cpp_symbols::il2cpp_method_get_param_type_name(mtd, 0);
					if (p0n && strstr(p0n, "IAccessoryStatus")) {
						CostumePartViewModel_ctorAcc_addr = (uintptr_t)mtd->methodPointer;
						break;
					}
				}
			}
		}
		catch (...) {}
		printf("CostumePartViewModel_ctorAcc found at 0x%p\n", (void*)CostumePartViewModel_ctorAcc_addr);

		// [DIAG] v20 - which flag the footer flips when an accessory is selected.
		auto CostumeChangeFooterView_SetShowDecide_addr = (uintptr_t)ViewDiag::find_method_anywhere(
			"PRISM.Interactions.CostumeChange", "CostumeChangeFooterView", "SetShowDecide", 1
		);

		auto LiveMVUnitConfirmationModel_ctor_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Service.dll", "PRISM.Service.Live",
			"LiveMvUnitConfirmationModel", ".ctor", 5
		);

		auto RunwayUnitConfirmationModel_ctor_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters",
			"RunwayUnitConfirmationModel", ".ctor", 6
		);

		auto SwayString_SetupPoint_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM",
			"SwayString", "SetupPoint", 0
		);

		auto CostumeChangeViewModel_ctor_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", ".ctor", 6
		);

		auto LiveMVStartData_ctor_addr = il2cpp_symbols::get_method_pointer(
			"PRISM.Legacy", "PRISM.Live",
			"LiveMVStartData", ".ctor", 9
		);


		auto LiveStartDataExtensions_PreLoadAsync_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Legacy.dll", "PRISM.Live",
			"LiveStartDataExtensions", "PreLoadAsync", 1
		);

		auto Subject_OnNext_addr = GetSubject_OnNext_addr();

		auto MagicaCloth_BuildAndRun_addr = il2cpp_symbols_logged::get_method_pointer(
			"MagicaClothV2.dll", "MagicaCloth2",
			"MagicaCloth", "BuildAndRun", 0
		);

		auto MagicaCloth_SetParameterChange_addr = il2cpp_symbols_logged::get_method_pointer(
			"MagicaClothV2.dll", "MagicaCloth2",
			"MagicaCloth", "SetParameterChange", 0
		);

		auto MagicaClothController_get_Inertia_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Module.CustomMagicaCloth.dll", "PRISM.Module.CustomMagicaCloth",
			"MagicaClothController", "get_Inertia", 0
		);

		auto MagicaClothController_get_Radius_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Module.CustomMagicaCloth.dll", "PRISM.Module.CustomMagicaCloth",
			"MagicaClothController", "get_Radius", 0
		);

		auto BodyParamFloatProperty__ctor_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Module.CustomMagicaCloth.dll", "PRISM.Module.CustomMagicaCloth",
			"BodyParamFloatProperty", ".ctor", 0
		);

		auto BodyParamFloatProperty__getValue_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Module.CustomMagicaCloth.dll", "PRISM.Module.CustomMagicaCloth",
			"BodyParamFloatProperty", "_getValue", 1
		);

		auto MagicaClothController_Awake_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Module.CustomMagicaCloth.dll", "PRISM.Module.CustomMagicaCloth",
			"MagicaClothController", "Awake", 0
		);

		auto CostumeChangeViewModel_Apply_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange", "CostumeChangeViewModel", "Apply", 0
		);
		fp_CostumeChangeViewModel_Apply = reinterpret_cast<void(*)(void*)>(CostumeChangeViewModel_Apply_addr);

		auto CostumeChangeViewModel__ctor_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", ".ctor", 6
		);

		auto CostumeChangeViewModel_CanDecide0_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", "CanDecide", 0
		);

		auto CostumeChangeViewModel_CanDecide2_addr = il2cpp_symbols_logged::get_method_pointer(
			"PRISM.Adapters.dll", "PRISM.Adapters.CostumeChange",
			"CostumeChangeViewModel", "CanDecide", 2
		);

#pragma endregion
		ADD_HOOK(SetResolution, "SetResolution at %p");
		ADD_HOOK_1(StoryExtensions_IsLocked);
		ADD_HOOK_1(DioramaProductViewModel_IsLocked);
		ADD_HOOK_1(RunwayPoseSettingContentViewModel_ctor);
		ADD_HOOK(LocalizationManager_GetTextOrNull, "LocalizationManager_GetTextOrNull at %p");
		ADD_HOOK(GetResolutionSize, "GetResolutionSize at %p");
		ADD_HOOK(AssetBundle_LoadAsset, "AssetBundle_LoadAsset at %p");
		ADD_HOOK(LiveMVOverlayView_UpdateLyrics, "LiveMVOverlayView_UpdateLyrics at %p");
		ADD_HOOK(TimelineController_SetLyric, "TimelineController_SetLyric at %p");
		ADD_HOOK(get_baseCamera, "get_baseCamera at %p");
		ADD_HOOK(Unity_get_position, "Unity_get_position at %p");
		ADD_HOOK(Unity_set_position, "Unity_set_position at %p");
		ADD_HOOK(Unity_get_fieldOfView, "Unity_get_fieldOfView at %p");
		ADD_HOOK(Unity_set_fieldOfView, "Unity_set_fieldOfView at %p");
		ADD_HOOK(Unity_InternalLookAt, "Unity_InternalLookAt at %p");
		ADD_HOOK(Unity_set_nearClipPlane, "Unity_set_nearClipPlane at %p");
		ADD_HOOK(Unity_get_nearClipPlane, "Unity_get_nearClipPlane at %p");
		ADD_HOOK(Unity_get_farClipPlane, "Unity_get_farClipPlane at %p");
		ADD_HOOK(Unity_set_farClipPlane, "Unity_set_farClipPlane at %p");
		ADD_HOOK(Unity_get_rotation, "Unity_get_rotation at %p");
		ADD_HOOK(Unity_set_rotation, "Unity_set_rotation at %p");

		ADD_HOOK(TMP_Text_set_text, "TMP_Text_set_text at %p");
		ADD_HOOK(UITextMeshProUGUI_Awake, "UITextMeshProUGUI_Awake at %p");
		ADD_HOOK(ScenarioManager_Init, "ScenarioManager_Init at %p");
		ADD_HOOK(DataFile_GetBytes, "DataFile_GetBytes at %p");
		//ADD_HOOK(UnsafeLoadBytesFromKey, "UnsafeLoadBytesFromKey at %p");
		ADD_HOOK(TextLog_AddLog, "TextLog_AddLog at %p");
		ADD_HOOK(InvokeMoveNext, "InvokeMoveNext at %p");
		// ADD_HOOK(Live_SetEnableDepthOfField, "Live_SetEnableDepthOfField at %p");
		ADD_HOOK(DepthOfFieldClip_CreatePlayable, "DepthOfFieldClip_CreatePlayable at %p");
		//ADD_HOOK(PostProcess_DepthOfFieldClip_CreatePlayable, "PostProcess_DepthOfFieldClip_CreatePlayable at %p");
		// ADD_HOOK(Live_Update, "Live_Update at %p");
		//ADD_HOOK(LiveCostumeChangeView_setTryOnMode, "LiveCostumeChangeView_setTryOnMode at %p");
		//ADD_HOOK(LiveCostumeChangeView_setIdolCostume, "LiveCostumeChangeView_setIdolCostume at %p");
		//ADD_HOOK(LiveCostumeChangeModel_GetDress, "LiveCostumeChangeModel_GetDress at %p");
		//ADD_HOOK(LiveCostumeChangeModel_GetHairstyle, "LiveCostumeChangeModel_GetHairstyle at %p");
		//ADD_HOOK(LiveCostumeChangeModel_GetAccessory, "LiveCostumeChangeModel_GetAccessory at %p");
		//ADD_HOOK(LiveCostumeChangeModel_ctor, "LiveCostumeChangeModel_ctor at %p");
		ADD_HOOK_1(AssembleCharacter_AssembleFileCache);
		ADD_HOOK_1(SpawnCharacter_CreateCharacter);
		ADD_HOOK(AssembleCharacter_ApplyParam, "AssembleCharacter_ApplyParam at %p");
		ADD_HOOK(MainThreadDispatcher_LateUpdate, "MainThreadDispatcher_LateUpdate at %p");
		// [PATCH] enabled - these feed checkAndAddCostume() so every costume the server
		// sends gets isUnlocked_ = true (the "real" unlock the preview screen shows).
		ADD_HOOK(dic_int_ICostumeStatus_add, "dic_int_ICostumeStatus_add at %p");
		ADD_HOOK(GetCostumeListReply_get_CostumeList, "GetCostumeListReply_get_CostumeList at %p");
		ADD_HOOK(GetCostumeListReply_get_HairstyleList, "GetCostumeListReply_get_HairstyleList at %p");
		ADD_HOOK(GetCostumeListReply_get_AccessoryList, "GetCostumeListReply_get_AccessoryList at %p");
		// [DIAG] v17 - trace the part-level unlock decision in the costume-change UI
		ADD_HOOK(CostumePartViewModel_getStatus, "CostumePartViewModel_getStatus at %p");
		ADD_HOOK(CostumePartViewModel_ctor5, "CostumePartViewModel_ctor5 at %p");
		// [PATCH] v20 - accessory parts constructed as Unlocked + footer decide fix.
		if (CostumePartViewModel_ctorAcc_addr) {
			ADD_HOOK(CostumePartViewModel_ctorAcc, "CostumePartViewModel_ctorAcc at %p");
		}
		if (CostumeChangeFooterView_SetShowDecide_addr) {
			ADD_HOOK_1(CostumeChangeFooterView_SetShowDecide);
		}
		ADD_HOOK(LiveMVUnitConfirmationModel_ctor, "LiveMVUnitConfirmationModel_ctor at %p");
		ADD_HOOK(RunwayUnitConfirmationModel_ctor, "RunwayUnitConfirmationModel_ctor at %p");
		ViewDiag::InstallHooks(); // [DIAG] v15 - view connector / viewMapping diagnostics
		ADD_HOOK(SwayString_SetupPoint, "SwayString_SetupPoint at %p");
		ADD_HOOK(LiveMVUnit_GetMemberChangeRequestData, "LiveMVUnit_GetMemberChangeRequestData at %p");
		ADD_HOOK(LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext, "LiveMVUnitMemberChangePresenter_initializeAsync_b_4_MoveNext at %p");
		ADD_HOOK(MvUnitSlotGenerator_NewMvUnitSlot, "MvUnitSlotGenerator_NewMvUnitSlot at %p");
		//ADD_HOOK(CheckVocalSeparatedSatisfy, "CheckVocalSeparatedSatisfy at %p");
		//ADD_HOOK(CheckLimitedVocalSeparatedSatisfy_2, "CheckLimitedVocalSeparatedSatisfy_2 at %p");
		ADD_HOOK(CriWareErrorHandler_HandleMessage, "CriWareErrorHandler_HandleMessage at %p");
		ADD_HOOK(GGIregualDetector_ShowPopup, "GGIregualDetector_ShowPopup at %p");
		ADD_HOOK(DMMGameGuard_NPGameMonCallback, "DMMGameGuard_NPGameMonCallback at %p");
		// ADD_HOOK(DMMGameGuard_Setup, "DMMGameGuard_Setup at %p");
		ADD_HOOK(DMMGameGuard_SetCheckMode, "DMMGameGuard_SetCheckMode at %p");
		ADD_HOOK(set_fps, "set_fps at %p");
		ADD_HOOK(set_vsync_count, "set_vsync_count at %p");
		ADD_HOOK(Unity_Quit, "Unity_Quit at %p");

		ADD_HOOK(LiveMVStartData_ctor, "LiveMVStartData_ctor at %p");
		ADD_HOOK_1(LiveStartDataExtensions_PreLoadAsync);

		ADD_HOOK_1(Subject_OnNext);
		ADD_HOOK_1(MagicaCloth_BuildAndRun);
		ADD_HOOK_1(MagicaCloth_SetParameterChange);
		ADD_HOOK_1(MagicaClothController_get_Inertia);
		ADD_HOOK_1(MagicaClothController_get_Radius);
		//ADD_HOOK_1(BodyParamFloatProperty__ctor);
		//ADD_HOOK_1(BodyParamFloatProperty__getValue);
		ADD_HOOK_1(MagicaClothController_Awake);

		ADD_HOOK_1(CostumeChangeViewModel__ctor);
		ADD_HOOK_1(CostumeChangeViewModel_CanDecide0);
		ADD_HOOK_1(CostumeChangeViewModel_CanDecide2);
		ADD_HOOK_ADDR(PRISM.Adapters.dll, PRISM.Adapters.CostumeChange, CostumeChangeViewModel, RefreshViewModels, 0);
		// [PATCH] v7 - limited-time gate bypass (see the hooks above).
		// Resolve at runtime so a class that has no such getter is harmless.
#define INSTALL_LIMITED_TIME_GATE(klass) \
		{ \
			auto k = il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", #klass); \
			auto m = k ? il2cpp_class_get_method_from_name(k, "get_IsLimitedTimeUnlock", 0) : nullptr; \
			if (m && m->methodPointer) { \
				MH_CreateHook((void*)m->methodPointer, (void*)klass##_get_IsLimitedTimeUnlock_hook, &klass##_get_IsLimitedTimeUnlock_orig); \
				MH_EnableHook((void*)m->methodPointer); \
				printf("[v7] limited-time gate OFF on %s\n", #klass); \
			} \
			else { \
				printf("[v7] %s has no get_IsLimitedTimeUnlock\n", #klass); \
			} \
		}
		INSTALL_LIMITED_TIME_GATE(MstCostume)
		INSTALL_LIMITED_TIME_GATE(MstHairstyle)
		INSTALL_LIMITED_TIME_GATE(MstAccessory)
		INSTALL_LIMITED_TIME_GATE(MstProduceIdol)
		INSTALL_LIMITED_TIME_GATE(MstIdol)
		INSTALL_LIMITED_TIME_GATE(MstCharacterInfo)
		DumpMasterFields();
		// [PATCH] v9 - capture the client's error report (see the hook above)
		ADD_HOOK_ADDR(PRISM.Module.Networking.dll, PRISM.Module.Networking, ErrorHandler, Handle, 1);

		// [PATCH] master row dump for MstProduceIdol (see the hooks above)
		{
			std::ofstream f("master-dump.txt", std::ios::app);
			if (f.is_open()) f << "=== dump patch v7 active ===\n";
		}
		ADD_HOOK_ADDR(PRISM.Definitions.dll, PRISM.Definitions, MstProduceIdol, get_Id, 0);
		ADD_HOOK_ADDR(PRISM.Definitions.dll, PRISM.Definitions, MstProduceIdol, get_MstIdolId, 0);
		ADD_HOOK_ADDR(PRISM.Definitions.dll, PRISM.Definitions, MstProduceIdol, set_Id, 1);
		ADD_HOOK_ADDR(PRISM.Definitions.dll, PRISM.Definitions, MstProduceIdol, set_MstIdolId, 1);

		// permanent limited-time events: v14 - one-shot field WRITE on the
		// newest Shiny Runway row (see EventDates::ApplyPatch).  No hooks:
		// the four getter hooks were removed in v13 (their addresses are
		// ICF-shared with unrelated methods - hooking them crashed the game).
		// This block still installs nothing; it only reports the method
		// addresses and backing field offsets to runway-diag.txt.  The
		// applied dates are logged to mst-events-patch.txt.
		{
			auto k = il2cpp_symbols_logged::get_class("PRISM.Definitions.dll", "PRISM.Definitions", "MstEvent");
			std::ofstream d("runway-diag.txt", std::ios::app);
			if (d.is_open()) {
				d << "=== v14 EventDates diag (pid " << GetCurrentProcessId() << ") - no hooks, write patch in EventDates ===\n";
				d << "MstEvent klass=0x" << std::hex << (uintptr_t)k << std::dec;
				if (k) {
					const char* kn = il2cpp_class_get_name(k);
					const char* kns = il2cpp_class_get_namespace(k);
					d << " name=" << (kn ? kn : "?") << " ns=" << (kns ? kns : "?");
				}
				d << "\n";
			}
			auto reportOne = [&](const char* name, int argc) {
				auto m = k ? il2cpp_class_get_method_from_name(k, name, argc) : nullptr;
				if (!d.is_open()) return;
				d << name << "(" << argc << ")";
				if (m) {
					d << " mi=0x" << std::hex << (uintptr_t)m
						<< " ptr=0x" << (uintptr_t)m->methodPointer << std::dec;
					auto rt = il2cpp_method_get_return_type(m);
					if (rt) {
						const char* tn = il2cpp_type_get_name(rt);
						if (tn) d << " ret=" << tn;
					}
				}
				else d << " (not found)";
				d << "\n";
			};
			reportOne("get_Id", 0);
			reportOne("get_EventType", 0);
			reportOne("get_BeginDate", 0);
			reportOne("get_EndDate", 0);
			reportOne("get_DisplayEndDate", 0);
			reportOne("set_DisplayEndDate", 1);
			reportOne("DisplayEndDate", 1);
			static const char* kBacking[] = {
				"<Id>k__BackingField", "<EventType>k__BackingField",
				"<BeginDate>k__BackingField", "<EndDate>k__BackingField",
				"<DisplayEndDate>k__BackingField" };
			if (d.is_open() && k) {
				for (const char* bn : kBacking) {
					auto fi = il2cpp_symbols_logged::il2cpp_class_get_field_from_name(k, bn);
					d << "field " << bn << ": ";
					if (fi) d << "offset=" << fi->offset;
					else d << "(not found)";
					d << "\n";
				}
				d.flush();
			}
		}

		tools::AddNetworkingHooks();

		LoadReplacementTextures();
		printf("%zu textures are loaded to replace.\n", replacementTexureNames.size());

		on_hotKey_0 = []() {
			startSCGUI();
			// needPrintStack = !needPrintStack;
			};
		SCCamera::initCameraSettings();
		g_on_hook_ready();

		const auto gameVersionInfo = getGameVersions();
		wprintf(L"Plugin Loaded - Game Version: %ls, Resource Version: %ls\n", gameVersionInfo.gameVersion.c_str(), gameVersionInfo.resourceVersion.c_str());
	}
}

void uninit_hook()
{
	if (!mh_inited)
		return;

	MH_DisableHook(MH_ALL_HOOKS);
	MH_Uninitialize();
}

bool init_hook()
{
	if (mh_inited)
		return false;

	if (MH_Initialize() != MH_OK)
		return false;

	g_on_close = []() {
		uninit_hook();
		TerminateProcess(GetCurrentProcess(), 0);
		};

	mh_inited = true;

	MH_CreateHook(LoadLibraryW, load_library_w_hook, &load_library_w_orig);
	MH_EnableHook(LoadLibraryW);
	return true;
}

void RequestMvFormationTool(int action) {
	SoloUnlock::MvTools::request.store(action);
}

void RequestRandomMv(std::vector<int> songs, std::vector<int> actors, int kinds, int policy, int partsMode,
	int count, int interval, bool preferSongOutfit, int outfitSelectionMode, int outfitWearMode, int hairMode) {
	std::lock_guard lock(SoloUnlock::MvTools::queueMutex);
	SoloUnlock::MvTools::chosenSongs = std::move(songs);
	SoloUnlock::MvTools::chosenIdols = std::move(actors);
	SoloUnlock::MvTools::songKinds = kinds;
	SoloUnlock::MvTools::songPolicy = policy;
	SoloUnlock::MvTools::randomPartsMode = partsMode;
	SoloUnlock::MvTools::requestedCount = count;
	SoloUnlock::MvTools::requestedInterval = interval;
	SoloUnlock::MvTools::preferSongOutfit = preferSongOutfit;
	SoloUnlock::MvTools::randomOutfitMode = outfitSelectionMode;
	SoloUnlock::MvTools::randomOutfitWearMode = outfitWearMode;
	SoloUnlock::MvTools::randomHairMode = hairMode;
	SoloUnlock::MvTools::request.store(2);
}

void RequestMvOutfitTable(int action) { SoloUnlock::MvTools::request.store(action); }

std::vector<std::pair<int, std::string>> GetMvSavedOutfits() {
	std::vector<std::pair<int, std::string>> result;
	std::lock_guard lock(SoloUnlock::MvTools::queueMutex);
	for (int i = 0; i < static_cast<int>(SoloUnlock::MvTools::savedOutfits.size()); ++i)
		result.emplace_back(i, SoloUnlock::MvTools::savedOutfits[i].name);
	return result;
}

std::array<std::string, 3> GetMvOutfitSources() {
	SoloUnlock::MvTools::readToolData.store(true);
	std::lock_guard lock(SoloUnlock::MvTools::queueMutex);
	return SoloUnlock::MvTools::outfitSources;
}

std::shared_ptr<const SoloUnlock::MvTools::GroupList> GetMvPlaylistGroups(
	bool songs, const std::vector<int>& selectedSongs, bool filterToPartSingers) {
	using namespace SoloUnlock::MvTools;
	std::lock_guard lock(queueMutex);
	if (songs || !filterToPartSingers || !idolGroups) return songs ? songGroups : idolGroups;
	std::unordered_set<int> allowed;
	bool hasSelectedPartSong = false;
	for (int song : selectedSongs) {
		const auto found = partSingersBySong.find(song);
		if (found == partSingersBySong.end()) continue;
		hasSelectedPartSong = true;
		allowed.insert(found->second.begin(), found->second.end());
	}
	if (!hasSelectedPartSong || allowed.empty()) return idolGroups;
	auto filtered = std::make_shared<GroupList>();
	for (const auto& [groupId, groupName, items] : *idolGroups) {
		NamedEntries singers;
		for (const auto& item : items)
			if (allowed.contains(item.first)) singers.push_back(item);
		if (!singers.empty()) filtered->emplace_back(groupId, groupName, std::move(singers));
	}
	return filtered;
}

std::string GetMvFormationToolStatus() {
	std::lock_guard lock(SoloUnlock::MvTools::queueMutex);
	return SoloUnlock::MvTools::status;
}
