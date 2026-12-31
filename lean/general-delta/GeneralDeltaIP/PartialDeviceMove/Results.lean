import GeneralDeltaChallenges.PartialDeviceAlign
import GeneralDeltaIP.PartialDeviceChange.Results

/-! # Transporting a device step back to its original physical labels -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Device Replication

theorem moveStep : MoveStep := by
  intro E M C F _ _ _ _ t s Y f U W Z h e fr pol near realizes
  refine ⟨C,inferInstance,t ∘ e.symm,s,copies Y e.symm,W,Z,f.comp (read (ZMod 2) e),
    changeLabels t s Y f fr e.symm,pol,near,⟨?_,?_⟩,?_⟩
  · have back : copies (copies Z e) e.symm = Z := copies_leftInverse Z e.apply_symm_apply
    exact back.ge.trans (Submodule.map_mono realizes.1)
  · rintro x ⟨hx,zero⟩
    have mem : read (ZMod 2) e x ∈ copies (copies Y e.symm) e := ⟨x,hx,rfl⟩
    rw [copies_leftInverse Y e.symm_apply_apply] at mem
    obtain ⟨z,hz,eq⟩ := realizes.2 ⟨mem,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp zero)⟩
    exact (read_injective e.surjective eq) ▸ hz
  rw [Submodule.map_comp]
  rfl

end GroupOptimization.GeneralDeltaIP.PartialDevice
