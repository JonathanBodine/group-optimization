import GeneralDeltaChallenges.DeviceLimits
import GeneralDeltaIP.DeviceInputs.Results
import GeneralDeltaIP.DeviceSplit.Results
import GeneralDeltaIP.DeviceOrdinary.Results
import GeneralDeltaIP.DeviceSteps.Results

/-! # From arbitrary two-input relations to the split form -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

theorem Inputs.map_feed (h : Inputs t u R) (Q : Space I)
    (eq : ∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) :
    (feed R Q).map f = Q.map (LinearMap.pi g) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,⟨hv,mem⟩,rfl⟩,rfl⟩
    exact ⟨_,Submodule.mem_comap.mp mem,(eq v hv).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨v,hv,rfl⟩ := h.choose z
  exact ⟨_,⟨v,⟨hv,hz⟩,rfl⟩,eq v hv⟩

theorem realizes_feed (Q : Space I)
    (ker : R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R) :
    Realizes (R.map (phys E I)) f (feed R Q) := by
  refine ⟨Submodule.map_mono inf_le_left,?_⟩
  rw [ker]
  rintro _ ⟨x,⟨hx,zero⟩,rfl⟩
  exact ⟨x,⟨hx,Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp zero]; exact Q.zero_mem)⟩,rfl⟩

theorem normalize : Normalize := by
  rintro E M _ _ _ V ⟨I,C,_,_,t,u,R,s,g,h,L,le,rfl⟩
  obtain ⟨f,list,eq,ker⟩ := inputList _ _ _ _ _ h L
  obtain ⟨t',fr⟩ := splitFrame _ _ _ _ list
  refine ⟨C × Option M,inferInstance,t',split s,_,f,fr,realizes_feed _ ker,?_⟩
  rw [h.map_feed _ eq,Submodule.map_comap_eq,inf_eq_right.mpr le]

theorem singleStep : SingleStep := by
  intro E M _ _ U W Z V h pol edit raw
  obtain ⟨C,_,t,s,Y,f,fr,mem,eq⟩ := normalize _ _ raw
  exact ⟨C,‹_›,t,s,Y,W,Z,f,fr,pol,edit,mem,eq⟩

theorem emptyStep : EmptyStep := by
  intro E _ U W Z h pol edit
  exact singleStep U W Z Z h pol edit (ordinary Z)

theorem oneCompression : OneCompression := by
  intro k h g mono
  obtain ⟨a,b,bound⟩ := twoCompressions k h g mono
  refine ⟨a,b,?_⟩
  intro E M _ _ U V flags cuts step join
  exact bound U V V flags cuts step
    (emptyStep V V V h (.inl rfl) (by rw [distance_self]; exact Nat.zero_le _)) join

end GroupOptimization.GeneralDeltaIP.Device
