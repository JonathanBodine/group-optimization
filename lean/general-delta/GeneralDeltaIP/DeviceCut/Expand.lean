import GeneralDeltaChallenges.DeviceFrame
import GeneralDeltaIP.Pair.Restrict
import GeneralDeltaIP.Binary.CutOrder

/-! # Expanding cuts from readings to physical blocks -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Module Binary Function Relations Pair

namespace Cuts

variable {E C M : Type} {t : E → C} {s : M → C} {Y U : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

def sides (U : Space E) (S : Set E) := onSet U S ⊔ onSet U Sᶜ

theorem rank [Fintype E] (U : Space E) (S : Set E) :
    cutOrder U S + finrank (ZMod 2) (sides U S) = finrank (ZMod 2) U := by
  have zero : onSet U S ⊓ onSet U Sᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    funext i
    by_contra nz
    exact (mem_onSet.mp hx.2).2 nz ((mem_onSet.mp hx.1).2 nz)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (onSet U S) (onSet U Sᶜ)
  rw [zero,finrank_bot,add_zero] at dim
  have eq (A : Set E) : finrank (ZMod 2) (onSet U A) + finrank (ZMod 2) (project U Aᶜ) =
      finrank (ZMod 2) U := by
    have h := finrank_sectionSpace_add_finrank_project U A
    rw [finrank_sectionSpace_eq_finrank_inf_ker] at h
    exact h
  have := eq S
  have h := eq Sᶜ
  rw [compl_compl] at h
  have := cutOrder_add_finrank U S
  rw [sides,dim]
  linarith!

theorem blocks (frame : Frame t s Y f) (real : Realizes Y f U) (B : Set C)
    {x : Bits E} (hx : x ∈ U) (sub : support (f x) ⊆ s ⁻¹' B) :
    (t ⁻¹' B).indicator x ∈ onSet U (t ⁻¹' B) ∧ f ((t ⁻¹' B).indicator x) = f x := by
  have eq : f ((t ⁻¹' B).indicator x) = f x := by
    rw [frame.blockMap B x (real.1 hx)]
    funext i
    by_cases hi : i ∈ s ⁻¹' B
    · exact Set.indicator_of_mem hi _
    rw [Set.indicator_of_notMem hi]
    exact (by_contra fun nz ↦ hi (sub nz) : f x i = 0).symm
  refine ⟨mem_onSet.mpr ⟨?_,Set.support_indicator_subset⟩,eq⟩
  have diff : (t ⁻¹' B).indicator x - x ∈ U :=
    real.2 ⟨Y.sub_mem (frame.blocks B x (real.1 hx)) (real.1 hx),
      LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  simpa using U.add_mem diff hx

theorem lift (frame : Frame t s Y f) (real : Realizes Y f U) {A : Set M} {B : Set C}
    (sub : ∀ z ∈ U.map f, support z ⊆ A → support z ⊆ s ⁻¹' B) :
    onSet (U.map f) A ≤ (onSet U (t ⁻¹' B)).map f := by
  intro z hz
  obtain ⟨hit,sup⟩ := mem_onSet.mp hz
  have hs := sub z hit sup
  obtain ⟨x,hx,rfl⟩ := hit
  exact ⟨_,blocks frame real B hx hs⟩

theorem kernel (frame : Frame t s Y f) (real : Realizes Y f U) (B : Set C) :
    U ⊓ LinearMap.ker f ≤ sides U (t ⁻¹' B) ⊓ LinearMap.ker f := by
  rintro x ⟨hx,hz⟩
  have all (D : Set C) : support (f x) ⊆ s ⁻¹' D := by
    simp [LinearMap.mem_ker.mp hz]
  refine ⟨Submodule.mem_sup.mpr ⟨_,(blocks frame real B hx (all B)).1,_,
    (blocks frame real Bᶜ hx (all Bᶜ)).1,?_⟩,hz⟩
  funext i
  by_cases hi : t i ∈ B <;> simp [Set.indicator,hi]

end Cuts

theorem expandCut : ExpandCut := by
  intro E M C _ _ _ t s Y f frame U real A B assigns
  have sub : Cuts.sides (U.map f) A ≤ (Cuts.sides U (t ⁻¹' B)).map f := by
    rw [Cuts.sides,Cuts.sides,Submodule.map_sup]
    exact sup_le_sup (Cuts.lift frame real assigns.1)
      (Cuts.lift frame real (B := Bᶜ) assigns.2)
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono (Cuts.kernel frame real B)
  have := finrank_map_add_finrank_inf_ker U f
  have := finrank_map_add_finrank_inf_ker (Cuts.sides U (t ⁻¹' B)) f
  have := Cuts.rank U (t ⁻¹' B)
  have := Cuts.rank (U.map f) A
  linarith!

end GroupOptimization.GeneralDeltaIP.Device
