import GeneralDeltaChallenges.DeviceInputs
import GeneralDeltaIP.WingCost.Basic

/-! # Every detected form only uses inputs in its own block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

theorem Inputs.choose (h : Inputs t u R) (z : Bits I) :
    ∃ v ∈ R, marks E I v = z := by
  change z ∈ R.map (marks E I)
  rw [h.full]
  exact Submodule.mem_top

theorem Inputs.mask (h : Inputs t u R) (A : Set C) {v : Bits (E ⊕ I)} (hv : v ∈ R) :
    ∃ w ∈ R, phys E I w = (t ⁻¹' A).indicator (phys E I v) ∧
      marks E I w = (u ⁻¹' A).indicator (marks E I v) := by
  refine ⟨_,h.blocks A _ hv,?_,?_⟩
  · funext i
    change (Sum.elim t u ⁻¹' A).indicator v (Sum.inl i) = _
    by_cases hi : t i ∈ A <;> simp [hi]
    rfl
  · funext i
    change (Sum.elim t u ⁻¹' A).indicator v (Sum.inr i) = _
    by_cases hi : u i ∈ A <;> simp [hi]
    rfl

theorem localForm : LocalForm := by
  rintro E I C _ _ _ t u R h i a ⟨_,P,sub,pins⟩ z
  obtain ⟨v,hv,rfl⟩ := h.choose z
  obtain ⟨w,hw,eq,acts⟩ := h.mask {i} hv
  rw [← acts,← sub_eq_zero,← map_sub,← map_sub,← LinearMap.mem_ker,← pins]
  refine ⟨_,Wing.mem_center_iff.mpr ⟨R.sub_mem hw hv,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  change phys E I (w-v) e = 0
  rw [map_sub,Pi.sub_apply,eq,Set.indicator_of_mem (sub he),sub_self]

theorem Catalog.detected (L : Catalog t R s g) (j : M) :
    Detected R (t ⁻¹' {s j}) (g j) := (L.exactList _ _).mpr ⟨j,rfl,rfl⟩

theorem Catalog.act [Fintype E] [Fintype I] [Fintype C] (L : Catalog t R s g)
    (h : Inputs t u R) (A : Set C) (z : Bits I) :
    LinearMap.pi g ((u ⁻¹' A).indicator z) = (s ⁻¹' A).indicator (LinearMap.pi g z) := by
  funext j
  have loc := localForm _ _ _ h _ _ (L.detected j)
  rw [LinearMap.pi_apply,← loc]
  by_cases eq : s j ∈ A
  · rw [Set.indicator_of_mem (show j ∈ s ⁻¹' A from eq), LinearMap.pi_apply,← loc z]
    congr 1
    funext i
    by_cases hi : u i = s j <;> simp [hi,eq]
  rw [Set.indicator_of_notMem (show j ∉ s ⁻¹' A from eq)]
  have zero : (u ⁻¹' {s j}).indicator ((u ⁻¹' A).indicator z) = 0 := by
    funext i
    by_cases hi : u i = s j <;> simp [hi,eq]
  rw [zero,map_zero]

end GroupOptimization.GeneralDeltaIP.Device
