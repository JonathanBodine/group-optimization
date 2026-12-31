import GeneralDeltaChallenges.FocusView
import GeneralDeltaIP.DeviceCut.Expand

/-! # Cut bounds for views of a partition -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Module Binary Relations Pair Device.Cuts
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    {U : Space E} {Z : Space M} {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem mem_sides (whole : WholeView) {p : E → C} {q : C → Set M}
    (view : View U Z p q f) (A : Set C) {x : Bits E} (hx : x ∈ U)
    (zero : Set.EqOn (f x) 0 (seen q A)) : x ∈ sides U (p ⁻¹' A) := by
  have h := ((whole U Z p q f view x hx A).mp zero).1
  refine Submodule.mem_sup.mpr ⟨_,mem_onSet.mpr ⟨h,Set.support_indicator_subset⟩,
    _,mem_onSet.mpr ⟨U.sub_mem hx h,?_⟩,add_sub_cancel _ _⟩
  intro i hi hiA
  exact hi (sub_eq_zero.mpr (Set.indicator_of_mem hiA x).symm)

theorem viewOrder_of_parts (whole : WholeView) : ViewOrder := by
  intro E M C _ _ _ U Z p q f view A
  let g := (restrictCoords (ZMod 2) (seen q A)).comp f
  have sub : U ⊓ LinearMap.ker g ≤ sides U (p ⁻¹' A) := by
    rintro x ⟨hx,hz⟩
    exact mem_sides whole view A hx fun i hi ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
  have bound := Submodule.finrank_mono sub
  have dim := finrank_map_add_finrank_inf_ker U g
  have order := Device.Cuts.rank U (p ⁻¹' A)
  rw [← view.image,project,← Submodule.map_comp]
  change _ ≤ finrank (ZMod 2) (U.map g)
  linarith!

private theorem lift_side (whole : WholeView) {p : E → M}
    (view : View U Z p (units M) f) (A : Set M) :
    onSet Z A ≤ (onSet U (p ⁻¹' A)).map f := by
  intro z hz
  obtain ⟨hit,sub⟩ := mem_onSet.mp hz
  rw [← view.image] at hit
  obtain ⟨x,hx,rfl⟩ := hit
  have zero : Set.EqOn (f x) 0 (seen (units M) Aᶜ) := by
    rintro i ⟨j,hj,hij⟩
    change i = j at hij
    subst j
    exact by_contra fun nz ↦ hj (sub nz)
  obtain ⟨hu,hk⟩ := (whole U Z p (units M) f view x hx Aᶜ).mp zero
  refine ⟨_,mem_onSet.mpr ⟨U.sub_mem hx hu,?_⟩,?_⟩
  · intro i hi
    by_contra hn
    exact hi (sub_eq_zero.mpr (Set.indicator_of_mem (show i ∈ p ⁻¹' Aᶜ from hn) x).symm)
  · rw [map_sub,LinearMap.mem_ker.mp hk,sub_zero]

theorem unitOrder_of_parts (whole : WholeView) : UnitOrder := by
  intro E M _ _ U Z p f view A
  have sub : sides Z A ≤ (sides U (p ⁻¹' A)).map f := by
    rw [sides,sides,Submodule.map_sup]
    exact sup_le_sup (lift_side whole view A) (lift_side whole view Aᶜ)
  have ker : U ⊓ LinearMap.ker f ≤ sides U (p ⁻¹' A) ⊓ LinearMap.ker f := by
    rintro x ⟨hx,hz⟩
    exact ⟨mem_sides whole view A hx (fun i _ ↦ congrFun (LinearMap.mem_ker.mp hz) i),hz⟩
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono ker
  have dim := finrank_map_add_finrank_inf_ker U f
  rw [view.image] at dim
  have := finrank_map_add_finrank_inf_ker (sides U (p ⁻¹' A)) f
  have := Device.Cuts.rank U (p ⁻¹' A)
  have := Device.Cuts.rank Z A
  linarith!

end GroupOptimization.GeneralDeltaIP.Focus
