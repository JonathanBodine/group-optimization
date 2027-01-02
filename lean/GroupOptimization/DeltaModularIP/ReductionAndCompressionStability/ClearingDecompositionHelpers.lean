import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem triangleCells_aux_factor {U W Z : Type} [AddCommGroup U]
    [Module (ZMod 2) U] [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup Z]
    [Module (ZMod 2) Z] (f : U →ₗ[ZMod 2] W) (g : U →ₗ[ZMod 2] Z)
    (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ r : W →ₗ[ZMod 2] Z, ∀ x, r (f x) = g x := by
  let q := (LinearMap.ker f).liftQ f le_rfl
  have inj : LinearMap.ker q = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  refine ⟨((LinearMap.ker f).liftQ g h).comp q.leftInverse, fun x ↦ ?_⟩
  change (LinearMap.ker f).liftQ g h (q.leftInverse (q ((LinearMap.ker f).mkQ x))) = _
  rw [LinearMap.leftInverse_apply_of_inj inj]
  rfl

theorem clearingDecomposition_aux_eval {V : BinarySpace E} {D : C → Set E}
    {J : Set E} (h : Clearing V D J) (s : Finset C) (x : C → E → ZMod 2)
    (hx : ∀ i ∈ s, x i ∈ cleared V (D i)ᶜ)
    (i) (hi : i ∈ s) (e) (he : e ∈ D i) : (∑ j ∈ s, x j) e = x i e := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
  intro j hj ne
  exact (Shared.Wing.mem_center_iff.mp (hx j hj)).2 _
    (fun hj' ↦ Set.disjoint_left.mp (h.disjoint ne) hj' he)

theorem clearingDecomposition_aux_sum [Fintype C] {V : BinarySpace E} {D : C → Set E}
    {J : Set E} (h : Clearing V D J) {x : E → ZMod 2}
    (hx : x ∈ ⨆ i, cleared V (D i)ᶜ) :
    ∃ y : C → E → ZMod 2, (∀ i, y i ∈ cleared V (D i)ᶜ) ∧
      ∑ i, y i = x ∧ ∀ i e, e ∈ D i → x e = y i e := by
  have mem : x ∈ ⨆ i ∈ (Finset.univ : Finset C), cleared V (D i)ᶜ := by simpa using hx
  obtain ⟨y, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp mem
  exact ⟨fun i ↦ (y i).val, fun i ↦ (y i).property, rfl, fun i ↦
    clearingDecomposition_aux_eval h _ _ (fun j _ ↦ (y j).property) _ (Finset.mem_univ i)⟩

end GroupOptimization.DeltaModularIP.Reduction
end
