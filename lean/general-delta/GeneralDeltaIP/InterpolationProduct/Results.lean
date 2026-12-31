import GeneralDeltaChallenges.InterpolationParity
import GeneralDeltaIP.RepairProduct.Results
import GeneralDeltaIP.RepairTable.Results

/-! # Product closure of laminar equations and pair generation of their solutions -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Function Binary
open scoped Classical

private theorem nested_product {I : Type} {x y : Bits I} (h : nested x y) :
    x*y = x ∨ x*y = y ∨ x*y = 0 := by
  have smaller (v w : Bits I) (sub : support v ⊆ support w) : v*w = v := by
    funext i
    change v i * w i = v i
    by_cases zero : v i = 0
    · rw [zero,zero_mul]
    have one : w i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (sub zero)
    rw [one,mul_one]
  rcases h with sub|sub|apart
  · exact .inl (smaller x y sub)
  · exact .inr (.inl ((mul_comm x y).trans (smaller y x sub)))
  right
  right
  funext i
  change x i * y i = 0
  by_cases zero : x i = 0
  · rw [zero,zero_mul]
  exact mul_eq_zero_of_right _ (by_contra fun hit ↦ Set.disjoint_left.mp apart zero hit)

theorem laminarProduct : LaminarProduct := by
  intro I J _ _ f D lam
  let W := rows f D ⊔ Submodule.span (ZMod 2) {(1 : Bits I)}
  have row (i) (hi : i ∈ D) : f i ∈ W :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨i,hi,rfl⟩)
  -- Multiplication by a fixed word is linear, so it suffices to test the generators.
  have extend (x : Bits I) (hx : x ∈ W) (test : ∀ i ∈ D, x * f i ∈ W) :
      ∀ y ∈ W, x*y ∈ W := by
    let L : Bits I →ₗ[ZMod 2] Bits I :=
      LinearMap.pi fun i ↦ x i • (LinearMap.proj i : Bits I →ₗ[ZMod 2] ZMod 2)
    have stable : W ≤ W.comap L := by
      apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        exact test i hi
      apply Submodule.span_le.mpr
      rintro _ rfl
      change x * 1 ∈ W
      rwa [mul_one]
    exact fun _ hy ↦ stable hy
  intro x hx
  refine extend x hx ?_
  intro i hi
  rw [mul_comm]
  refine extend _ (row i hi) ?_ x hx
  intro j hj
  rcases nested_product (lam i hi j hj) with eq|eq|eq <;> rw [eq]
  · exact row i hi
  · exact row j hj
  exact W.zero_mem

theorem laminarPairs : LaminarPairs := by
  rintro I J _ _ f D k ⟨g,lam,rank⟩
  refine ⟨parity (rows g D),(generatedDual _).mpr ?_,?_⟩
  · rw [parity,dual_dual]
    exact laminarProduct g D lam
  have bound := spanDistance f g D (rows (f-g) D)
    (fun i hi ↦ Submodule.subset_span ⟨i,hi,rfl⟩)
  unfold parity
  rw [dual_sup,dual_sup]
  exact (distance_inf_le _ _ _).trans ((distance_dual _ _).le.trans (bound.trans rank))

end GroupOptimization.GeneralDeltaIP.Interpolation
