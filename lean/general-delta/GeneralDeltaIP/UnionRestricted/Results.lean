import GeneralDeltaIP.UnionPacking.Results
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Restricting to the support of selected parts

The sum of the selected parts restricts to the all-ones word. In
the other direction, padding any disjoint family by zero gives a
packing on the union of the original supports.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix RaiseSheet

theorem union_restricted {N h m c : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ} (hz : ∀ i, z i = 0 ∨ z i = 1)
    (hf : Maximum T z f) (A : Finset (Fin m)) (hc : A.card ≤ c) :
    restrictCols (unionSupport f A) T *ᵥ (1 : Fin (unionSupport f A).card → ℤ) = 0 ∧
      PackLimit (restrictCols (unionSupport f A) T) univ c := by
  let F := unionSupport f A
  constructor
  · have onF : On F (∑ i ∈ A, f i) := by
      intro j hj
      rw [hf.toPartition.union_entry hz, ite_eq_right hj]
    have one : (∑ i ∈ A, f i) ∘ F.orderEmbOfFin rfl = 1 := by
      funext i
      rw [Function.comp_apply, hf.toPartition.union_entry hz, ite_eq_left (F.orderEmbOfFin_mem rfl i)]
      rfl
    rw [← one, restrict_int T onF, mulVec_sum]
    exact sum_eq_zero fun i _ ↦ hf.ker i
  intro k g words load
  refine (unionPacking T z hz f hf A k (fun i ↦ pad F (g i)) ?_ ?_).trans hc
  · intro i
    obtain ⟨_, box, ker, nz⟩ := words i
    obtain ⟨supp, bin, eq⟩ := word box ker
    refine ⟨supp, bin, eq, fun zero ↦ nz ?_⟩
    funext j
    rw [← at_col (g i) j, zero]
    rfl
  intro j
  by_cases hj : j ∈ F
  · obtain ⟨b, rfl⟩ : j ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
    simp_rw [at_col]
    exact load b
  rw [sum_eq_zero fun i _ ↦ off (g i) j hj]
  exact zero_le_one

end GroupOptimization.GeneralDeltaIP.Gain
