import GeneralDeltaChallenges.ReadingPrice
import GeneralDeltaIP.ReadingBox.Results
import GeneralDeltaIP.Halving.Label
import GeneralDeltaIP.ThinTransport.Results

/-! # Recovering bounded coordinates of an integral reading -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix GroupConstrainedIP Cap

theorem translate : Translate := by
  intro N m A L z c x
  constructor
  · have expand : A *ᵥ x = ∑ j, x j • A.col j := by
      ext i
      simp [mulVec, dotProduct, mul_comm]
    change label L.γ (z + A *ᵥ x) = L.r ↔
      ∑ j, x j • label L.γ (A.col j) = L.r - label L.γ z
    rw [eq_sub_iff_add_eq, label_add, add_comm, expand, label_sum]
    simp only [label_smul]
  · rw [lift, dotProduct_add, dotProduct_mulVec, price, neg_dotProduct,
      sub_neg_eq_add, mulVec_transpose]

variable {q : ℕ} {J : Base} {B : Chart J.n} {I : Box J.n} {z : Fin J.n → ℤ}

theorem lift_equations (space : rowSpace J.T = rowSpace B.proj) (ready : B.Ready q)
    (z : Fin J.n → ℤ) (x : Fin B.m → ℤ) : J.T *ᵥ lift B.A z x = J.T *ᵥ z := by
  have proj : B.proj *ᵥ (B.A *ᵥ x) = 0 := by
    rw [Chart.proj, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec x,
      ready.left, one_mulVec, sub_self]
  have ker := int_combined_kernel_mono (space.le.trans le_sup_left) proj proj
  rw [lift, mulVec_add, ker, add_zero]

private theorem bounded {N : ℕ} {B : Chart N} {I : Box N} {y : Fin N → ℤ}
    (ready : B.Ready q) (hy : I.Contains y) (i : Fin B.m) :
    |(B.R *ᵥ y) i| ≤ (N : ℤ) := by
  change |∑ j, B.R i j * y j| ≤ _
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin N, (1 : ℤ) := by
      refine sum_le_sum fun j _ ↦ ?_
      have yh := hy j
      have bounds := I.bounds j
      have h : y j = 0 ∨ y j = 1 := by omega
      rcases h with h|h
      · simp [h]
      simpa [h] using ready.small i j
    _ = _ := by simp

theorem represent (ready : B.Ready q) (read : ∀ x, J.T *ᵥ x = J.f → B.proj *ᵥ x = z)
    {y : Fin J.n → ℤ} (hy : J.feasible I y) :
    ∃ x, lift B.A z x = y ∧ constants B.A I z ∧
      Stable.Box.feasible (system B.A I z) (shifted B.A J.L z) x := by
  let x := B.R *ᵥ y
  have eq : lift B.A z x = y := by
    rw [lift, ← read y hy.2.1, Chart.proj, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    exact sub_add_cancel _ _
  obtain ⟨const, ok⟩ := (transferBounds B.A I z ready.simple x).mp
    ⟨by rw [eq]; exact hy.1, bounded ready hy.1⟩
  refine ⟨x, eq, const, ok, (translate B.A J.L z 0 x).1.mp ?_⟩
  rw [eq]
  exact hy.2.2

end GroupOptimization.GeneralDeltaIP.Gain.Reading
