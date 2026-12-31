import GeneralDeltaIP.ExportSigning.Signing
import GroupOptimization.GroupConstrainedIP.Lemmas.SignedPrice

/-! # Pinning a functional bounded on kernel words

The signed-box residual agrees with the functional throughout the
integral kernel. Its total vanishes, so complementing a box point
bounds the negative residual as well. Pin both positive supports.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open GroupConstrainedIP Finset Matrix

theorem pinFunctional : PinFunctional := by
  intro N h M g k tu ker total small
  have box (x : Fin N → ℤ) (hx : M *ᵥ x = 0) (inBox : Ports.Within x 1) :
      g ⬝ᵥ x ≤ (k : ℤ) := by
    apply small x _ hx
    intro i
    have hi : 0 ≤ x i ∧ x i ≤ 1 := by simpa using inBox i
    omega
  obtain ⟨u, agree, bound⟩ := Stages.residual tu box
  have sum_zero : u ⬝ᵥ 1 = 0 := (agree _ ker).symm.trans total
  have neg (x : Fin N → ℤ) (inBox : Ports.Within x 1) : (-u) ⬝ᵥ x ≤ (k : ℤ) := by
    have within : Ports.Within (1 - x) 1 := by
      intro i
      have hi : 0 ≤ x i ∧ x i ≤ 1 := by simpa using inBox i
      simpa using (show 0 ≤ 1 - x i ∧ 1 - x i ≤ 1 by omega)
    simpa [dotProduct_sub, sum_zero, neg_dotProduct] using bound _ within
  have pos_size : (Stages.positive 1 u).card ≤ k := by
    simpa [Stages.weight] using Stages.positive_le 1 u bound
  have neg_size : (Stages.positive 1 (-u)).card ≤ k := by
    simpa [Stages.weight] using Stages.positive_le 1 (-u) neg
  refine ⟨Stages.positive 1 u ∪ Stages.positive 1 (-u),
    (card_union_le _ _).trans ((Nat.add_le_add pos_size neg_size).trans_eq (two_mul k).symm), ?_⟩
  intro x hx pin
  rw [agree _ hx]
  apply sum_eq_zero
  intro i _
  rcases lt_trichotomy 0 (u i) with pos | eq | negative
  · rw [pin i (mem_union_left _ (by simp [Stages.positive, pos])), mul_zero]
  · rw [← eq, zero_mul]
  rw [pin i (mem_union_right _ (by simp [Stages.positive, negative])), mul_zero]

end GroupOptimization.GeneralDeltaIP.Flow
