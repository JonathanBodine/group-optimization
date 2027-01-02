import TrimodularChallenges.Main
import GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements

/-! # The rank-order minor promise of Theorem 1.1 -/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP

open Matrix Polyhedra IP GroupConstrainedIP

variable {m n : ℕ}

/-- Use real rank and distinct row and column indices. The determinant
is computed over the integers, with its usual absolute value. -/
theorem rankMinors_iff (A : Mat ℤ m n) (Δ : ℕ) :
    RankMinors A Δ ↔
      ∀ r : ℕ, r = (A.map (Int.castRingHom ℝ)).rank →
        ∀ (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n),
          |(A.submatrix I J).det| ≤ (Δ : ℤ) := by
  have hr : (A.map (Int.castRingHom ℝ)).rank = (overQ A).rank :=
    Distance.columns_rank A
  constructor
  · intro h r he I J
    rw [← Int.natCast_natAbs,Int.ofNat_le]
    exact h r (he.trans hr) I J
  intro h r he I J
  by_cases hi : Function.Injective I
  · by_cases hj : Function.Injective J
    · rw [← Int.ofNat_le,Int.natCast_natAbs]
      exact h r (he.trans hr.symm) ⟨I,hi⟩ ⟨J,hj⟩
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hj
    rw [det_zero_of_column_eq hne (fun k ↦ by simp [hij])]
    exact Nat.zero_le _
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
  rw [det_zero_of_row_eq hne (by ext k; simp [hij])]
  exact Nat.zero_le _

/-- The unique order-zero determinant is one, including in empty dimensions. -/
theorem rankMinors_zero_iff (A : Mat ℤ m n) (Δ : ℕ)
    (hr : (A.map (Int.castRingHom ℝ)).rank = 0) :
    RankMinors A Δ ↔ 1 ≤ Δ := by
  have h : (overQ A).rank = 0 :=
    (show (A.map (Int.castRingHom ℝ)).rank = (overQ A).rank from Distance.columns_rank A).symm.trans hr
  constructor
  · intro hp
    simpa only [det_fin_zero,Int.natAbs_one] using hp 0 h.symm Fin.elim0 Fin.elim0
  intro hd r he
  rw [h] at he
  subst r
  intro I J
  rwa [det_fin_zero,Int.natAbs_one]

end GroupOptimization.TrimodularIP
