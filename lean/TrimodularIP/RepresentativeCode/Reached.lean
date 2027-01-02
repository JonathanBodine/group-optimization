import TrimodularIP.RepresentativeCode.Propagation

/-! # Every search stabilizes in at most the number of vertices -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {M : Mat ℤ m n}

def reached (M : Mat ℤ m n) (k : ℕ) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i ↦ table M k i j ≠ 0

theorem reached_iff {j i : Fin n} {k : ℕ} :
    i ∈ reached M k j ↔ table M k i j ≠ 0 := by
  simp [reached]

theorem stabilize (M : Mat ℤ m n) (k : ℕ) (j : Fin n) :
    (∀ i, table M (k+1) i j = table M k i j) ∨ k < (reached M k j).card := by
  induction k with
  | zero =>
    right
    exact card_pos.mpr ⟨j,reached_iff.mpr (by rw [diagonal];decide)⟩
  | succ k ih =>
    rcases ih with eq|lt
    · left
      intro i
      change step M (table M (k+1)) i j = step M (table M k) i j
      simp only [step,of_apply,Matrix.mul_apply,eq]
    have sub : reached M k j ⊆ reached M (k+1) j := by
      intro i h
      have hi := reached_iff.mp h
      exact reached_iff.mpr ((keep hi).trans_ne hi)
    rcases sub.eq_or_ssubset with h|h
    · left
      have hs : ∀ a, table M (k+1) a j = table M k a j := by
        intro a
        by_cases hz : table M k a j = 0
        · rw [hz]
          by_contra he
          exact reached_iff.mp (h.symm ▸ reached_iff.mpr he : a ∈ reached M k j) hz
        exact keep hz
      intro i
      change step M (table M (k+1)) i j = step M (table M k) i j
      simp only [step,of_apply,Matrix.mul_apply,hs]
    exact .inr (lt_of_le_of_lt lt (card_lt_card h))

theorem stable (M : Mat ℤ m n) (i j : Fin n) :
    table M (n+1) i j = table M n i j := by
  rcases stabilize M n j with e|h
  · exact e i
  exact ((show (reached M n j).card ≤ n by simpa using card_le_univ (reached M n j)).not_gt h).elim

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
