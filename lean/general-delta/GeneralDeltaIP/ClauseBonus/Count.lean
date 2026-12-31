import GeneralDeltaIP.ClauseBonus.Selection

/-! # One reward per covered pair of complementary choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

variable {V H : Type} [Fintype V] [AddCommGroup H] {S : Finset (Point V)}

private theorem split_sum (S : Finset (Point V)) (f : Point V → H) :
    (∑ x ∈ S, f x) = ∑ x, if x ∈ S then f x else 0 := by simp

theorem label_sum (l : V → H) (S : Finset (Point V)) :
    (∑ x ∈ S, label l x) = value l (read S) := by
  rw [split_sum, Fintype.sum_sum_type]
  simp [label, value, read]

def covered (S : Finset (Point V)) : Finset (V × Literal V) :=
  univ.filter fun e ↦ Sum.inl e.1 ∈ S ∨ Sum.inr e ∈ S

theorem covered_all : covered S = univ ↔ Complete S := by
  constructor
  · intro h i y
    exact (mem_filter.mp (show (i,y) ∈ covered S by rw [h]; exact mem_univ _)).2
  intro full
  exact eq_univ_of_forall fun e ↦ mem_filter.mpr ⟨mem_univ _, full e.1 e.2⟩

theorem reward_sum (w : V → ℤ) (single : Exclusive S) :
    (∑ x ∈ S, reward w x) = value w (read S) + ((covered S).card : ℤ) * extra w := by
  have count : ((covered S).card : ℤ) * extra w = ∑ _e ∈ covered S, extra w := by simp
  rw [count, covered, sum_filter, Fintype.sum_prod_type, value, ← sum_add_distrib]
  rw [split_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : Sum.inl i ∈ S
  · simp [reward, read, hi, single i hi]
  simp [reward, read, hi]

theorem value_diff (w : V → ℤ) (b c : V → Bool) : value w b - value w c ≤ budget w := by
  rw [value, value, ← sum_sub_distrib, budget]
  refine sum_le_sum fun i _ ↦ ?_
  cases b i <;> cases c i <;> simp [le_abs_self, neg_le_abs, abs_nonneg]

end GroupOptimization.GeneralDeltaIP.Stable.Clause
