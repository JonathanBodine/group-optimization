import GeneralDeltaIP.PeelFlow.Residual

/-! # A path with few missed arcs

If the current path is too costly, removing any positive amount
along it leaves strict slack in the loss bound. This forces positive
residual demand and hence a strict decrease in support size.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
  {f : Node V → Node V → ℤ} {K : ℕ} {S : Finset V}

theorem state_shift (z : V) (k : ℤ) (f : Node V → Node V → ℤ) (j : ℕ) :
    state L z k f (j+1) = state L z (next L z k f).1 (next L z k f).2 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state, ih]
    rfl

theorem misses_next (z : V) (k : ℤ) (f : Node V → Node V → ℤ) (S : Finset V) :
    misses (next L z k f).2 S =
      misses f S - amount k f (path L z f) * misses (pulse (path L z f)) S := by
  simp only [misses, next, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  split <;> simp

private theorem keep_going (route_ok : ThinRoute) (h : Flow f z k) (pos : 0 < k)
    (bound : misses f S ≤ (K : ℤ) * k)
    (bad : (K : ℤ) < misses (pulse (path L z f)) S) :
    let p := next L z k f
    0 < p.1 ∧ misses p.2 S ≤ (K : ℤ) * p.1 := by
  let p := next L z k f
  have nn : 0 ≤ misses p.2 S := by
    refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
    split
    · exact (next_spec L route_ok h).1.2.1 u v
    exact le_rfl
  have strict : misses p.2 S < (K : ℤ) * p.1 := by
    rw [misses_next]
    change _ < (K : ℤ) * (k - amount k f (path L z f))
    rw [mul_sub, mul_comm (K : ℤ) (amount ..)]
    have loss := mul_lt_mul_of_pos_left bad (amount_pos pos (path_spec L route_ok h pos).1)
    omega
  exact ⟨pos_of_mul_pos_right (nn.trans_lt strict) (Int.natCast_nonneg K),strict.le⟩

private theorem find_path (route_ok : ThinRoute) (n : ℕ) (count : (live f).card ≤ n)
    (h : Flow f z k) (pos : 0 < k) (bound : misses f S ≤ (K : ℤ) * k) :
    ∃ j : Fin n, 0 < (state L z k f j.val).1 ∧
      misses (pulse (path L z (state L z k f j.val).2)) S ≤ (K : ℤ) := by
  induction n generalizing k f with
  | zero =>
    have reach : CanReach (live f) (z,false) (z,true) := flowReach h pos
    cases reach with
    | tail _ e => exact ((card_pos.mpr ⟨_,e⟩).not_ge count).elim
  | succ n ih =>
    by_cases good : misses (pulse (path L z f)) S ≤ (K : ℤ)
    · exact ⟨0,pos,good⟩
    obtain ⟨more,cheap⟩ := keep_going L route_ok h pos bound (lt_of_not_ge good)
    have fewer := (next_progress L route_ok h pos more).trans_le count
    obtain ⟨j,hj⟩ := ih (Nat.le_of_lt_succ fewer) (next_spec L route_ok h).1 more cheap
    refine ⟨j.succ,?_⟩
    rw [Fin.val_succ,state_shift]
    exact hj

theorem cheapPath : ThinRoute → CheapPath := by
  intro route_ok V _ L z k f h K S pos bound
  have card : Fintype.card (Node V) = L.node.n :=
    (Fintype.card_congr L.node.e.symm).trans (Fintype.card_fin _)
  refine find_path L route_ok _ ?_ h pos bound
  simpa only [Fintype.card_prod, card] using card_le_univ (live f)

end GroupOptimization.GeneralDeltaIP.Stable.Peel
