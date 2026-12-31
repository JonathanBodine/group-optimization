import GeneralDeltaChallenges.Ports

/-! # Combining transfers on disjoint ports

The allowed transfers at each port form an additive monoid. The
reversible transfers are closed under negation as well. Witnesses
for individual transfers combine because the slots partition the arcs.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

theorem allow_sum {α : Type} (h : D.Valid (.graphic v G) K P)
    (i : I) (s : Finset α) (f : α → Transfer) (hf : ∀ j ∈ s, D.allow i (f j)) :
    D.allow i (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.zero i
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact h.add i _ _ (hf j (mem_insert_self ..)) (ih fun l hl ↦ hf l (mem_insert_of_mem hl))

theorem free_sum {α : Type} (h : D.Valid (.graphic v G) K P)
    (i : I) (s : Finset α) (f : α → Transfer) (hf : ∀ j ∈ s, D.Free i (f j)) :
    D.Free i (∑ j ∈ s, f j) := by
  refine ⟨allow_sum h i s f (fun j hj ↦ (hf j hj).1), ?_⟩
  rw [← sum_neg_distrib]
  exact allow_sum h i s _ fun j hj ↦ (hf j hj).2

/-- Realize all allowed transfers simultaneously, before imposing balance. -/
theorem assemble (h : D.Valid (.graphic v G) K P)
    (t : I → Transfer) (ht : ∀ i, D.allow i (t i)) :
    ∃ z, D.read z = t := by
  choose owner belongs using h.cover
  choose w hw using fun i ↦ h.realizes i _ (ht i)
  let z := fun l ↦ w (owner l) l
  have eq (i l) (hl : l ∈ (D.slot i).uses) : z l = w i l := by
    have he : owner l = i := by
      by_contra hn
      exact Set.disjoint_left.mp (h.apart _ _ hn) (belongs l) hl
    simp [z, he]
  refine ⟨z, funext fun i ↦ ?_⟩
  rw [← hw i]
  unfold Ports.read
  cases hs : D.slot i with
  | empty => rfl
  | single l => simp [Slot.trace, eq i l (by simp [hs, Slot.uses])]
  | triple f =>
    have he (p) := eq i (f p) (by rw [hs]; exact Set.mem_range_self p)
    simp [Slot.trace, he]

/-- The signed entries of any trace sum to zero. -/
theorem trace_zero (s : Slot a) (z : Fin a → ℤ) :
    s.trace z 0 + s.trace z 1 + s.trace z 2 = 0 := by
  cases s <;> norm_num [Slot.trace, show (0 : Fin 3) - 1 = 2 by decide,
    show (2 : Fin 3) - 1 = 1 by decide]

def root (p q : Fin 3) : Transfer :=
  fun j ↦ (if j = p then 1 else 0) - (if j = q then 1 else 0)

/-- A nonzero tiny trace has one positive and one negative entry. -/
theorem tiny_root {t : Transfer} (small : Tiny t) (bal : t 0 + t 1 + t 2 = 0)
    (nz : t ≠ 0) : ∃ p q, p ≠ q ∧ t = root p q := by
  have h0 := abs_le.mp (small 0)
  have h1 := abs_le.mp (small 1)
  have h2 := abs_le.mp (small 2)
  have nonzero : t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    by_contra! h
    exact nz (by funext j; fin_cases j <;> simp [h.1, h.2.1, h.2.2])
  have cases : (t 0 = 1 ∧ t 1 = -1) ∨ (t 0 = 1 ∧ t 2 = -1) ∨
      (t 1 = 1 ∧ t 0 = -1) ∨ (t 1 = 1 ∧ t 2 = -1) ∨
      (t 2 = 1 ∧ t 0 = -1) ∨ (t 2 = 1 ∧ t 1 = -1) := by omega
  rcases cases with h|h|h|h|h|h
  · refine ⟨0, 1, by decide, ?_⟩
    funext j; fin_cases j <;> norm_num [root] <;> omega
  · refine ⟨0, 2, by decide, ?_⟩
    funext j; fin_cases j <;> norm_num [root] <;> omega
  · refine ⟨1, 0, by decide, ?_⟩
    funext j; fin_cases j <;> norm_num [root] <;> omega
  · refine ⟨1, 2, by decide, ?_⟩
    funext j; fin_cases j <;> norm_num [root] <;> omega
  · refine ⟨2, 0, by decide, ?_⟩
    funext j; fin_cases j <;> norm_num [root] <;> omega
  · refine ⟨2, 1, by decide, ?_⟩
    funext j; fin_cases j <;> norm_num [root] <;> omega

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts
