import GeneralDeltaIP.WalkLoss.Count

/-! # A positive root whose missed traffic is small relative to its amount -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset WalkLP
open scoped Classical

/-- Zero-amount roots may still carry traffic. Its nonnegativity suffices
to discard those roots in the averaging argument. -/
private theorem positive_root {V : Type} [Fintype V] (a m : V → ℤ) (K : ℕ)
    (ha : ∀ z, 0 ≤ a z) (hm : ∀ z, 0 ≤ m z) (pos : 0 < ∑ z, a z)
    (bound : ∑ z, m z ≤ (K : ℤ) * ∑ z, a z) :
    ∃ z, 0 < a z ∧ m z ≤ (K : ℤ) * a z := by
  have exists_pos : ∃ z, 0 < a z := by
    by_contra! h
    exact pos.not_ge (sum_nonpos fun z _ ↦ h z)
  obtain ⟨z, hz⟩ := exists_pos
  by_contra! costly
  apply bound.not_gt
  rw [mul_sum]
  refine sum_lt_sum ?_ ⟨z, mem_univ _, costly z hz⟩
  intro y _
  rcases (ha y).eq_or_lt with h | h
  · simpa [← h] using hm y
  exact (costly y h).le

theorem cheapRootOfEq : CheapRootOfEq := by
  intro V _ G A w Z cert S eq K pos bound
  have flow := (routed G A w Z cert).1
  rw [eq, mul_assoc] at bound
  refine positive_root (amount Z) (fun z ↦ misses (traffic G A Z z) S) K
    (fun z ↦ (flow z).1) ?_ pos (by omega)
  intro z
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  split
  · exact (flow z).2.1 u v
  exact le_rfl

theorem cheapRoot : CheapRoot := by
  intro V _ G A w Z cert S ind
  exact cheapRootOfEq G A w Z cert S (missedArcs G A w Z cert S ind)

end GroupOptimization.GeneralDeltaIP.Stable
