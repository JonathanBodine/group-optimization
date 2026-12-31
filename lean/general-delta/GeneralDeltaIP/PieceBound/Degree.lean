import GeneralDeltaIP.PieceBound.Condense

/-! # The final coordinate

Track the absolute incidence at a distinguished vertex as the charge
of each piece. After all other coordinates cancel, each unbalanced
block has charge at most two and its remaining entry is bounded by
its charge. A cancelling pair or triple would merge into a balanced
block of charge at most six, contradicting minimality.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PieceBound

open Finset

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {w : I → V → ℤ} {A : Finset (Finset I)} {v : V}

private theorem final_cancel (parts : Blocks A)
    (last : ∀ X ∈ A, ∀ u ∈ univ.erase v, (∑ i ∈ X, w i) u = 0)
    {G : Finset (Finset I)} (sub : G ⊆ A)
    (zero : ∑ X ∈ G, (∑ i ∈ X, w i) v = 0) : ∑ i ∈ G.biUnion id, w i = 0 := by
  rw [sum_biUnion (parts.disjoint.subset (coe_subset.mpr sub))]
  funext u
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases eq : u = v
  · subst u
    exact zero
  exact sum_eq_zero fun X hx ↦ last X (sub hx) u (mem_erase.mpr ⟨eq, mem_univ _⟩)

theorem degree_blocks (small : ∀ i, mass (w i) ≤ 2) (zero : ∑ i, w i = 0) (v : V) :
    ∃ A : Finset (Finset I), Blocks A ∧ (∀ X ∈ A, ∑ i ∈ X, w i = 0) ∧
      ∀ X ∈ A, ∑ i ∈ X, |w i v| ≤ 6 := by
  let τ (i) := |w i v|
  let R := univ.erase v
  have local_bound (i) : τ i + (∑ u ∈ R, |w i u|) ≤ 2 :=
    (add_sum_erase univ (fun u ↦ |w i u|) (mem_univ v)).trans_le (small i)
  obtain ⟨A, parts, ok, few, last⟩ := condense w τ R 6 local_bound zero
  have light (X) (hx : X ∈ A) (ne : (∑ i ∈ X, w i) v ≠ 0) : ∑ i ∈ X, τ i ≤ 2 := by
    have bound := tight w τ R 6 (ok _ hx) (fun eq ↦ ne (congrFun eq v))
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans bound
  have entry (X) (hx : X ∈ A) : |(∑ i ∈ X, w i) v| ≤ 2 := by
    by_cases ne : (∑ i ∈ X, w i) v = 0
    · simp [ne]
    rw [Finset.sum_apply]
    exact (abs_sum_le_sum_abs _ _).trans (light X hx ne)
  have total : ∑ X ∈ A, (∑ i ∈ X, w i) v = 0 := by
    rw [← Finset.sum_apply, parts.total, zero, Pi.zero_apply]
  have all (X) (hx : X ∈ A) : (∑ i ∈ X, w i) v = 0 := by
    by_contra ne
    obtain ⟨G, sub, many, size, active, sum⟩ := cancel total entry ⟨X, hx, ne⟩
    refine many.not_ge (few G sub (.inr ⟨?_, final_cancel parts last sub sum⟩))
    rw [sum_biUnion (parts.disjoint.subset (coe_subset.mpr sub))]
    calc
      _ ≤ ∑ _ ∈ G, (2 : ℤ) := sum_le_sum fun Y hy ↦ light Y (sub hy) (active Y hy)
      _ ≤ 6 := by rw [sum_const, nsmul_eq_mul]; omega
  refine ⟨A, parts, ?_, ?_⟩
  · intro X hx
    funext u
    by_cases e : u = v
    · subst u
      exact all X hx
    exact last X hx u (mem_erase.mpr ⟨e, mem_univ _⟩)
  intro X hx
  change ∑ i ∈ X, τ i ≤ 6
  rcases ok X hx with h | h
  · have := sum_nonneg (s := R) (fun u _ ↦ abs_nonneg ((∑ i ∈ X, w i) u))
    omega
  exact h.1

end GroupOptimization.GeneralDeltaIP.Flow.PieceBound
