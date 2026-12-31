import GeneralDeltaChallenges.SafeThresholds

/-! # Testing a comparable cut with equal-label companions

Start with one ineffective companion per group element. Replace the
first companion by the cut to be tested. The total label vanishes by
the group order and only the replacement can contribute to the value.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.SafeThresholds

open Finset

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ} {D : CutSystem I V G}

theorem force (card : Fintype.card G ≤ q) (test : D.Test q)
    {Z : Finset V} (hz : Z ∈ D.L) {b : I → Tag G} (ok : D.Admits Z b)
    (X : Fin (Fintype.card G) → Finset V) (a : Fin (Fintype.card G) → I → Tag G)
    (mem : ∀ j, X j ∈ D.L) (legal : ∀ j, D.Admits (X j) (a j))
    (quiet : ∀ j, ¬ D.Effective (X j)) (apart : Pairwise (fun j k ↦ D.Apart (X j) (X k)))
    (away : ∀ j, D.Apart Z (X j))
    (same : ∀ j, ∑ i, (a j i).1 = ∑ i, (b i).1) : (∑ i, (b i).2) = 0 := by
  let Y (j : Fin (Fintype.card G)) := if j = 0 then Z else X j
  let t (j : Fin (Fintype.card G)) := if j = 0 then b else a j
  have sep : Pairwise (fun j k ↦ D.Apart (Y j) (Y k)) := by
    intro j k ne
    unfold Y
    split_ifs with hj hk hk
    · exact (ne (hj.trans hk.symm)).elim
    · exact away k
    · exact fun i hx hz ↦ away j i hz hx
    exact apart ne
  have value (j) : (∑ i, (t j i).2) = if j = 0 then ∑ i, (b i).2 else 0 := by
    unfold t
    split
    · rfl
    exact by_contra fun h ↦ quiet j ⟨a j, legal j, h⟩
  have label : (∑ j, ∑ i, (t j i).1) = 0 := by
    have eq (j) : (∑ i, (t j i).1) = ∑ i, (b i).1 := by
      unfold t
      split
      · rfl
      exact same j
    simp_rw [eq]
    rw [sum_const, card_univ, Fintype.card_fin, card_nsmul_eq_zero]
  have zero := test _ card Y t (fun j ↦ by unfold Y; split; exact hz; exact mem j)
    (fun j ↦ by unfold Y t; split; exact ok; exact legal j) sep label
  simpa [value] using zero

end GroupOptimization.GeneralDeltaIP.Packing.SafeThresholds
