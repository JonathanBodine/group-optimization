import GeneralDeltaChallenges.BorderBand

/-! # A zero total on constant responses makes a band silent -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Function Matrix
open scoped Classical

private theorem evaluate_zero {R C : Type} [Fintype R] (f : R → Bits C) :
    evaluate f 0 = 0 := by
  funext j
  simp [evaluate]

theorem bandZero_of_differences (diff : Difference) (last : Last) (sum : Total) :
    BandZero := by
  intro R C S T _ _ _ B t pos size riseDet cancel
  obtain _ | n := t
  · exact (Nat.lt_irrefl _ pos).elim
  have det : detects (tile B (n+1)).entry := by
    intro x zero
    have total := cancel x (by rw [zero]; exact fun _ _ ↦ rfl)
    have vanish (i : Fin (n+1)) : slice x i = 0 := by
      induction i using Fin.reverseInduction
      · apply riseDet
        have eq := last B x
        rw [zero, total, evaluate_zero, add_zero] at eq
        exact eq.symm
      rename_i j ih
      apply riseDet
      have eq := diff B x j
      dsimp only at eq
      rw [zero, ih, evaluate_zero, add_zero] at eq
      exact eq.symm.trans (zero_add (0 : Bits C))
    funext p
    exact congrFun (vanish p.1) p.2
  have sq : Fintype.card (Fin (n+1) × R) = Fintype.card (Fin (n+1) × C) := by
    rw [Fintype.card_prod, Fintype.card_prod, size]
  have inj : Injective (evaluate (tile B (n+1)).entry) := by
    intro x y same
    apply sub_eq_zero.mp
    apply det
    change (x-y) ᵥ* of (tile B (n+1)).entry = 0
    rw [sub_vecMul]
    exact sub_eq_zero.mpr same
  have onto : Surjective (evaluate (tile B (n+1)).entry) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by simp [Bits, size]⟩).2
  refine ⟨inferInstance, sq, det, ?_⟩
  intro t
  obtain ⟨x, eq⟩ := onto (fun j ↦ (tile B (n+1)).feed j t)
  refine ⟨x, eq, ?_⟩
  rw [sum B x, cancel x (by rw [eq]; exact fun _ _ ↦ rfl), evaluate_zero]

end GroupOptimization.GeneralDeltaIP.Border
