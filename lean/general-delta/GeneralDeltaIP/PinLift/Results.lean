import GeneralDeltaIP.PinLift.Bounds
import GeneralDeltaIP.PinLift.Divide
import GeneralDeltaIP.PinLift.Transfer
import GeneralDeltaIP.BasicBox.Results
import GeneralDeltaIP.LiftPad.Results

/-! # Lifting with prescribed zeros for a class of rational equation spaces

After deleting the prescribed positions in a sufficiently small box,
the restricted system may have dependent rows. Compress it within the
same class and the original minor bound, solve there, and pad by zeros.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem ClassRounds.support {P : Family} {N h r a d L : ℕ} {ε : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
    (solve : ClassRounds P a d ε L) (hL : 0 < L) (s : Frame T W d)
    (rank : gainRank T W F ≤ a) (fits : Fits P (restrictCols F T))
    (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = ((L * d.factorial : ℕ) : ℤ) • p := by
  obtain ⟨z, hz, zt, zw⟩ := s.divide hL hx ht hw
  let π := F.orderEmbOfFin rfl
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw, zw, Nat.cast_mul, mul_smul]
    ext
    simp [realGain]
  obtain ⟨y, hy, yt, yw⟩ := solve.transfer (s.restricted_top_cap F) (s.restricted_cap F)
    rank fits (x ∘ π) (z ∘ π) (fun i ↦ box (π i)) ((restrict_real T hx).trans ht)
    ((restrict_int T hz).trans zt)
    (by rw [restrict_real W hx, restrict_int W hz]; exact eq)
  obtain ⟨v, hv, bv, ev⟩ := pad_word F y hy
  refine ⟨v, hv, bv, ?_, ?_⟩
  · rw [← restrict_int T hv, ev]
    exact yt
  rw [← restrict_int W hv, ev, yw, restrict_int W hz, zw, Nat.cast_mul, mul_smul]

theorem pinReduction : PinReduction := by
  intro P a d c lift
  obtain ⟨ε, L, hε, hL, solve⟩ := lift
  obtain ⟨δ, hδ, del⟩ := smallDeletion d c ε hε
  refine ⟨δ, L * d.factorial, hδ, Nat.mul_pos hL (Nat.factorial_pos d), ?_⟩
  intro N h r T W s F S hc rank fits x p hx box ht hw
  obtain ⟨y, hy, by', eq⟩ := del _ s.joint F S hc x _ hx box (stacked_reading ht hw)
  obtain ⟨yt, yw⟩ := split_reading eq
  exact ClassRounds.support (P := P) solve hL s rank fits y p hy by' yt yw

end GroupOptimization.GeneralDeltaIP.Gain
