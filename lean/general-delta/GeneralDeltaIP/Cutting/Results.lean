import GeneralDeltaIP.Cutting.Count

/-! # A decision procedure with a bounded number of oracle calls -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

theorem Oracles.finish {N h r S M : ℕ} {G : Type} [AddCommGroup G]
    {P : Fiber N h r G} {I : Box N} {c : Fin N → ℤ} {V : ℤ} {O : Oracles N r}
    (ht : P.ThresholdAt S) (hw : ∀ i j, |P.W i j| ≤ (M : ℤ)) (ho : O.Valid P I S c V)
    (k : ℕ) (xs : List (Fin N → ℤ)) (hs : Stored P I S c xs)
    (hf : (2 * N * M + 1)^r < k + xs.length) :
    ∃ b, O.run P c V k xs = some b ∧ (b = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) := by
  induction k generalizing xs with
  | zero =>
    have := hs.length_le hw
    omega
  | succ k ih =>
    have hh := progress ht ho hs
    rw [run]
    cases he : O.step P c V xs with
    | inl b =>
      rw [he] at hh
      exact ⟨b,rfl,hh⟩
    | inr y =>
      rw [he] at hh
      exact ih (y :: xs) hh (by rw [List.length_cons]; omega)

theorem cutting : Cutting := by
  intro N h r G _ P I S M c V O ht hw ho
  exact Oracles.finish ht hw ho _ [] (by simp [Oracles.Stored]) (by simp)

end GroupOptimization.GeneralDeltaIP.Gain
