import GeneralDeltaIP.Pinning.Run

/-! # Witness and optimizer recovery from a threshold test -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

section Correctness

variable (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (V : ℤ)
  (test : Box N → Bool) (ht : ∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x)

include ht

theorem pin_none_iff :
    pin test I = none ↔ ¬ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V := by
  rw [← test_false_iff P I c V test ht]
  cases he : test I <;> simp [pin, pinRun, he]

theorem pin_some (x : Fin N → ℤ) (hx : pin test I = some x) :
    P.Exact I x ∧ c ⬝ᵥ x ≤ V := by
  cases he : test I with
  | true => simp [pin, pinRun, he] at hx
  | false =>
    simp [pin, pinRun, he] at hx
    subst x
    exact pinSteps_correct P I c V test ht (List.finRange N)
      (fun i hi ↦ False.elim (hi (List.mem_finRange i)))
      ((test_false_iff P I c V test ht).mp he)

theorem pin_optimal (hlower : ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)
    (hreach : ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) :
    ∃ x, pin test I = some x ∧ P.Exact I x ∧ c ⬝ᵥ x = V ∧
      ∀ y, P.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  cases he : pin test I with
  | none => exact False.elim ((pin_none_iff P I c V test ht).mp he hreach)
  | some x =>
    obtain ⟨hx, hc⟩ := pin_some P I c V test ht x he
    exact ⟨x, rfl, hx, le_antisymm hc (hlower x hx), fun y hy ↦ hc.trans (hlower y hy)⟩

end Correctness

theorem pinning : Pinning := by
  intro N h r G _ P I c V test ht
  exact ⟨pin_count test I, pin_none_iff P I c V test ht,
    pin_some P I c V test ht, pin_optimal P I c V test ht⟩

end GroupOptimization.GeneralDeltaIP.Gain
