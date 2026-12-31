import GeneralDeltaIP.Pinning.Step

/-! # The query count and correctness of a full sweep -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

theorem pinSteps_count (test : Box N → Bool) (is : List (Fin N)) (I : Box N) :
    (pinSteps test is I).2.length = is.length := by
  induction is generalizing I with
  | nil => rfl
  | cons i is ih => simp only [pinSteps, List.length_cons, ih]

theorem pin_count (test : Box N → Bool) (I : Box N) :
    (pinRun test I).2.length ≤ N + 1 := by
  cases h : test I <;> simp [pinRun, h, pinSteps_count]

/-- It is enough to sweep a list covering the coordinates still free.
After the last pin, the lower endpoint vector is the unique word left. -/
theorem pinSteps_correct (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (V : ℤ)
    (test : Box N → Bool) (ht : ∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x)
    (is : List (Fin N)) (hfix : ∀ i, i ∉ is → I.lower i = I.upper i)
    (hex : ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) :
    P.Exact I (pinSteps test is I).1.lower ∧ c ⬝ᵥ (pinSteps test is I).1.lower ≤ V := by
  induction is generalizing I with
  | nil =>
    obtain ⟨x, hx, hc⟩ := hex
    have he : x = I.lower := by
      funext i
      have := hfix i (by simp)
      have := hx.1 i
      omega
    subst x
    exact ⟨hx, hc⟩
  | cons i is ih =>
    let b := test (I.pinAt i false)
    have hf : ∀ j, j ∉ is → (I.pinAt i b).lower j = (I.pinAt i b).upper j := by
      intro j hj
      by_cases he : j = i
      · simp [Box.pinAt, he]
      · simpa [Box.pinAt, he] using hfix j (by simp [he, hj])
    obtain ⟨hx, hc⟩ := ih (I.pinAt i b) hf (pin_step P I c V test ht i hex)
    exact ⟨((P.exact_pinAt_iff I i b _).mp hx).1, hc⟩

end GroupOptimization.GeneralDeltaIP.Gain
