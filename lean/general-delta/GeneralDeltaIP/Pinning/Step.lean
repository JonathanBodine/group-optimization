import GeneralDeltaChallenges.Pinning

/-! # A single decision preserves a word within budget -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

theorem Box.pinAt_iff (I : Box N) (i : Fin N) (high : Bool) (x : Fin N → ℤ) :
    (I.pinAt i high).Contains x ↔
      I.Contains x ∧ x i = if high then I.upper i else I.lower i := by
  constructor
  · intro h
    have he := h i
    simp only [pinAt, Function.update_self] at he
    refine ⟨?_, le_antisymm he.2 he.1⟩
    intro j
    by_cases hj : j = i
    · subst j
      have := I.bounds i
      split at he <;> omega
    · simpa [pinAt, hj] using h j
  · rintro ⟨hx, he⟩ j
    by_cases hj : j = i
    · subst j
      simp [pinAt, he]
    · simpa [pinAt, hj] using hx j

theorem Fiber.exact_pinAt_iff (P : Fiber N h r G) (I : Box N) (i : Fin N) (high : Bool)
    (x : Fin N → ℤ) :
    P.Exact (I.pinAt i high) x ↔
      P.Exact I x ∧ x i = if high then I.upper i else I.lower i := by
  rw [Exact, Box.pinAt_iff, Exact]
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

variable (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (V : ℤ)
  (test : Box N → Bool) (ht : ∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x)

include ht in
theorem test_false_iff :
    test I = false ↔ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V := by
  rw [Bool.eq_false_iff, ne_eq, ht, not_forall]
  simp only [not_imp, Int.not_le, Int.lt_add_one_iff]

include ht in
theorem pin_step (i : Fin N) (hex : ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) :
    ∃ x, P.Exact (I.pinAt i (test (I.pinAt i false))) x ∧ c ⬝ᵥ x ≤ V := by
  cases he : test (I.pinAt i false) with
  | false => exact (test_false_iff P _ c V test ht).mp he
  | true =>
    obtain ⟨x, hx, hc⟩ := hex
    have hne : x i ≠ I.lower i := by
      intro hlow
      have h := (ht _).mp he x ((P.exact_pinAt_iff I i false x).mpr ⟨hx, hlow⟩)
      omega
    refine ⟨x, (P.exact_pinAt_iff I i true x).mpr ⟨hx, ?_⟩, hc⟩
    change x i = I.upper i
    have := hx.1 i
    have := I.bounds i
    omega

end GroupOptimization.GeneralDeltaIP.Gain
