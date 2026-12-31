import GeneralDeltaChallenges.Threshold
import GeneralDeltaIP.ProductLabels.Results
import GeneralDeltaIP.Penalty.Bounds
import Mathlib.Data.Fintype.Pi

/-! # Word sets, labels and exact gain certificates -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r S : ℕ} {G : Type} [AddCommGroup G]
  {P : Fiber N h r G} {I : Box N} {x : Fin N → ℤ}

theorem Box.Contains.binary (hx : I.Contains x) (i : Fin N) : x i = 0 ∨ x i = 1 := by
  have := I.bounds i
  have := hx i
  omega

theorem Box.finite {Q : (Fin N → ℤ) → Prop} (h : ∀ x, Q x → I.Contains x) :
    Finite {x // Q x} := by
  let f (x : {x // Q x}) (i : Fin N) : Bool := decide (x.val i = 1)
  apply Finite.of_injective f
  intro a b he
  ext i
  have hh := congrFun he i
  have ha := (h _ a.property).binary i
  have hb := (h _ b.property).binary i
  simp [f] at hh
  omega

theorem Fiber.relaxed_iff :
    P.Relaxed I S x ↔ I.Contains x ∧ P.T *ᵥ x = P.f ∧ label P.γ x = P.g ∧
      ∃ z : Fin r → ℤ, P.W *ᵥ x = P.t + (S : ℤ) • z := by
  rw [Fiber.Relaxed, augmentedLabel_iff]

theorem Fiber.Exact.relaxed (hx : P.Exact I x) (S : ℕ) : P.Relaxed I S x :=
  Fiber.relaxed_iff.mpr ⟨hx.1,hx.2.1,hx.2.2.1,0,by rw [smul_zero,add_zero,hx.2.2.2]⟩

theorem Fiber.Cut.lower {c : Fin N → ℤ} {V : ℤ} {p : Fin r → ℚ}
    (hc : P.Cut c V x p) (hx : P.Exact I x) : V ≤ c ⬝ᵥ x := by
  have : (V : ℚ) ≤ ((c ⬝ᵥ x : ℤ) : ℚ) := by simpa [Fiber.Cut,hx.2.2.2] using hc
  exact_mod_cast this

/-- The zero-row case needs no splitting hypothesis. -/
theorem Fiber.no_gains (P : Fiber N h 0 G) (S : ℕ) : P.ThresholdAt S := by
  intro I c V
  constructor
  · intro lower
    refine ⟨0,fun x hx ↦ ?_⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := Fiber.relaxed_iff.mp hx
    have h := lower x ⟨h₁,h₂,h₃,Subsingleton.elim _ _⟩
    simp [Fiber.Cut]
    exact h
  · rintro ⟨p,hp⟩ x hx
    exact (hp x (hx.relaxed S)).lower hx

end GroupOptimization.GeneralDeltaIP.Gain
