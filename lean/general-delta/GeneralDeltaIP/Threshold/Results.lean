import GeneralDeltaIP.Threshold.Basic
import GeneralDeltaIP.DualPrice.Basic
import GeneralDeltaIP.Interpolation.Results

/-! # Exact lower bounds via relaxed factor prices

Farkas over the rationals supplies a price at every valid integral
threshold. The same equivalence covers the empty attainable set.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r S : ℕ} {G : Type} [AddCommGroup G] {P : Fiber N h r G}

theorem Fiber.threshold_of_interpolation (hi : InterpolationAt P.T P.W P.γ S) :
    P.ThresholdAt S := by
  intro I c V
  constructor
  · intro lower
    let Ω := {x // P.Relaxed I S x}
    have : Finite Ω := Box.finite (I := I) (fun _ h ↦ h.1)
    let _ := Fintype.ofFinite Ω
    let x : Ω → Fin N → ℤ := Subtype.val
    have hh : ∃ p, ∀ i : Ω, P.Cut c V (x i) p := by
      apply (dualPrice (fun i ↦ P.W *ᵥ x i) (fun i ↦ c ⬝ᵥ x i) P.t V).mp
      intro w hw hs hm
      obtain ⟨y,h₁,h₂,h₃,h₄,hy⟩ := hi I P.f P.t P.g c x w
        (fun i ↦ relaxed_iff.mp i.property) hw hs hm
      have hl := lower y ⟨h₁,h₂,h₃,h₄⟩
      exact le_trans (by exact_mod_cast hl) hy
    obtain ⟨p,hp⟩ := hh
    exact ⟨p,fun y hy ↦ hp ⟨y,hy⟩⟩
  · rintro ⟨p,hp⟩ x hx
    exact (hp x (hx.relaxed S)).lower hx

theorem threshold : Threshold := by
  intro N h r G _ _ P B d hB hd hr hs hg
  exact Fiber.threshold_of_interpolation (interpolation _ _ _ _ _ hB hd hr hs hg)

/-- Infeasibility can be tested one unit above the largest possible binary price. -/
theorem Fiber.ThresholdAt.infeasible (h : P.ThresholdAt S) (I : Box N) (c : Fin N → ℤ) :
    (¬ ∃ x, P.Exact I x) ↔
      ∃ p : Fin r → ℚ, ∀ x, P.Relaxed I S x → P.Cut c (norm c + 1) x p := by
  rw [← h I c]
  constructor
  · exact fun hn x hx ↦ (hn ⟨x,hx⟩).elim
  · rintro hh ⟨x,hx⟩
    have h₁ := hh x hx
    have ⟨h₂,h₃⟩ := price_in I c x hx.1
    omega

end GroupOptimization.GeneralDeltaIP.Gain
