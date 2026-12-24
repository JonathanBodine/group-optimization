import TrimodularIP.Structural
import TrimodularIP.Rounding.Dyadic

/-!
# Lemmas 8.2 and 8.9 with the absolute integral bound supplied
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Batching
open scoped Classical

/-- One absolute witness to Theorem 5.1 for all applications in Section 8. -/
def integralConstant : ℕ := Caps.integral.choose

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {L H : (Fin n → ℝ) →ₗ[ℝ] ℝ}

theorem integralBound (h : MassRows D F γ) : IntegralWeightBound D F γ integralConstant :=
  Caps.integral.choose_spec D F γ h

theorem uniformRealPacking (h : MassRows D F γ)
    (hL : ConePrice D L)
    (hno : NoCheapTarget D F γ L) {z s : Fin n → ℝ}
    (hz : ∀ i, |(stacked D F *ᵥ z) i| ≤ 2) (hl : L z ≤ 2)
    (hs : 0 ≤ realMat D *ᵥ s) (hle : realMat D *ᵥ s ≤ realMat D *ᵥ z)
    {a b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ r, PositionRay D r → OnSupportFace D s (realVec r) →
      (Charged γ r → H (realVec r) ≤ b) ∧ (¬Charged γ r → H (realVec r) = 0))
    (hc : ∃ c : ι ⊕ κ → ℝ, ∑ i, |c i| ≤ a ∧
      ∀ x, OnSupportFace D s x → H x = c ⬝ᵥ (stacked D F *ᵥ x)) :
    H s ≤ 100 / 6 * (b * integralConstant + 6 * a) :=
  realPackingBound h.rounding h.tu (integralBound h) hL hno hz hl hs hle hb hr hc

theorem uniformDyadic {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
      (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
      (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ),
      MassData D F γ L z →
      ∀ (j : κ) (I : Set ι) (H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (q : ℝ),
        ((q = 1 ∧ ∀ x, H x = gain F j x) ∨ (q = 2 ∧ ∀ x, H x = -gain F j x)) →
        Extracts D I L H q ε c →
        ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ),
          Packing D z r w →
          (∀ i, 0 < w i → Fixed D I (realVec (r i)) ∧ H (realVec (r i)) = q) →
          ∑ i, w i ≤ B := by
  obtain ⟨B,h⟩ := dyadicBatchedRounding integralConstant hc hε
  refine ⟨B,?_⟩
  intro ι κ _ _ n D F γ L z hd
  exact h D F γ L z hd (integralBound hd.rows)

end GroupOptimization.TrimodularIP
