import GeneralDeltaIP.Paper3.KpMarks
import GeneralDeltaIP.CliqueRelease.Results
import GeneralDeltaIP.CliqueSpokes.Results
import GeneralDeltaIP.CliqueSection.Results

/-!
# Physical choices of pins and response maps for a folded private cell
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ}

/-- Pinning labels gives an exact response to ordinary prices, with one
optional free star price. Every required arm is a surviving physical label. -/
structure Choice (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (i : E) where
  pins : Set E
  inside : pins ⊆ t ⁻¹' {i}
  resp : Bits E →ₗ[ZMod 2] Bits (M ⊕ E)
  support : ∀ w, Function.support (resp w) ⊆ (Sum.inl '' sees X t f R i ∪ {Sum.inr i})
  free : ∀ p : Bits M, Set.EqOn p 0 Y → ∀ x : Bits E,
    (Traced (privateSpace X t i) f g x p 0 ∧ ∀ e ∈ pins, x e = 0) ↔
      ∃ v : Bits E, ∀ w : Bits E, Function.support w ⊆ t ⁻¹' {i} →
        w ⬝ᵥ x = resp w ⬝ᵥ Sum.elim p v
  conserve : ∀ w ∈ privateSpace X t i, resp w = Sum.elim (R.indicator (f w)) 0
  graph : ((sees X t f R i).Nontrivial ∧
      ∃ j : M → E, (∀ a ∈ sees X t f R i, j a ∈ t ⁻¹' {i} ∧
        resp (Pi.single (j a) 1) = Relations.pair (.inl a) (.inr i)) ∧
        ∀ p u x, Traced (privateSpace X t i) f g x p u → (∀ e ∈ pins, x e = 0) →
          ∃ c : ZMod 2, ∀ a ∈ sees X t f R i, x (j a) = p a + c) ∨
    ((∀ w, resp w (.inr i) = 0) ∧
      ∀ a ∈ sees X t f R i, ∀ b ∈ sees X t f R i, a ≠ b →
        sees X t f R i = {a,b} ∧ ∃ e ∈ t ⁻¹' {i},
          resp (Pi.single e 1) = Relations.pair (.inl a) (.inl b) ∧
          ∀ p u x, Traced (privateSpace X t i) f g x p u → (∀ e ∈ pins, x e = 0) →
            x e = p a + p b)

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
