import GeneralDeltaChallenges.Halving
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Adding gain residues to a group label

The product group of fact f3643ab20b20508c records the original label and
the gain modulo S in each row. Multiplicities may be any integers.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N r : ℕ} {G : Type}

def augmentedLabel (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (i : Fin N) : G × (Fin r → ZMod S) :=
  (γ i, fun j ↦ (W j i : ZMod S))

def augmentedTarget (S : ℕ) (t : Fin r → ℤ) (α : G) : G × (Fin r → ZMod S) :=
  (α, fun j ↦ (t j : ZMod S))

def ProductLabels : Prop :=
  (∀ {N r : ℕ} {G : Type} [AddCommGroup G] (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (t : Fin r → ℤ) (α : G) (x : Fin N → ℤ),
    label (augmentedLabel S W γ) x = augmentedTarget S t α ↔
      label γ x = α ∧ ∃ z : Fin r → ℤ, W *ᵥ x = t + (S : ℤ) • z) ∧
  (∀ (G : Type) [Fintype G] (S r : ℕ) [NeZero S],
    Fintype.card (G × (Fin r → ZMod S)) = Fintype.card G * S ^ r)

end GroupOptimization.GeneralDeltaIP.Gain
