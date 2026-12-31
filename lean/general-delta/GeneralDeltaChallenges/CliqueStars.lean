import GeneralDeltaChallenges.CliquePattern
import GeneralDeltaChallenges.CliqueLift

/-! # The two-star obstruction in arbitrary saturated binary minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {α β ι : Type}

/-- Row a is the center, x is the long column. The leaf rows r and
the paired columns q are indexed together. -/
def OddStar {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
    (r : Fin m → α) (q : Fin m → β) : Prop :=
  (∃ t, digit (A a x) t) ∧
  (∀ i, digit (A a (q i)) 1 ∧ digit (A (r i) x) 1) ∧
  (∀ i j, digit (A (r i) (q j)) (if i = j then 1 else 0))

def ChartLimit : Prop :=
  ∀ P : Finset ℚ, ∃ h : ℕ,
    ∀ {α β : Type} {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
      (r : Fin m → α) (q : Fin m → β), InPalette P A → OddStar A a x r q → m ≤ h

/-- A binary column configuration, phrased in terms of the values of
all row words. The indicated unit coordinates vary independently and
the last column is their leaf sum, possibly plus the center. -/
def StarChart {m : ℕ} (U : Submodule (ZMod 2) (ι → ZMod 2))
    (a x : ι) (r q : Fin m → ι) : Prop :=
  (∀ u : ZMod 2, ∀ v : Fin m → ZMod 2, ∃ z ∈ U, z a = u ∧ ∀ i, z (r i) = v i) ∧
  (∀ z ∈ U, ∀ i, z (q i) = z a + z (r i)) ∧
  (∃ t : ZMod 2, ∀ z ∈ U, z x = t * z a + ∑ i, z (r i))

def TwoStar : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ h : ℕ, 4 ≤ h ∧
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
    ∀ {κ : Type} [Fintype κ] (U : Submodule (ZMod 2) (κ → ZMod 2)),
      HasMinor (modTwo L) U →
      ∀ {m : ℕ} (a x : κ) (r q : Fin m → κ), StarChart U a x r q → m ≤ h

end GroupOptimization.GeneralDeltaIP.Clique
