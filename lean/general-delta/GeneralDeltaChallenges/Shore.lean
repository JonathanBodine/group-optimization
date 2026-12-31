import GeneralDeltaChallenges.Minimum
import GeneralDeltaChallenges.Triangular

/-! # Small shores in minimum counterexamples to bounded distance -/

namespace GroupOptimization.GeneralDeltaIP.Minimum

open Binary Cap Saturation Triangular

/-- Exchange bounds the label count on the regular side, for arbitrary
cost thresholds, whenever the two section identities hold. -/
def ShoreBound : Prop :=
  ∀ D : ℕ, ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
    ∀ (j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Minimal D j L →
    ∀ (X : Set ι) [Fintype X], AtMost (sectionSpace L X) 1 →
      Regular (project (modTwo L) X) →
      sectionSpace (modTwo L) X = modTwo (sectionSpace L X) →
      sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ) →
      Nat.card X ≤ g (cutOrder L X)

/-- The smaller shore is bounded in terms of the cut order. The same
function is to work on every member of the family and in either polarity. -/
def Controlled {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) (g : ℕ → ℕ) : Prop :=
  ∀ X : Set ι, min (Nat.card X) (Nat.card ↥(Xᶜ : Set ι)) ≤ g (cutOrder U X)

/-- The minimum-size argument at the start of c9bda9ed600fb6d0. -/
def ObstructionFamily : Prop :=
  ¬ BoundedDistance →
    ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
    ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
      Minimal D (2 * k) L ∧
      ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
        k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Controlled U g

end GroupOptimization.GeneralDeltaIP.Minimum
