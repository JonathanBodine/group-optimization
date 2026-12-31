import GeneralDeltaChallenges.Packing

/-!
# The component test in 8714688ae8ac4533

A connected summand is a connected component on its own labels. We
quantify over disjoint sums up to relabelling to avoid choosing any
ordering of the components. A component of one label costs zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication Triangular Saturation

variable {ι κ : Type}

def Connected (U : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ S : Set ι, S.Nonempty → Sᶜ.Nonempty → 0 < cutOrder U S

def Summand (X : Submodule (ZMod 2) (κ → ZMod 2))
    (U : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∃ (η : Type) (Y : Submodule (ZMod 2) (η → ZMod 2)) (e : κ ⊕ η ≃ ι),
    copies U e = directSum X Y

def ComponentTest (U : Submodule (ZMod 2) (ι → ZMod 2)) (a : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (X : Submodule (ZMod 2) (κ → ZMod 2)),
    Summand X U → Connected X → ¬Regular X → regularDistance X ≤ a

/-- The fully disjoint length pays for the nonregular components. -/
def ComponentBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (a : ℕ),
    ComponentTest U a → regularDistance U ≤ a * sigma U

/-- At cap three there is no loss in testing the components individually. -/
def ComponentTestThree : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L 3 →
    ∀ a : ℕ, d₂ L ≤ a ↔ ComponentTest (modTwo L) a

end GroupOptimization.GeneralDeltaIP.Binary
