import GeneralDeltaChallenges.PruneGrid
import GeneralDeltaChallenges.FocusGraph

/-! # Orienting cuts by the ordinary grid in a grid or cone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open GroupOptimization.GeneralDeltaIP.Flag

def Minority : Prop :=
  ∀ n (S : Set (Edge n)), 100 ≤ n → cutOrder (gradient n) S ≤ 10 →
    S.ncard ≤ 1600 ∨ (Sᶜ).ncard ≤ 1600

def SpokeBound : Prop :=
  ∀ n (S : Set (Cone n)), cutOrder (cone n) S ≤ 2 →
    S.ncard ≤ 2 * (Sum.inl ⁻¹' S).ncard + 3

def ReadOrder : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (P : Set E) (f : I → E),
    Injective f → (∀ i, f i ∉ P) → ∀ S, cutOrder (pinRead U P f) (f ⁻¹' S) ≤ cutOrder U S

def small (f : Edge n → E) (S : Set E) := (f ⁻¹' S).ncard ≤ 1600

def GridTangle : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E) (n : ℕ) (f : Edge n → E),
    100 ≤ n → Injective f → (∀ i, f i ∉ P) → pinRead U P f = gradient n →
    Tangle U 10 (small f)

def Bounded [Fintype E] (U : Space E) (X : Space I) (b : ℕ) :=
  ∃ (P : Set E) (f : I → E) (C : Type) (_ : Fintype C) (p : E → C),
    Injective f ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = X ∧
    (Focus.Model U p ∨ Focus.Model (dual U) p) ∧ ∀ c, (fiber (p ∘ f) c).ncard ≤ b

def BoundedGrids : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ), 100 ≤ n → Regular U →
    (HasMinor U (gradient n) → Bounded U (gradient n) 3203) ∧
    (HasMinor U (cone n) → Bounded U (cone n) 3203)

end GroupOptimization.GeneralDeltaIP.Mosaic
