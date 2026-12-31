import GeneralDeltaChallenges.GridPrepare
import GeneralDeltaChallenges.GridPrefix

/-! # A common basis and the order of the exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Spans (U : Space E) (S : Set E) := rk U S = rk U Set.univ

def IsBasis (U : Space E) (S : Set E) := rk U S = S.ncard ∧ Spans U S

structure BasisOrder [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) : Prop extends LinkedBundle U X Y P t where
  first : IsBasis U (X ∪ ordinary X Y P)
  last : IsBasis U (Y ∪ ordinary X Y P)
  inj : Set.InjOn f (X ∪ Y)ᶜ
  tight : ∀ i, Tight U X Y t (prefixSet X Y f i)

def PrepareOrder : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ),
    Prepared U X Y P t → ∃ f, BasisOrder U X Y P t f

def SpanPrefix : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
    BasisOrder U X Y P t f → ∀ i,
    let S := prefixSet X Y f i
    let R := ordinary X Y P
    S ⊆ hull U (X ∪ (R ∩ S)) ∧ Sᶜ ⊆ hull U (Y ∪ (R \ S))

end GroupOptimization.GeneralDeltaIP.Grid
