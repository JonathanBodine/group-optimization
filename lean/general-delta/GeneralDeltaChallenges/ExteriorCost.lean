import GeneralDeltaChallenges.ExteriorPin
import GeneralDeltaChallenges.ExteriorObserve

/-! # Absolute cost bounds on tables from either repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

def rim [Fintype J] (f : J → Bits (Fin (n+1))) := table (derivative n ∘ f)

def VertexCost : Prop :=
  ∀ {J M : Type} [Fintype J] [Fintype M] (f : J → Bits M) (e : ℕ),
    repair (dual (table f)) e → editRows f Set.univ (12*e)

def RimCoordinates : Prop :=
  ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
    Coordinates (rim f) ⊤ (rowMap f) (cyclic n) (derivative n)

def RimCost : Prop :=
  ∀ e : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
    within (rim f) e → good f k

end GroupOptimization.GeneralDeltaIP.Exterior
