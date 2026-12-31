import GeneralDeltaChallenges.ExteriorPin
import GeneralDeltaChallenges.ExteriorObserve

/-! # Making observations before or after specialization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def Commute : Prop :=
  ∀ {E J M N : Type} (T : Relations.Rel E M) (D : Set E) (q : J → E) (p : M → N),
    observe (restrictTo p T) D q = restrictTo p (observe T D q)

def ObserveVertex : Prop :=
  ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J] (T : Relations.Rel E M)
    (D : Set E) (q : J → E) (k : ℕ),
    Injective q → repair (dual T) k → repair (dual (observe T D q)) k

def ObserveBoth : Prop :=
  ∀ {E J : Type} [Fintype E] [Fintype J] {n : ℕ} (T : Relations.Rel E (Fin (n+1)))
    (D : Set E) (q : J → E) (k : ℕ),
    Injective q → within T k → within (observe T D q) k

end GroupOptimization.GeneralDeltaIP.Exterior
