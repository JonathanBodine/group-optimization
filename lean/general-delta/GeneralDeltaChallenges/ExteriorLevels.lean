import GeneralDeltaChallenges.ExteriorInspect
import GeneralDeltaChallenges.ExteriorApex

/-! # Bounded artificial inputs and observations with an apex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def levelTests [Fintype E] [Fintype M] (T : Relations.Rel E M) (a : M) (s w e : ℕ) :=
  ∀ D, chart (domain (dual T)) D →
    ∀ {J : Type} [Fintype J] (q : J → E), Injective q → Set.range q ⊆ D →
    Fintype.card J ≤ s → ∀ C : Set M, C.ncard ≤ w →
      repair (dual (observe (restrictTo (merge a C) T) D q)) e

def levelRows (e : ℕ) := rowBound (12*e+1)

def levelInputs (e : ℕ) := columnBound (levelRows e)

def LevelTables : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (a : M) (e : ℕ),
    freeInput T → levelTests T a (levelRows e) (levelInputs e) e → tableCost (dual T) (12*e+1)

def LevelBound : Prop :=
  ∀ e : ℕ, ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (a : M),
    translation T → freeInput T → levelTests T a (levelRows e) (levelInputs e) e →
    repair (dual T) b

end GroupOptimization.GeneralDeltaIP.Exterior
