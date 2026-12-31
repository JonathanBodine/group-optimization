import GeneralDeltaChallenges.GridSelection

/-! # Preparing a bundle between equally sized terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

/-- All positions remain in the ground type. Both the contracted and
deleted positions are given independent free coordinates. -/
def cleared (U : Space E) (J D : Set E) := free (center U J) (J ∪ D)

def ordinary (X Y : Set E) (P : Set (Set E)) := (X ∪ Y ∪ ⋃₀ P)ᶜ

def Collectible (U : Space E) (X Y : Set E) (P : Set (Set E)) (b d : ℕ) : Prop :=
  ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

structure LinkedBundle (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop where
  sep : Disjoint X Y
  left : X.ncard = t
  right : Y.ncard = t
  link : Connects U X Y t
  bundle : Bundle U P
  off : Disjoint (X ∪ Y) (⋃₀ P)

structure Prepared (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop
    extends LinkedBundle U X Y P t where
  pin : ∀ e ∈ ⋃₀ P, ¬ Connects (center U {e}) X Y t
  drop : ∀ e ∈ ordinary X Y P, Connects (free U {e}) X Y t →
    rk U {e}ᶜ < rk U Set.univ

def ClearLaws : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (J D : Set E),
    (Disjoint J D → center (free U D) J = free (center U J) D) ∧
    (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
    (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ)

def Prepare : Prop :=
  ∀ {E : Type} [Fintype E] (n t b d : ℕ) (U : Space E) (X Y : Set E) (P : Set (Set E)),
    b ≤ t → OmitBoth n U → LinkedBundle U X Y P t → ¬ Collectible U X Y P b d →
    ∃ (V : Space E) (Q : Set (Set E)), OmitBoth n V ∧ Prepared V X Y Q t ∧
      P.ncard < Q.ncard + d ∧ ¬ Collectible V X Y Q b d

end GroupOptimization.GeneralDeltaIP.Grid
