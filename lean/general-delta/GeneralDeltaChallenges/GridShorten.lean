import GeneralDeltaChallenges.GridBundle

/-! # Contractions and cuts of a bundle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Empty strands are discarded after pinning. -/
def shorten (P : Set (Set E)) (J : Set E) := (fun C ↦ C \ J) '' {C ∈ P | ¬ C ⊆ J}

def straddling (P : Set (Set E)) (A : Set E) :=
  {C ∈ P | (C ∩ A).Nonempty ∧ (C \ A).Nonempty}

def PinBundle : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (J : Set E),
    Bundle U P → J ⊆ ⋃₀ P →
    Bundle (center U J) (shorten P J) ∧ ⋃₀ (shorten P J) = (⋃₀ P) \ J ∧
      (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard

def DeleteBundle : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (J : Set E),
    Bundle U P → Disjoint (⋃₀ P) J → (Bundle (free U J) P)

def CrossCount : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (A : Set E),
    Bundle U P → (straddling P A).ncard ≤ cutOrder U A + 1

end GroupOptimization.GeneralDeltaIP.Grid
