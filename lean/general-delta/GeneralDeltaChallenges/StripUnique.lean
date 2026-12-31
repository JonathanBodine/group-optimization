import GeneralDeltaChallenges.ExteriorRoute
import GeneralDeltaChallenges.TraversalWidth
import GeneralDeltaChallenges.LinearWidth

/-! # A labelled minor determined by a unique choice of pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

def response (U : Space I) (P S : Set I) := project (center U P) S

def uniqueOn (U : Space I) (S R C : Set I) :=
  C ⊆ R ∧ ∀ D ⊆ R, response U D S = response U C S → D = C

def UniqueWidth : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∃ w : ℕ, ∀ {I : Type} [Fintype I] (U : Space I) (S C : Set I),
    3 ≤ S.ncard → S.ncard ≤ h → uniqueOn U S Sᶜ C → linearWidth U ≤ w

def Enlarge : Prop :=
  ∀ {I : Type} (U : Space I) (S C T : Set I), S ⊆ T →
    uniqueOn U S Sᶜ C → uniqueOn U T Tᶜ (C \ T)

def SmallBorder : Prop :=
  UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I] (U : Space I) (S C : Set I),
    S.ncard ≤ h → uniqueOn U S Sᶜ C → linearWidth U ≤ w

def RestrictUnique : Prop :=
  ∀ {I : Type} (U : Space I) (S R C : Set I), Disjoint S R → uniqueOn U S R C →
    let T : Set ↥(S ∪ R) := Subtype.val ⁻¹' S
    uniqueOn (project U (S ∪ R)) T Tᶜ (Subtype.val ⁻¹' C)

def InteriorWidth : Prop :=
  UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I]
    (U : Space I) (S R C : Set I), S.ncard ≤ h → Disjoint S R →
    uniqueOn U S R C → linearWidth (project U (S ∪ R)) ≤ w

end GroupOptimization.GeneralDeltaIP.Strip
