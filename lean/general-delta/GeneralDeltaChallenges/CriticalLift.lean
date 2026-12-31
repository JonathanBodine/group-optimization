import GeneralDeltaChallenges.Feedback

/-! # A persistent self-mate component in the directed lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Packing BrambleWall

variable {I V : Type}

def both (R : Finset V) : Finset (State V) := R ×ˢ univ

def Negative (f : I → Dart V) (R : Finset V) : Prop :=
  (lift (Set.range f)).Bad (both R)

def SiteAlternative : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V), SiteCycle f R →
    Negative f R ∨ SiteWord f R

/-- A strong set containing every cyclic strong set supported in R.
Every arc between its vertices is allowed. -/
structure Center (f : I → Dart V) (R : Finset V) (S : Finset (State V)) : Prop where
  sub : sites S ⊆ R
  live : Live (directed f) S
  strong : SimpleIsStronglyConnectedSet (directed f) S
  stable : ∀ x ∈ S, mate x ∈ S
  covers : ∀ T : Finset (State V), sites T ⊆ R →
    SimpleIsStronglyConnectedSet (directed f) T → Live (directed f) T → T ⊆ S

/-- Even if the initial region is reduced, the same center rule
applies after any bounded deletion in it. -/
def Persistent (f : I → Dart V) (R : Finset V) (t : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ t → ∃ S, Center f (R \ X) S

def SiteClear (f : I → Dart V) (R : Finset V) (k : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ k ∧ ∀ A ⊆ R, SiteCycle f A → ¬ Disjoint A X

def CriticalStep : Prop :=
  ∀ a b t : ℕ, ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
    (R : Finset V), Limited (Values f) a →
    (∀ H ⊆ R, (∃ A ⊆ R, SiteCycle f A ∧ Disjoint A H) → SiteClear f H b) →
    ¬ SiteClear f R k → Persistent f R t

def NoCenter : Prop :=
  ∀ p a d : ℕ, 0 < d → ∃ t : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), (lift (Set.range f)).Pack univ p → Degree f d →
    Limited (Values f) a → ¬ Persistent f R t

def CriticalReduction : Prop := NoCenter → PhysicalFeedback

end GroupOptimization.GeneralDeltaIP.Flow
