import GeneralDeltaChallenges.SignedPairs
import GeneralDeltaChallenges.DirectedPacking

/-! # Packing and feedback in an ordinary digraph and in the signed lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Packing BrambleWall

variable {V I : Type}

/-- A transversal for live sets contained in the specified region. -/
def Clears (D : Digraph V) (R : Finset V) (k : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ k ∧ ∀ S ⊆ R, Live D S → ¬ Disjoint S X

def DirectedFeedback : Prop :=
  ∀ a : ℕ, ∃ k : ℕ, ∀ {V : Type} [Fintype V] (D : Digraph V) (R : Finset V),
    Limit (fun S ↦ S ⊆ R ∧ Live D S) a → Clears D R k

def Topological : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (R : Finset V),
    (∀ S ⊆ R, ¬ Live D S) →
    ∃ τ : V → ℕ, Function.Injective τ ∧ ∀ x ∈ R, ∀ y ∈ R, D.Adj x y → τ x < τ y

def directed (f : I → Dart V) : Digraph (State V) := ⟨fun x y ↦ ∃ i, (f i).Goes x y⟩

def sites (S : Finset (State V)) := S.image Prod.fst

def Sheet (S : Finset (State V)) : Prop := ∀ x ∈ S, mate x ∉ S

def SiteWord (f : I → Dart V) (R : Finset V) : Prop :=
  ∃ E : Finset I, E.Nonempty ∧ ∑ i ∈ E, Values f i = 0 ∧
    ∀ i ∈ E, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R

def SheetWord : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V)),
    Sheet S → Live (directed f) S → SiteWord f (sites S)

def SiteCycle (f : I → Dart V) (R : Finset V) : Prop :=
  ∃ S, Live (directed f) S ∧ sites S = R

def SitePacking : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (p a : ℕ),
    (lift (Set.range f)).Pack univ p → Limited (Values f) a → Limit (SiteCycle f) (p+a)

def SheetLimit : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (a : ℕ), Limited (Values f) a →
    ∀ S, Sheet S → Limit (fun T ↦ T ⊆ S ∧ Live (directed f) T) a

def SiteOrder : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (X : Finset V),
    (∀ R, SiteCycle f R → ¬ Disjoint R X) → Ordered f X

end GroupOptimization.GeneralDeltaIP.Flow
