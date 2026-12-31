import GeneralDeltaChallenges.Mesh
import GeneralDeltaChallenges.LaneSelection

/-! # Interior tracks and exterior pairings at two ordered lists of ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type} {k m w : ℕ}

abbrev Terminals (V : Type) (w : ℕ) := Bool × Fin w → State V

def terminals (τ : Terminals V w) (d : Bool) : Finset (State V) :=
  univ.image fun j ↦ τ (d,j)

def Separated (τ : Terminals V w) := Function.Injective (fun i ↦ (τ i).1)

/-- All contacts with the protected region occur at ports, with
outgoing readings on departure and incoming readings on arrival. -/
def External (W : Set V) (τ : Terminals V w) (D : Digraph (State V)) : Prop :=
  ∀ ⦃x y⦄, D.Adj x y → (x.1 ∈ W → ∃ i, x = τ i) ∧ (y.1 ∈ W → ∃ i, y = mate (τ i))

/-- Both port classes can be linked to their own mates in the same exterior. -/
def Switches (D : Digraph (State V)) (τ : Terminals V w) (n : ℕ) : Prop :=
  ∀ d, Joins D (terminals τ d) ((terminals τ d).image mate) n

/-- The exterior pairs ports, using disjoint physical sets. The order
of a pair records one of its two possible readings. -/
structure OutsidePairs (f : I → Dart V) (W : Set V) (τ : Terminals V w) (M : Ports m w)
    (X : Fin m → Set V) : Prop where
  disjoint : Pairwise fun i j ↦ Disjoint (X i) (X j)
  step : ∀ i, Connect f (X i) (τ (M (i,false))) (mate (τ (M (i,true))))
  only : ∀ i, ∀ v ∈ X i, v ∈ W → ∃ d, v = (τ (M (i,d))).1

def MatchExterior : Prop :=
  ∀ p n : ℕ, ∃ q : ℕ, ∀ {V I : Type} [Fintype V] (f : I → Dart V),
    (lift (Set.range f)).Pack univ p → ∀ {w : ℕ} (W : Set V) (τ : Terminals V w),
    Separated τ → ∀ D, Displays f D → External W τ D → Switches D τ q →
      ∃ m, ∃ M : Ports m w, (∀ d, n ≤ (sideEnds M d).card) ∧ ∃ X, OutsidePairs f W τ M X

/-- The input at the top uses the mate of the outgoing reading.
The output at the bottom uses the outgoing reading itself. -/
def Interior (f : I → Dart V) (W : Set V) (τ : Terminals V w) (k : ℕ) : Prop :=
  ∀ a : Bool → Fin (8*k) → Fin w, (∀ d, StrictMono (a d)) →
    ∃ Y : Fin (8*k) → Set V, Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i, Y i ⊆ W) ∧
      (∀ i, Connect f (Y i) (mate (τ (false,a false i))) (τ (true,a true i))) ∧
      ∀ i d j, (τ (d,j)).1 ∈ Y i → a d i = j

def Network (f : I → Dart V) (k q : ℕ) : Prop :=
  ∃ w : ℕ, ∃ (W : Set V) (τ : Terminals V w) (D : Digraph (State V)),
    Separated τ ∧ Interior f W τ k ∧ Displays f D ∧ External W τ D ∧ Switches D τ q

def NetworkBound : Prop :=
  ∀ p a, ∃ q, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V),
    (lift (Set.range f)).Pack univ p → Limited (Values f) a → ¬ Network f (p+a+1) q

def MeshNetwork : Prop :=
  ∀ a k q : ℕ, 0 < k → ∃ b s : ℕ, 2 ≤ s ∧ ∀ {V I : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), Limited (Values f) a → Persistent f R b →
    ∀ M : Mesh f (2*s) s, FixedMesh M R b 78 → Network f k q

end GroupOptimization.GeneralDeltaIP.Flow
