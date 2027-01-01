import GeneralDeltaChallenges.AstraWalksMarks
import GeneralDeltaChallenges.AstraWalksSigns
import GeneralDeltaChallenges.FlowEqualityCore
import Challenges.GroupConstrainedIP.Lemmas.PackingData

/-! # Appendix K. Mate orbits and the two spectra

An orbit is indexed by its set of physical vertices. A subgraph keeps
the original edge indices, with a predicate for the retained edges.
The unlabelled double cover has zero gains, and the gain sum is evaluated
separately so changing a label never changes the type of a walk.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


def internal (f : I → Dart V) (i : I) := Communicate f ∅ (f i).tail (f i).head

def block [Fintype V] (f : I → Dart V) (x : State V) :=
  univ.filter fun y ↦ Communicate f ∅ x y

def orbit [Fintype V] (f : I → Dart V) (x : State V) := sites (block f x)

def orbits [Fintype V] (f : I → Dart V) := univ.image (orbit f)

def fixed [Fintype V] (f : I → Dart V) (O : Finset V) :=
  ∃ x, orbit f x = O ∧ block f x = block f (mate x)

def edges (f : I → Dart V) (O : Finset V) (i : I) :=
  internal f i ∧ (f i).tail.1 ∈ O

def base (f : I → Dart V) := gainLift f (fun _ ↦ (0:ℤ))

def allowed (f : I → Dart V) (E : I → Prop) (X : Finset V) (S : Finset I) :=
  ∀ i ∈ S, E i ∧ Signs.Inside f X i

def words [AddCommGroup G] (f : I → Dart V) (γ : I → G) (E : I → Prop) (R : Finset V) : Set G :=
  {g | ∃ S, allowed f E R S ∧ ∑ i ∈ S, Values f i = 0 ∧ ∑ i ∈ S, γ i = g}

def total [AddCommGroup G] (γ : I → G) (L : List (I × Bool)) :=
  (L.map (fun e ↦ γ e.1)).sum

def cycles [AddCommGroup G] (f : I → Dart V) (γ : I → G) (E : I → Prop) (R : Finset V) :=
  AddSubgroup.closure {g | ∃ C : SimpleCycle (base f), sites C.verts ⊆ R ∧
    (∀ e ∈ C.arcs, E e.1) ∧ total γ C.arcs = g}

def packingBound (f : I → Dart V) (q : ℕ) :=
  ∀ {J : Type} [Fintype J] (R : J → Finset V), Pairwise (fun j k ↦ Disjoint (R j) (R k)) →
    (∀ j, ¬ Signs.BalancedOn f (R j)) → Fintype.card J ≤ q

def OrbitsLaw : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G),
    ((∀ x, orbit f (mate x) = orbit f x ∧ x.1 ∈ orbit f x ∧
      block f (mate x) = (block f x).image mate) ∧
      (∀ O ∈ orbits f, ∀ R ∈ orbits f, O ≠ R → Disjoint O R) ∧
      (∀ O ∈ orbits f, ∀ i, edges f O i → Signs.Inside f O i)) ∧
    (∀ R, words f γ (fun _ ↦ True) R =
      {g | ∃ w : Finset V → G, (∀ O ∈ orbits f, w O ∈ words f γ (edges f O) R) ∧
        ∑ O ∈ orbits f, w O = g} ∧
      cycles f γ (fun _ ↦ True) R = ⨆ O ∈ orbits f, cycles f γ (edges f O) R) ∧
    (∀ X S, Component f X S → ∃ x, S ⊆ block f x ∧ S.image mate ⊆ block f (mate x)) ∧
    ((∀ x, block f x = block f (mate x) →
      (∃ P : DirPath (directed f), P.start = x ∧ P.finish = mate x ∧ ∀ y ∈ P.verts, y ∈ block f x) ∧
      ∃ C, Signs.OddCycle f C ∧ ∀ e ∈ C, edges f (orbit f x) e.1) ∧
      ∀ q, packingBound f q → ((orbits f).filter (fixed f)).card ≤ q) ∧
    (∀ x, block f x ≠ block f (mate x) → Sheet (block f x) ∧
      (∀ C : SimpleCycle (gainLift f γ), C.verts ⊆ block f x →
        Trails.Word f (C.arcs.map Prod.fst).toFinset ∧
          ∑ i ∈ (C.arcs.map Prod.fst).toFinset, γ i = C.gain) ∧
      (words f γ (edges f (orbit f x)) univ = {0} →
        cycles f γ (edges f (orbit f x)) univ = ⊥))

def Shift : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G),
    let H := cycles f γ (fun _ ↦ True) univ
    ∃ δ : I → H, (∀ i, internal f i ↔ ∃ O ∈ orbits f, edges f O i) ∧
      ∀ R, words f (fun i ↦ (δ i : G)) (internal f) R = words f γ (fun _ ↦ True) R ∧
        cycles f (fun i ↦ (δ i : G)) (internal f) R = cycles f γ (fun _ ↦ True) R

def Paired : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (c : ℕ), 2 ≤ Fintype.card G →
    Wall.PackingGainsAfterDeletion.{0,0,0} (Fintype.card G) c →
    words f γ (fun _ ↦ True) univ ≠ Set.univ →
    ∀ x, block f x ≠ block f (mate x) →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ c ∧ H ≠ ⊤ ∧
        ∀ C : SimpleCycle (gainLift f γ), C.verts ⊆ block f x →
          Disjoint (sites C.verts) X → C.gain ∈ H

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
