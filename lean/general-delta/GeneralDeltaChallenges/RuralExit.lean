import GeneralDeltaChallenges.Rural
import GeneralDeltaChallenges.JourneyFamily

/-! # Keeping three named starting points when adding a fourth exit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

open DirectedPaths

def Exits (a b : E → V) (H : Set E) (A Z X : Set V) (q : I → V) :=
  ∃ R : I → Set V, Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
    ∀ i, R i ⊆ A ∧ Tied a b H (R i) ∧ R i ∩ X = {q i} ∧ (R i ∩ Z).Nonempty

def exitGraph (a b : E → V) (H : Set E) (A X : Set V) (q : Fin 3 → V) :
    Digraph (Option V) :=
  ⟨fun x y ↦ match x,y with
    | _, none => False
    | none, some v => v ∈ X \ Set.range q
    | some u, some v => v ∈ A \ X ∧ Adj a b H u v⟩

def starts (q : Fin 3 → V) := insert none (some '' Set.range q)

def NoCut : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
    (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
    Exits a b H A Z X q →
    ∀ P C : Finset (Option V), starts q ⊆ C → Disjoint (P : Set (Option V)) (some '' Z) →
    (∀ u ∈ P, ∀ v, (exitGraph a b H A X q).Adj u v → v ∈ C) →
    4 ≤ (C \ P).card

def ReadExits : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V) (q : Fin 3 → V),
    X ⊆ A → Set.range q ⊆ X → Injective q →
    ∀ L : DirectedPaths.Linkage (exitGraph a b H A X q) 4,
      (L.starts : Set (Option V)) = starts q → (L.ends : Set (Option V)) ⊆ some '' Z →
      ∃ x ∈ X \ Set.range q, Exits a b H A Z X (Fin.cons x q)

def Augment : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
    (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
    Exits a b H A Z X q → ∃ x ∈ X \ Set.range q, Exits a b H A Z X (Fin.cons x q)

end GroupOptimization.GeneralDeltaIP.Rural
