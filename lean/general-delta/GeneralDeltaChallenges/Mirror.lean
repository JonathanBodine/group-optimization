import GeneralDeltaChallenges.Patch

/-!
# The two sheets of a signed graph

A vertex is a literal. The involution reverses signs. Fixed points
represent ground and are isolated in the pair graph. A negative closed
walk in the original graph lifts to a path from a literal to its reverse.
Packing is measured on sets closed under sign reversal.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

structure Mirror (V : Type) where
  rev : V → V
  inv : Function.Involutive rev
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  flip : ∀ {u v}, adj u v → adj (rev u) (rev v)
  free : ∀ {u v}, adj u v → rev u ≠ u

namespace Mirror

variable {V : Type} (G : Mirror V) (S : Finset V)

def Stable : Prop := ∀ v ∈ S, G.rev v ∈ S

inductive Walk : ℕ → V → V → Prop
  | here {v} (hv : v ∈ S) : Walk 0 v v
  | step {k u v w} (hu : u ∈ S) (edge : G.adj u v) (tail : Walk k v w) : Walk (k+1) u w

def Near (r : ℕ) (u v : V) : Prop := ∃ k ≤ r, G.Walk S k u v

def ball (r : ℕ) (u : V) : Finset V := S.filter fun v ↦ G.Near S r u v

def Short (r : ℕ) : Prop := ∃ v, G.rev v ≠ v ∧ G.Near S r v (G.rev v)

def Bad : Prop := ∃ r, G.Short S r

def Pack (q : ℕ) : Prop :=
  ∀ A : Finset (Finset V), (∀ X ∈ A, X ⊆ S ∧ G.Stable X ∧ G.Bad X) →
    (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y) → A.card ≤ q

def Coherent : Prop :=
  (∀ v ∈ S, G.rev v ≠ v → G.rev v ∉ S) ∧
  (∀ v ∈ S, ∀ w, G.adj v w → G.rev w ∉ S)

def Padded (r l : ℕ) : Prop :=
  ∃ A : Finset (Finset V), A.card ≤ l ∧
    (∀ X ∈ A, X ⊆ S ∧ G.Coherent X) ∧
    ∀ v ∈ S, ∃ X ∈ A, G.ball S r v ⊆ X

end Mirror

def BalancedSheets : Prop :=
  ∀ {V : Type} (G : Mirror V) (S : Finset V), G.Stable S → ¬ G.Bad S →
    ∃ X : Finset V, X ⊆ S ∧ G.Coherent X ∧
      (∀ v ∈ S, v ∈ X ∨ G.rev v ∈ X) ∧
      ∀ v ∈ X, ∀ w ∈ S, G.adj v w → w ∈ X

def PaddedCover : Prop :=
  ∀ q : ℕ, ∃ l : ℕ, ∀ r : ℕ, ∃ K : ℕ,
    ∀ {V : Type} (G : Mirror V) (S : Finset V), G.Stable S → G.Pack S q →
      ¬ G.Short S K → G.Padded S r l

end GroupOptimization.GeneralDeltaIP.Gain
