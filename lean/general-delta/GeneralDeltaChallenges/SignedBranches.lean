import GeneralDeltaChallenges.SignedColor

/-! # Zero clique models and unused branches of a packing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

structure Model (G : Net V) (B : I → Set V) : Prop where
  active : ∀ i, (B i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (B i) (B j))
  tree : ∀ i, Connected G.clean (B i)
  link : ∀ i j, i ≠ j → Joins G (B i) (B j) 0

/-- Every marked vertex has two disjoint ways out through its own
branch to any two other branches. -/
structure Rooted (G : Net V) (B : I → Set V) (r : I → V) : Prop extends Model G B where
  root : ∀ i, r i ∈ B i
  cross : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    ∃ x y S, Path G x y 0 S ∧ S ⊆ B i ∧ r i ∈ S ∧
      (∃ z ∈ B j, G.adj z x 0) ∧ (∃ z ∈ B l, G.adj y z 0)

def TwinBranches : Prop :=
  ∀ {V I : Type} (G : Net V) (B : I × Bool → Set V), Model G B →
    ∃ r, Rooted G (fun i ↦ B (i,false) ∪ B (i,true)) r

def ClearBranches : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (B : I → Set V) (r : I → V) (k : ℕ),
    Model G B → (∀ i, r i ∈ B i) →
    (∃ S : Fin k → Set V, (∀ i, Odd G (Set.range r) (S i)) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j))) →
    ∃ (S : Fin k → Set V) (F : Set I),
      (∀ i, Odd G (Set.range r) (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      Fintype.card I ≤ F.ncard + 2*k ∧ ∀ i, ∀ j ∈ F, Disjoint (S i) (B j)

def Extra (G : Net V) (k : ℕ) : Prop :=
  ∃ (p : V → ZMod 2) (B : Fin k × Bool → Set V), Model (G.shift p) B ∧
    ∀ i, Joins (G.shift p) (B (i,false)) (B (i,true)) 1

end GroupOptimization.GeneralDeltaIP.Signed
