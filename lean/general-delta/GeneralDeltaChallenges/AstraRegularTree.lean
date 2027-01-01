import GeneralDeltaChallenges.Paper2TUFactors
import GroupOptimization.Statements.LaminarTrees

/-! # Binary trees without lower bounds on bag sizes

The common labels at a splice encode its fixed bijection. A branch is
built starting with one bag and cutting at any interior edge. Ports are
those separators still exposed. The inductive definition eliminates a
matched family one edge at a time, always retaining exposed coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Set BinaryMatroids TableauTests
open scoped symmDiff

namespace Tree

variable {α : Type}

/-- Coindependence means no cocircuit is contained in the port. -/
def Port (M : Matroid α) (S : Set α) (k : ℕ) :=
  S ⊆ M.E ∧ M.Coindep S ∧
    ((k = 1 ∧ S = ∅) ∨ (k = 2 ∧ S.ncard = 1 ∧ M.Indep S) ∨
      (k = 3 ∧ S.ncard = 3 ∧ M.IsCircuit S))

def Matched (F G M : Matroid α) :=
  M.E = F.E ∆ G.E ∧ ∀ C, IsCycle M C ↔
    ∃ L R, IsCycle F L ∧ IsCycle G R ∧ L ∩ (F.E ∩ G.E) = R ∩ (F.E ∩ G.E) ∧ C = L ∆ R

/-- No lower bound on the numbers of elements of the two shores. -/
def Splice (k : ℕ) (F G M : Matroid α) :=
  Binary F ∧ Binary G ∧ Port F (F.E ∩ G.E) k ∧ Port G (F.E ∩ G.E) k ∧ Matched F G M

inductive Branch : Matroid α → Set (Set α × ℕ) → Prop
  | bag {M L} : Binary M → (∀ p ∈ L, Port M p.1 p.2) → Branch M L
  | join {F G M L R h} :
      Branch F (insert (F.E ∩ G.E,h) L) → Branch G (insert (F.E ∩ G.E,h) R) →
      (∀ p ∈ L, p.1 ⊆ F.E \ G.E) → (∀ p ∈ R, p.1 ⊆ G.E \ F.E) →
      Matched F G M → Binary M → Branch M (L ∪ R)

def Traces (M : Matroid α) (S : Set α) :=
  (∀ T ⊆ S, ∃ C, IsCycle M C ∧ C ∩ S = T) ∧
    (∀ T ⊆ S, IsCycle M T ↔ T = ∅ ∨ (S.ncard = 3 ∧ T = S))

def Sides : Prop :=
  ∀ {α : Type} [Fintype α] (F G M : Matroid α) (k : ℕ),
    Branch F {(F.E ∩ G.E,k)} → Branch G {(F.E ∩ G.E,k)} →
    Matched F G M →
    let S := F.E ∩ G.E
    (∀ L R, L ⊆ F.E \ S → R ⊆ G.E \ S →
      (IsCycle M (L ∪ R) ↔ ∃ D ⊆ S, IsCycle F (L ∪ D) ∧ IsCycle G (R ∪ D))) ∧
    Traces F S ∧ Traces G S ∧
    connectivity M (F.E \ S) = S.ncard - (if S.ncard = 3 then 1 else 0)

def Ranks : Prop :=
  ∀ {α : Type} [Fintype α] (k : ℕ) (F G M : Matroid α), Splice k F G M →
    SideRanks k F G M ∧ SideRanks k G F M ∧
    ((k = 2 ∨ k = 3) → KConnected 2 M → KConnected 2 F) ∧
    (k = 3 → Reduced M → Reduced F)

open Paper.S2.Greedy

def ThreeMoves : Prop :=
  ∀ {α : Type} [Fintype α] (M : Matroid α) (S : Set (Set α)),
    TriangleSums.IsVirtualSeparatorFamily M S → Reduced M →
    ∀ X, IsExactSeparation 3 M X → 4 ≤ rank M X → 4 ≤ rank M (M.E \ X) →
    let reach := Relation.ReflTransGen (Move S) (X,M.E \ X)
    (∃ p, reach p ∧ TriangleSums.Unsplit M S p.1) ∧
    ∀ p, reach p →
      p.2 = M.E \ p.1 ∧ IsExactSeparation 3 M p.1 ∧
      rank M p.1 = rank M X ∧ rank M p.2 = rank M (M.E \ X) ∧
      (TriangleSums.Unsplit M S p.1 ↔ ¬ ∃ q, Move S p q) ∧
      ∀ q, Move S p q → (remaining S q).ncard < (remaining S p).ncard

def Laws : Prop := Ranks ∧ Unsplitting ∧ ThreeMoves

def Witness : Prop := RankWitness

end Tree

end GroupOptimization.GeneralDeltaIP.Astra.Regular
