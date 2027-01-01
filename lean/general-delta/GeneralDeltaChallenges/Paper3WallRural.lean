import GeneralDeltaChallenges.Paper3WallPacking
import GeneralDeltaChallenges.FacesStitch

/-!
# Lemma 3.20(3) — a rural division of a flat compass

Vertex sets carrying connected subgraphs represent paths. The embedding
certificate is a combinatorial disk (dual incidence including the ordered
rim gaps). We permit surplus edges in the witnessing disk, as deleting
those edges restricts its drawing to the required incidence graph.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open WallGraph

namespace Flap

variable {E V : Type}

abbrev Link (V : Type) := (V × V) ⊕ (Set V × V)
abbrev Node (V : Type) := V ⊕ Set V

def src : Link V → Node V :=
  Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)

def dst : Link V → Node V :=
  Sum.elim (Sum.inl ∘ Prod.snd) (Sum.inl ∘ Prod.snd)

def Disk [Fintype V] (p : Fin 4 → V) (B : Set (Set V)) : Prop :=
  ∃ H : Set (Link V), (∀ S ∈ B, ∀ v ∈ S, Sum.inr (S,v) ∈ H) ∧
    Faces.Disk src dst H (Sum.inl ∘ p)

def boundary (a b : E → V) (H : Set E) (K : Set V) (L : Set E) :=
  vertices a b L ∩ (K ∪ vertices a b (H \ L))

def Internal (a b : E → V) (L : Set E) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ T, Disjoint T S ∧ Tied a b L (insert x (insert y T))

def Linked (a b : E → V) (H : Set E) (S K : Set V) : Prop :=
  ∃ P : S → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    ∀ i, Tied a b H (P i) ∧ i.val ∈ P i ∧ (P i ∩ K).Nonempty

/-- Assigning each edge its flap label gives an edge-disjoint cover.
We group flaps with identical boundary, so each label is its boundary.
Vertices of a flap are the vertices incident with its edges. -/
def Division [Fintype V] (a b : E → V) (H : Set E) (p : Fin 4 → V) : Prop :=
  ∃ tag : E → Set V,
    Disk p (tag '' H) ∧
    (∀ S ∈ tag '' H, let L := H ∩ tag ⁻¹' {S}
      boundary a b H (Set.range p) L = S ∧ S.ncard ≤ 3 ∧
      Linked a b H S (Set.range p) ∧ Internal a b L S) ∧
    ∀ S T, S ≠ T → vertices a b (H ∩ tag ⁻¹' {S}) ∩ vertices a b (H ∩ tag ⁻¹' {T}) ⊆ S ∩ T

end Flap

def RuralDivision : Prop :=
  ∀ h : ℕ, 2 ≤ h → Even h → ∀ {E V : Type} [Fintype E] [Fintype V]
    (a b : E → V) (W : Drawing a b Set.univ (h+1)), ¬ Cross W (yard W ∅) →
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, endPoint W i (p i)) ∧
      Flap.Division a b (insideEdges a b (yard W ∅)) p

/-- All three conclusions of Lemma 3.20. -/
def FlatDividingWalls : Prop := VertexWall ∧ FlatPacking ∧ RuralDivision

end GroupOptimization.GeneralDeltaIP.Paper.S3
