import GeneralDeltaChallenges.FlapsExtend
import GeneralDeltaChallenges.SceneryDivide

/-! # Replacing flaps of a graph without changing the exterior readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

structure Installed (G : Scene E V) (S : Set E) (D : Pieces S C V)
    (A : C → Set V) : Prop where
  edges : S ⊆ G.graph
  first : D.a = G.a ∘ Subtype.val
  last : D.b = G.b ∘ Subtype.val
  ends : ∀ e, D.a e ∈ D.nodes (D.tag e) ∪ A (D.tag e) ∧
              D.b e ∈ D.nodes (D.tag e) ∪ A (D.tag e)
  apart : Pairwise (fun i j ↦ Disjoint (A i) (A j))
  nodes : ∀ i j, Disjoint (A i) (D.nodes j)
  rim : ∀ i, Disjoint (A i) G.rim
  extra : ∀ i, Disjoint (A i) (vertices G.a G.b (G.graph \ S))

def rewritten (G : Scene E V) (S : Set E) (l r : M → V) (x : Bits V) (z : Bits E) :
    Bits (Out S M) :=
  Sum.elim (Clique.cuts l r x) (wave G G.graph x z ∘ Subtype.val)

structure Replaced (G : Scene E V) (S : Set E) (l r : M → V)
    (F : Scene (Out S M) V) : Prop where
  first : F.a = Sum.elim l (G.a ∘ Subtype.val)
  last : F.b = Sum.elim r (G.b ∘ Subtype.val)
  rim : F.rim = G.rim
  graph : F.graph = Set.range Sum.inl ∪ Sum.inr '' (Subtype.val ⁻¹' G.graph)
  reads : ∀ y, y ∈ total F ↔ ∃ x z, z ∈ G.hidden ∧ rewritten G S l r x z = y

def Realize : Prop :=
  ∀ {E V M : Type} (G : Scene E V) (S : Set E) (l r : M → V),
    ∃ F, Replaced G S l r F

def Reconcile : Prop :=
  ∀ {E C V M : Type} (G : Scene E V) (S : Set E) (D : Pieces S C V)
    (A : C → Set V) (s : M → C) (l r : M → V), Installed G S D A →
    Complete D.nodes s l r → ∀ (x : Bits V) (h : C → Bits V),
    projected s l r h = Clique.cuts l r x →
    ∃ p : Bits V, (∀ c, ∀ v ∈ A c ∪ D.nodes c,
      p v = h c v + h c (D.root c) + x (D.root c)) ∧
      ∀ v, (∀ c, v ∉ A c) → p v = x v

def Match : Prop :=
  ∀ {E C V M : Type} (G : Scene E V) (S : Set E) (D : Pieces S C V)
    (A : C → Set V) (s : M → C) (l r : M → V) (F : Scene (Out S M) V),
    Installed G S D A → Complete D.nodes s l r → Replaced G S l r F →
    (∀ x, x ∈ total G ↔ ∃ y ∈ total F, Correspond S D s l r x y) ∧
    (∀ y ∈ total F, ∃ x, Correspond S D s l r x y)

def Compress : Prop :=
  ∀ {E C V M : Type} [Fintype E] [Fintype C] [Fintype V] [Nontrivial V]
    (G : Scene E V) (S : Set E) (D : Pieces S C V)
    (A : C → Set V) (s : M → C) (l r : M → V),
    Installed G S D A → Joined D → Complete D.nodes s l r →
    ∃ F, Replaced G S l r F ∧ Compression (total G) (total F)

end GroupOptimization.GeneralDeltaIP.Flaps
