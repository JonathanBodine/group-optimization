import GeneralDeltaChallenges.AstraDiskRoomTiles
import GeneralDeltaChallenges.AstraDiskFaces

/-! # The two sides of a square in a drawn grid model (D.23) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set

variable {E V : Type} {m : ℕ}

structure Tile (m : ℕ) where
  x : ℕ
  y : ℕ
  size : ℕ
  width : 2 ≤ size
  left : 1 ≤ x
  right : x + size + 1 < m
  low : 1 ≤ y
  high : y + size + 1 < m

def Tile.band (s : Tile m) (r : ℕ) : Set (Squares m) :=
  {q | s.x ≤ q.1.val + r ∧ q.1.val ≤ s.x + s.size + r ∧
       s.y ≤ q.2.val + r ∧ q.2.val ≤ s.y + s.size + r}

def Tile.cells (s : Tile m) := s.band 0

def Tile.core (s : Tile m) : Set (Squares m) :=
  {q | s.x < q.1.val ∧ q.1.val < s.x + s.size ∧
       s.y < q.2.val ∧ q.2.val < s.y + s.size}

def Tile.border (s : Tile m) := s.cells \ s.core

def Tile.expands (s : Tile m) (r : ℕ) (d : Tile m) :=
  d.x + r = s.x ∧ d.y + r = s.y ∧ d.size = s.size + 2*r

def linked (i j : Squares m) := squareStep i j ∨ squareStep j i

/-- An edge representative per adjacent pair suffices. We may choose the
edges of the given model for these representatives. -/
structure NodePicture (H : Set E) (t : E → Set V) (p : V → Sphere) (J : V → V → Set Sphere) :
    Prop where
  inject : InjOn p (nodes H t)
  point : ∀ u ∈ nodes H t, ∃ x : Plane, (x : Sphere) = p u
  edge : ∀ u v, neighboring H t u v → Arc (p u) (p v) (J u v) ∧ PTrace (J u v)
  endOnly : ∀ u v, neighboring H t u v → ∀ w ∈ nodes H t, p w ∈ J u v → w = u ∨ w = v
  apart : ∀ u v, neighboring H t u v → ∀ w z, neighboring H t w z →
    ((J u v \ {p u,p v}) ∩ J w z).Nonempty → {u,v} = ({w,z} : Set V)

def nodeTrace (H : Set E) (t : E → Set V) (p : V → Sphere) (J : V → V → Set Sphere)
    (X : Set V) : Set Sphere :=
  p '' (X ∩ nodes H t) ∪ ⋃ u ∈ X, ⋃ v ∈ X, ⋃ (_ : neighboring H t u v), J u v

def branches (B : Squares m → Set V) (R : Set (Squares m)) := ⋃ i ∈ R, B i

def modelTrace (H : Set E) (t : E → Set V) (p : V → Sphere) (J : V → V → Set Sphere)
    (B : Squares m → Set V) (R : Set (Squares m)) := nodeTrace H t p J (branches B R)

structure BranchGrid (H : Set E) (t : E → Set V) (B : Squares m → Set V) : Prop where
  live : ∀ i, B i ⊆ nodes H t
  non : ∀ i, (B i).Nonempty
  dis : Pairwise (fun i j ↦ Disjoint (B i) (B j))
  tied : ∀ i, nodeConnected H t (B i)
  link : ∀ i j, linked i j → ∃ u ∈ B i, ∃ v ∈ B j, neighboring H t u v

/-- The square cycle Q is specified by its drawn simple closed curve.
It follows one connected path (possibly one vertex) in each boundary
tree and links between consecutive boundary indices. An edge is used
whole or only at its ends. -/
structure SquareLoop (H : Set E) (t : E → Set V) (p : V → Sphere) (J : V → V → Set Sphere)
    (B : Squares m → Set V) (s : Tile m) (Q : Set Sphere) : Prop where
  simple : Jordan Q
  cover : Q ⊆ modelTrace H t p J B s.border
  pieces : ∀ i ∈ s.border, IsConnected (Q ∩ nodeTrace H t p J (B i))
  edges : ∀ u v, neighboring H t u v → (Q ∩ (J u v \ {p u,p v})).Nonempty →
    J u v ⊆ Q ∧ ∀ i j, u ∈ B i → v ∈ B j → i = j ∨ linked i j

def PathToLoop (H : Set E) (t : E → Set V) (p : V → Sphere) (J : V → V → Set Sphere)
    (Q U : Set Sphere) (x : V) :=
  ∃ y, p y ∈ Q ∧ Relation.ReflTransGen
    (fun u v ↦ neighboring H t u v ∧ J u v ⊆ closure U) x y

def SquareCycles : Prop :=
  ∀ {E V : Type} [Finite V] {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V},
    Divides a b H C t → ∀ {p : V → Sphere} {J : V → V → Set Sphere},
    NodePicture H t p J → ∀ {m : ℕ} {B : Squares m → Set V}, BranchGrid H t B →
    ∀ Q : Tile m → Set Sphere, (∀ s, SquareLoop H t p J B s (Q s)) →
    ∃ U : Tile m → Set Sphere, ∀ s,
      DiskSide (Q s) (U s) ∧
      modelTrace H t p J B s.core ⊆ U s ∧
      modelTrace H t p J B s.cellsᶜ ⊆ (closure (U s))ᶜ ∧
      (∀ d, d.cells ⊆ s.core → closure (U d) ⊆ U s) ∧
      (∀ d, Disjoint d.cells s.cells → Disjoint (closure (U d)) (closure (U s))) ∧
      (∀ A ∈ t '' H, p '' A ⊆ closure (U s) ∨ Disjoint (p '' A) (U s)) ∧
      (∀ x ∈ nodes H t, p x ∈ closure (U s) → PathToLoop H t p J (Q s) (U s) x) ∧
      ∀ d, s.expands 2 d →
        (∀ x y z, p x ∈ closure (U s) → p y ∉ closure (U d) →
          closeNodes H t x z → ¬ closeNodes H t z y) ∧
        (∀ N M, p '' N ⊆ closure (U s) → p '' M ⊆ (closure (U d))ᶜ →
          Disjoint (WallGraph.vertices a b (hullEdges H t N))
            (WallGraph.vertices a b (hullEdges H t M))) ∧
        (∀ i ∉ d.cells, p '' B i ⊆ (closure (U d))ᶜ) ∧
        (∀ d', Disjoint d'.cells d.cells → closure (U d') ⊆ (closure (U d))ᶜ) ∧
        (∀ d', s.band 3 ⊆ d'.cells → Q d' ⊆ (closure (U d))ᶜ)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
