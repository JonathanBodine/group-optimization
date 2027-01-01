import GeneralDeltaChallenges.AstraDiskFaces
import GeneralDeltaChallenges.AstraDiskBoundaries

/-! # Annular embeddings of multigraphs on the sphere -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V I B : Type} {n m k : ℕ} {a b : E → V}
    {v : V → Plane} {p : I → V} {t : I → B} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {A : Set Plane}
    {U W C : Set Sphere} {x : Fin (n+1) → Plane}

/-- Each edge has a private subdivision point so even a loop is
represented by two polygonal arcs. Include every isolated vertex. -/
structure Picture (a b : E → V) (v : V → Plane) (u : E → Plane)
    (J : E × Bool → Set Plane) : Prop where
  vertex : Injective v
  point : Injective u
  fresh : Disjoint (range v) (range u)
  sketch : Drawing (firstEnd (v ∘ a) (v ∘ b)) (u ∘ Prod.fst) J (range v ∪ range u)

def ink (v : V → Plane) (u : E → Plane) (J : E × Bool → Set Plane) :=
  drawn J (range v ∪ range u)

def rimPoint (x : Fin (n+1) → Plane) (i : Fin (n+1)) : Sphere := x i

/-- A cyclic indexing by boundary gaps. The two gaps with the same
endpoint pair are distinguished when there are only two contacts.
There is no order test at a singleton. -/
structure Contacts (U : Set Sphere) (x : Fin (n+1) → Plane) : Prop where
  polygon : PTrace (frontier U)
  circle : Jordan (frontier U)
  side : Region (frontier U)ᶜ U
  inj : Injective x
  onRim : ∀ i, rimPoint x i ∈ frontier U
  order : 0 < n → ∃ K : Fin (n+1) → Set Sphere,
    (∀ i, K i ⊆ frontier U ∧ Arc (rimPoint x i) (rimPoint x (finRotate _ i)) (K i) ∧
      K i ∩ range (rimPoint x) ⊆ {rimPoint x i,rimPoint x (finRotate _ i)}) ∧
    ∀ D, Gap (range (rimPoint x)) (frontier U) D → ∃ i, K i = D

structure Belt (a b : E → V) (v : V → Plane) (u : E → Plane)
    (J : E × Bool → Set Plane) (U W : Set Sphere)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) : Prop extends Picture a b v u J where
  outer : Contacts U (v ∘ p)
  inner : Contacts W (v ∘ y)
  apart : Disjoint (closure U) (closure W)
  enclosed : Disjoint (OnePoint.some '' ink v u J) (U ∪ W)

/-- In a cycle only edges with both ends on it are used. It suffices
to have a connected set of vertices and a separating Jordan trace in
the union of its edges. -/
def traceOn (a b : E → V) (v : V → Plane) (J : E × Bool → Set Plane) (R : Set V) :=
  OnePoint.some '' (v '' R ∪ ⋃ e ∈ {e | a e ∈ R ∧ b e ∈ R}, J (e,false) ∪ J (e,true))

structure Separators (a b : E → V) (v : V → Plane) (J : E × Bool → Set Plane)
    (U W : Set Sphere) (R : Fin k → Set V) : Prop where
  apart : Pairwise (fun i j ↦ Disjoint (R i) (R j))
  tied : ∀ i, Traversal.whole a b (R i)
  layers : ∀ i, ∃ C D L : Set Sphere, Jordan C ∧ Splits Cᶜ D L ∧
    C ⊆ traceOn a b v J (R i) ∧ OnePoint.some '' (v '' R i) ⊆ C ∧
    closure U ⊆ D ∧ closure W ⊆ L ∧
    (∀ j < i, OnePoint.some '' (v '' R j) ⊆ D) ∧
    (∀ j > i, OnePoint.some '' (v '' R j) ⊆ L)

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
