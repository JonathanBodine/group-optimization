import GeneralDeltaChallenges.AstraDiskFaces
import GeneralDeltaChallenges.Paper3Sparse

/-! # Connected sets with marked clusters (8.3) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Grid

namespace Clusters

/-- A cluster has two group numbers, starting at zero. -/
abbrev GroupPair (c : ℕ) := Fin c × Fin c
abbrev Marking (c v e : ℕ) := Fin v ⊕ Fin e → Option (GroupPair c)

variable {n c v e : ℕ}

def coord (axis : Bool) (p : Vertex n) := if axis then p.2.val else p.1.val
def group (axis : Bool) (p : GroupPair c) := if axis then p.2.val else p.1.val

/-- Any grouping with the requisite gaps works. Inside a group even the
upper bound on consecutive gaps is unnecessary. -/
def Grouped (k : ℕ) (X : Set (Vertex n)) (g : Vertex n → GroupPair c) :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ axis, group axis (g p) < group axis (g q) →
    coord axis p + k < coord axis q

/-- No site has two assignments. Missing values correspond to unmarked
vertices or edges, groups outside the image are forbidden. -/
def Unique (M : Marking c v e) :=
  ∀ x y i, M x = some i → M y = some i → x = y

/-- The first bit selects an axis. The second bit tells whether the
initial vertex is on the low end of this axis. -/
abbrev Directions (e : ℕ) := Fin e → Bool × Bool

def side (d : Directions e) (cut : Fin e → ℕ) (j : Fin e) (p : Vertex n) :=
  coord (d j).1 p ≤ cut j ↔ (d j).2 = true

def prescribed (a b : Fin e → Fin v) (M : Marking c v e) (d : Directions e)
    (cut : Fin e → ℕ) (g : Vertex n → GroupPair c) (p : Vertex n) (u : Fin v) :=
  M (.inl u) = some (g p) ∨
  ∃ j, M (.inr j) = some (g p) ∧
    ((side d cut j p ∧ u = a j) ∨ (¬side d cut j p ∧ u = b j))

def PlaneGraph (a b : Fin e → Fin v) :=
  ∃ (p : Fin v → Plane) (J : Fin e → Set Plane), Injective p ∧
    Drawing (p ∘ a) (p ∘ b) J (range p)

end Clusters

open Clusters

/-- The same constant suffices for gaps and depth. Vertices, edges and
the two group index sets are bounded separately. Edge clusters may even
have more than two points, provided an axis cut separates the two labels. -/
def MarkedClusters : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ k : ℕ, 4 ≤ k ∧
    ∀ n : ℕ, 2*k ≤ n → ∀ X : Set (Vertex n), (∀ p ∈ X, Paper.S3.Sparse.deep k p) →
    ∀ g : Vertex n → GroupPair c, Grouped k X g →
    ∀ v e, v ≤ c → e ≤ c → ∀ a b : Fin e → Fin v, PlaneGraph a b →
    ∀ M : Marking c v e, Unique M → ∀ (d : Directions e) (cut : Fin e → ℕ),
    ∃ A : Fin v → Set (Vertex n),
      BoxGrid.Separate A ∧
      (∀ i, (A i).Nonempty ∧ BoxGrid.Tied Interior.left Interior.right (A i)) ∧
      (∀ j, BoxGrid.Bridge Interior.left Interior.right (A (a j)) (A (b j))) ∧
      ∀ p ∈ X, ∀ u, p ∈ A u ↔ prescribed a b M d cut g p u

end GroupOptimization.GeneralDeltaIP.Astra.Disk
