import GeneralDeltaChallenges.AstraDiskPolygon

/-! # Polygonal spokes and the closed disks they cut out (D.13) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set

def PTrace (A : Set Sphere) := ∃ S, S.Finite ∧ OnePoint.some '' carrier S = A

/-- An arc between consecutive marks, without fixing either orientation.
This also distinguishes the two different gaps with the same two endpoints. -/
def Gap (X C A : Set Sphere) :=
  A ⊆ C ∧ ∃ x ∈ X, ∃ y ∈ X, Arc x y A ∧ A ∩ X ⊆ {x,y}

def fence (X : Set Sphere) (Y : Sphere → Set Sphere) (A : Set Sphere) :=
  A ∪ ⋃ x ∈ A ∩ X, Y x

/-- G is indexed by actual boundary arcs. In particular the definition
works for any choice of cyclic numbering. -/
structure Fan (X C : Set Sphere) (c : Sphere) (U : Set Sphere) (Y : Sphere → Set Sphere)
    (G : Set Sphere → Set Sphere) : Prop where
  rim : C ⊆ closure U
  spoke : ∀ x ∈ C ∩ X, PTrace (Y x) ∧ Arc c x (Y x) ∧ Y x ⊆ closure U ∧ Y x ∩ C ⊆ {x}
  meet : ∀ x ∈ C ∩ X, ∀ y ∈ C ∩ X, x ≠ y → Y x ∩ Y y = {c}
  disk : ∀ A, Gap X C A → PTrace (fence X Y A) ∧ Jordan (fence X Y A) ∧
    DiskSide (fence X Y A) (G A) ∧ G A ⊆ U
  avoid : ∀ A, Gap X C A → ∀ x ∈ C ∩ X, Disjoint (G A) (Y x)
  apart : ∀ A B, Gap X C A → Gap X C B → A ≠ B → Disjoint (G A) (G B)
  cover : closure U = ⋃ A ∈ {A | Gap X C A}, closure (G A)

def Spokes : Prop :=
  ∀ C, PTrace C → Jordan C → ∀ U, Region Cᶜ U →
    ∀ X ⊆ C, X.Finite → X.Nontrivial →
    ∃ c : Plane, (c : Sphere) ∈ U ∧ ∃ Y G,
      Fan X C c U Y G ∧ ∀ x ∈ X, Y x \ {x} ⊆ U

end GroupOptimization.GeneralDeltaIP.Astra.Disk
