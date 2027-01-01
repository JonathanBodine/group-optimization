import GeneralDeltaChallenges.AstraDiskRooms
import GeneralDeltaChallenges.Paper3WallPlacement

/-! # Closed disks with an actual rim cycle and a nested stack of drawn cycles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Rings

variable {E I V : Type} {m : ℕ}

def present (a b : I → V) := range a ∪ range b

/-- All incident vertices are drawn. Unused ambient indices do not
denote vertices of the graph. The two arms of each edge in Picture are
polygonal and meet at its private subdivision point. -/
structure Sheet (a b : I → V) (p : Fin (m+1) → V) (r : Fin (m+1) → I)
    (v : V → Plane) (u : I → Plane) (J : I × Bool → Set Plane) (U : Set Sphere) : Prop where
  picture : Picture (V := present a b) (fun i ↦ ⟨a i,.inl (mem_range_self _)⟩)
    (fun i ↦ ⟨b i,.inr (mem_range_self _)⟩) (v ∘ Subtype.val) u J
  rim : Carve.Loop a b univ p r
  order : Contacts U (v ∘ p)
  boundary : frontier U = OnePoint.some '' circleSet J r
  free : ∀ i, Disjoint (OnePoint.some '' strand J i) U

def CircleInside (a b : I → V) (p : Fin (m+1) → V) (J : I × Bool → Set Plane)
    (U D : Set Sphere) :=
  ∃ (k : ℕ) (y : Fin (k+1) → V) (e : Fin (k+1) → I),
    0 < k ∧ Carve.Loop a b univ y e ∧ Disjoint (range p) (range y) ∧
    Jordan (OnePoint.some '' circleSet J e) ∧
    ∃ W, Splits (OnePoint.some '' circleSet J e)ᶜ D W ∧ closure U ⊆ W

/-- j identifies the drawn edges with the physical graph labels.
Counting from the rim, cycle n+1 is the input. The inside test uses
containment of the entire drawn edge, including both ends. -/
def DrawnDisk (n : ℕ) (T : Space E) (S : Set E) :=
  ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (G : Scenery.Scene E V)
    (j : I → E) (a b : I → V) (m : ℕ) (p : Fin (m+1) → V) (r : Fin (m+1) → I)
    (v : V → Plane) (u : I → Plane) (J : I × Bool → Set Plane)
    (U : Set Sphere) (D : ℕ → Set Sphere),
    T = Scenery.total G ∧ G.rim = range p ∧ Injective j ∧ range j = G.graph ∧
    (∀ i, Interior.join G.a G.b (j i) (a i) (b i)) ∧
    WallGraph.Tied a b univ (present a b) ∧ Sheet a b p r v u J U ∧
    (∀ i, 0 < i → i ≤ n+1 → CircleInside a b p J U (D i)) ∧
    (∀ i, 0 < i → i ≤ n → closure (D (i+1)) ⊆ D i) ∧
    S = j '' {i | OnePoint.some '' strand J i ⊆ closure (D (n+1))}

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
