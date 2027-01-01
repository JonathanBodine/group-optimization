import GeneralDeltaChallenges.AstraDiskAnnular

/-! # Polygonal form of the deep disk of Definition 8.15 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {H : Set E} {v : V → Plane} {u : H → Plane} {J : H × Bool → Set Plane}
    {U D W : Set Sphere} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {e : Fin (n+1) → H} {X : Set V}

def strand {I : Type} (J : I × Bool → Set Plane) (i : I) := J (i,false) ∪ J (i,true)

def circleSet {I : Type} (J : I × Bool → Set Plane) (e : Fin (n+1) → I) :=
  ⋃ i ∈ range e, strand J i

def inShade {H : Set E} (J : H × Bool → Set Plane) (D : Set Sphere) :=
  Subtype.val '' {i | OnePoint.some '' strand J i ⊆ closure D}

def room (v : V → Plane) (D : Set Sphere) := {x | (v x : Sphere) ∈ D}

/-- D is the component facing away from the exterior cap U. -/
structure Round (a b : E → V) (H : Set E) (J : H × Bool → Set Plane)
    (U D : Set Sphere) (y : Fin (n+1) → V) (e : Fin (n+1) → H) : Prop where
  row : Carve.Loop a b H y (Subtype.val ∘ e)
  circle : Jordan (OnePoint.some '' circleSet J e)
  sides : ∃ W, Splits (OnePoint.some '' circleSet J e)ᶜ D W ∧ closure U ⊆ W

/-- The drawing may have a rim with gaps containing no edges. -/
structure BorderMap (a b : E → V) (H : Set E) (v : V → Plane) (u : H → Plane)
    (J : H × Bool → Set Plane) (U : Set Sphere) (p : Fin (m+1) → V) : Prop where
  pic : Picture (a ∘ Subtype.val) (b ∘ Subtype.val) v u J
  rim : Contacts U (v ∘ p)
  free : Disjoint (OnePoint.some '' ink v u J) U

/-- Count from the outside, so the innermost input cycle has index n+1. -/
def Rooms (a b : E → V) (H : Set E) (J : H × Bool → Set Plane)
    (U : Set Sphere) (D : ℕ → Set Sphere) (R : ℕ → Set V) (n : ℕ) :=
  (∀ i, 0 < i → i ≤ n+1 → ∃ (k : ℕ) (y : Fin (k+1) → V) (e : Fin (k+1) → H),
    Set.range y = R i ∧ Round a b H J U (D i) y e) ∧
  (∀ i, 0 < i → i ≤ n → closure (D (i+1)) ⊆ D i)

def EmbeddedDeep {E : Type} (n : ℕ) (W : Relations.Space E) (S : Set E) :=
  ∃ (V : Type) (_ : Fintype V) (m : ℕ) (G : Scenery.Scene E V) (p : Fin (m+1) → V)
    (v : V → Plane) (u : G.graph → Plane) (J : G.graph × Bool → Set Plane)
    (U : Set Sphere) (D : ℕ → Set Sphere) (R : ℕ → Set V),
    W = Scenery.total G ∧ G.rim ⊆ range p ∧ WallGraph.Tied G.a G.b G.graph univ ∧
    BorderMap G.a G.b G.graph v u J U p ∧ Rooms G.a G.b G.graph J U D R n ∧
    S = inShade J (D (n+1))

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
