import GeneralDeltaChallenges.AstraDiskPolygon

/-! # Local radii, sectors, and faces of plane graphs (D.10) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

def unitDir (u : Plane) := ‖u‖⁻¹ • u

def directions (A : Set Plane) (x : Plane) := {d | ‖d‖ = 1 ∧
  ∃ r : ℝ, 0 < r ∧ seg x (x + r • d) ⊆ A}

def pieceDirections (S : Set (Plane × Plane)) (x : Plane) :=
  {d | ∃ e ∈ S, x ∈ seg e.1 e.2 ∧
    ((e.1 ≠ x ∧ d = unitDir (e.1 - x)) ∨ (e.2 ≠ x ∧ d = unitDir (e.2 - x)))}

def orient (u v : Plane) := u 0 * v 1 - u 1 * v 0

def ccw (u v : Plane) := {p | (0 < orient u p ∧ 0 < orient p v) ∨
  (0 < orient p v ∧ 0 < orient v u) ∨ (0 < orient v u ∧ 0 < orient u p)}

def consecutive (D : Set Plane) (d w : Plane) :=
  d ∈ D ∧ w ∈ D ∧ d ≠ w ∧ ∀ v ∈ D, v ∉ ccw d w

def wedge (x d w : Plane) (r : ℝ) := {y | y - x ∈ ccw d w} ∩ ball x r

def radial (A : Set Plane) (x : Plane) (r : ℝ) :=
  0 < r ∧ ∀ y, dist y x ≤ r →
    (y ∈ A ↔ (y = x ∧ x ∈ A) ∨ unitDir (y - x) ∈ directions A x)

/-- Subsingleton directions include one slit, isolated points of graphs
and the empty configuration away from the drawing. -/
def sector (A : Set Plane) (x : Plane) (r : ℝ) (W : Set Plane) :=
  ((directions A x).Subsingleton ∧ W = ball x r \ A) ∨
  ∃ d w, consecutive (directions A x) d w ∧ W = wedge x d w r

def sectorData (A : Set Plane) (x : Plane) (r : ℝ) :=
  {W | sector A x r W}.Finite ∧
  (∀ W, sector A x r W → IsOpen W ∧ IsConnected W ∧ W ⊆ ball x r \ A) ∧
  (∀ W Z, sector A x r W → sector A x r Z → W ≠ Z → Disjoint W Z) ∧
  ∀ p ∈ ball x r \ A, ∃ W, sector A x r W ∧ p ∈ W

def SmallSectors : Prop :=
  ∀ S : Set (Plane × Plane), S.Finite → ∀ x,
    directions (carrier S) x = pieceDirections S x ∧
    (directions (carrier S) x).Finite ∧
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      radial (carrier S) x r ∧
      closedBall x r ∩ carrier S =
        ({x} ∩ carrier S) ∪ ⋃ d ∈ directions (carrier S) x, seg x (x + r • d) ∧
      sectorData (carrier S) x r

def twoDirections (A : Set Plane) (x : Plane) :=
  ∃ d w : Plane, d ≠ w ∧ directions A x = {d,w}

def JordanSectors : Prop :=
  ∀ S : Set (Plane × Plane), S.Finite → Jordan (OnePoint.some '' carrier S) →
    ∀ x ∈ carrier S, twoDirections (carrier S) x ∧
      ∀ r, radial (carrier S) x r →
        ∀ U V, Splits (OnePoint.some '' carrier S)ᶜ U V →
        ∃ d w, d ≠ w ∧ directions (carrier S) x = {d,w} ∧
          OnePoint.some '' wedge x d w r ⊆ U ∧ OnePoint.some '' wedge x w d r ⊆ V

/-- The plane part of a face is its connected component in the complement.
Repeated occurrences of the same face are allowed. -/
def faceAt (A : Set Plane) (p : Plane) := connectedComponentIn Aᶜ p

def sides (A : Set Plane) (x : Plane) :=
  {F | (∃ p ∈ Aᶜ, F = faceAt A p) ∧ x ∈ closure F}

/-- Applied along the open edge including bends. At non-bends the two
directions are antipodal, so the wedges are the two open half-disks. -/
def EdgeSides : Prop :=
  ∀ S : Set (Plane × Plane), S.Finite →
    let G := carrier S
    (∀ x r d w, radial G x r → d ≠ w → directions G x = {d,w} →
      ∃ F H, sides G x = {F,H} ∧ wedge x d w r ⊆ F ∧ wedge x w d r ⊆ H) ∧
    (∀ P, IsPreconnected P → (∀ x ∈ P, twoDirections G x) →
      ∀ x ∈ P, ∀ y ∈ P, sides G x = sides G y)

/-- Sectors next to a radius are specified by their closure meeting a
point on the open radius. The characterization holds at every such point. -/
def VertexSectors : Prop :=
  ∀ S : Set (Plane × Plane), S.Finite →
    let G := carrier S
    ∀ x r, radial G x r →
    (∀ W, sector G x r W → ∃ F ∈ sides G x, W ⊆ F) ∧
    ∀ d ∈ directions G x, ∀ t : ℝ, 0 < t → t < r →
      let y := x + t • d
      ∀ F, F ∈ sides G y ↔ ∃ W, sector G x r W ∧ y ∈ closure W ∧ ∃ p ∈ W, F = faceAt G p

def LocalGeometry : Prop := SmallSectors ∧ JordanSectors ∧ EdgeSides ∧ VertexSectors

end GroupOptimization.GeneralDeltaIP.Astra.Disk
