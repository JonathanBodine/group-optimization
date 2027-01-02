module

public import Challenges.DeltaModularIP.BinaryStructure

/-!
# Polygonal drawings on the sphere and faces
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.PlaneWall

open Module Function
open scoped Classical

variable {V E X : Type}

/-- Section 8.4. The two ends of an edge are indexed by false and true, even for a loop. -/
abbrev Graph (V E : Type) := E → Bool → V

/-- Section 8.4. The sphere, including the point at infinity. -/
abbrev Sphere := OnePoint ℂ

/-- Section 8.4. View a subset of the plane as a subset of the sphere. -/
def liftPlane (C : Set ℂ) : Set Sphere := (fun z : ℂ ↦ (z : Sphere)) '' C

/-- Section 8.4. A side of a curve, or a face of a drawn graph, is a component
of its complement in the sphere. -/
def Side (C : Set ℂ) (O : Set Sphere) : Prop :=
  ∃ z ∈ (liftPlane C)ᶜ, O = connectedComponentIn (liftPlane C)ᶜ z

/-- Section D.6. A segment is specified by its two ends. -/
abbrev Segment := ℂ × ℂ

/-- Section D.6. The closed segment between the given ends. -/
def linePart (s : Segment) := segment ℝ s.1 s.2

/-- Section D.6. The endpoint pairs may include (x,x), representing a singleton obstacle.
Lemma D.10 requires distinct ends where it uses rays. In Lemma D.11(2) a path in general
position avoids all obstacle endpoints and hence also avoids singleton obstacles. -/
abbrev PolygonalSet := Finset Segment

/-- Section D.6. The union of the specified segments. -/
def locus (Ξ : PolygonalSet) : Set ℂ := ⋃ s ∈ Ξ, linePart s

/-- Section D.6. A polygonal path uses bends `w 0` through `w n`. Consecutive bends
may coincide, in which case the segment between them is a singleton. -/
structure PolygonalPath where
  n : ℕ
  w : ℕ → ℂ

/-- Section D.6. The ith segment, starting with i = 0. -/
def PolygonalPath.step (P : PolygonalPath) (i : ℕ) : Segment := (P.w i, P.w (i+1))

/-- Section D.6. A repeated bend contributes a singleton segment. As an obstacle this
point must be avoided just like every other endpoint in Lemma D.11(2). -/
def PolygonalPath.parts (P : PolygonalPath) := (Finset.range P.n).image P.step

/-- Section D.6. The bends of a path include both ends. -/
def PolygonalPath.bends (P : PolygonalPath) : Set ℂ := P.w '' Set.Iic P.n

/-- Section 8.4. Only consecutive segments meet, in their common end. The first
and last segments are also consecutive in a closed curve. -/
def PolygonalPath.Simple (P : PolygonalPath) (closed : Prop) : Prop :=
  (∀ i < P.n, P.w i ≠ P.w (i+1)) ∧
  ∀ i j, i < j → j < P.n →
    linePart (P.step i) ∩ linePart (P.step j) ⊆
      {z | (j = i+1 ∧ z = P.w j) ∨ (closed ∧ i = 0 ∧ j+1 = P.n ∧ z = P.w 0)}

/-- Section 8.4. A polygonal arc with specified ends. -/
def PolygonalPath.Arc (P : PolygonalPath) (x y : ℂ) : Prop :=
  1 ≤ P.n ∧ P.w 0 = x ∧ P.w P.n = y ∧ x ≠ y ∧ P.Simple False

/-- Section 8.4. A polygonal closed curve has at least three segments. -/
def PolygonalPath.Curve (P : PolygonalPath) : Prop :=
  3 ≤ P.n ∧ P.w P.n = P.w 0 ∧ P.Simple True

/-- Section 8.4. A polygonal closed disk is the closure of either side of
a polygonal closed curve. It can contain infinity. -/
def PolygonalDisk (D : Set Sphere) : Prop :=
  ∃ (P : PolygonalPath) (O : Set Sphere), P.Curve ∧ Side (locus P.parts) O ∧ D = closure O

/-- Lemma D.10. Distinct segments meet at most in a common end. -/
def CommonEnds (Ξ : PolygonalSet) : Prop :=
  ∀ s ∈ Ξ, ∀ t ∈ Ξ, s ≠ t → Disjoint (linePart s) (linePart t) ∨
    ∃ z ∈ ({s.1, s.2} ∩ {t.1, t.2} : Set ℂ), linePart s ∩ linePart t = {z}

/-- Lemma D.10. At p a segment supplies a radius towards each of its ends
other than p. The segment is kept in the index to distinguish incidences. -/
def radiusEnds (Ξ : PolygonalSet) (p : ℂ) : Set (Segment × ℂ) :=
  {a | a.1 ∈ Ξ ∧ p ∈ linePart a.1 ∧ a.2 ∈ ({a.1.1,a.1.2} : Set ℂ) ∧ a.2 ≠ p}

/-- Lemma D.10. The unit direction from p to q. -/
def direction (p q : ℂ) := (q - p) / ‖q - p‖

/-- Lemma D.10. Directions of the radii supplied by the segments through p. -/
def directions (Ξ : PolygonalSet) (p : ℂ) : Set ℂ :=
  (fun a ↦ direction p a.2) '' radiusEnds Ξ p

/-- Lemma D.10. Unit direction at angle t in radians. -/
def ray (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- Lemma D.10. A consecutive pair in cyclic angular order. One radius
bounds a sector of angle 2π. -/
def Consecutive (R : Set ℂ) (a b : ℝ) : Prop :=
  a < b ∧ b ≤ a + 2 * Real.pi ∧ ray a ∈ R ∧ ray b ∈ R ∧
    ∀ t ∈ Set.Ioo a b, ray t ∉ R

/-- Lemma D.10. An open sector swept out between two angles. -/
def sector (p : ℂ) (r a b : ℝ) : Set ℂ :=
  {z | ∃ t ∈ Set.Ioo a b, ∃ s ∈ Set.Ioo 0 r, z = p + s • ray t}

/-- Lemma D.10. With no radii there is just the open disk. -/
def sectors (p : ℂ) (r : ℝ) (R : Set ℂ) : Set (Set ℂ) :=
  if R = ∅ then {Metric.ball p r}
  else {S | ∃ a b, Consecutive R a b ∧ S = sector p r a b}

/-- Lemma D.10(1). The closed disk meets the set in the radii. The open
complement consists of the connected sectors. -/
def Radial (Ξ : PolygonalSet) (p : ℂ) (r : ℝ) : Prop :=
  let R := directions Ξ p
  Set.InjOn (fun a ↦ direction p a.2) (radiusEnds Ξ p) ∧
  (∀ s ∈ Ξ, p ∈ openSegment ℝ s.1 s.2 → direction p s.1 = -direction p s.2) ∧
  Metric.closedBall p r ∩ locus Ξ = (⋃ u ∈ R, segment ℝ p (p + r • u)) ∧
  Metric.ball p r \ locus Ξ = ⋃₀ sectors p r R ∧
  ∀ S ∈ sectors p r R, IsConnected S

/-- Lemma D.10(2). The two sectors at a point of the curve lie in different sides. -/
def TwoSides (Ξ : PolygonalSet) (p : ℂ) (r : ℝ) : Prop :=
  (directions Ξ p).ncard = 2 ∧
  ∃ S T O U, sectors p r (directions Ξ p) = {S,T} ∧ S ≠ T ∧
    Side (locus Ξ) O ∧ Side (locus Ξ) U ∧ O ≠ U ∧ liftPlane S ⊆ O ∧ liftPlane T ⊆ U

/-- Section 8.4. Distinct vertices, no edge through a third vertex, and
edges meeting only at common ends. -/
def Incidences (G : Graph V E) (v : V → X) (C : E → Set X) : Prop :=
  Injective v ∧ (∀ e u, v u ∈ C e ↔ u ∈ Set.range (G e)) ∧
    ∀ e f, e ≠ f → C e ∩ C f ⊆ v '' (Set.range (G e) ∩ Set.range (G f))

/-- Section 8.4. A polygonal drawing. A loop is based at its vertex. -/
def Drawing (G : Graph V E) (v : V → ℂ) (P : E → PolygonalPath) : Prop :=
  Incidences G v (fun e ↦ locus (P e).parts) ∧
    ∀ e, (P e).w 0 = v (G e false) ∧ (P e).w (P e).n = v (G e true) ∧
      if G e false = G e true then (P e).Curve
      else (P e).Arc (v (G e false)) (v (G e true))

/-- Lemma D.10. The polygonal set of all edge segments. -/
def drawingParts [Fintype E] (P : E → PolygonalPath) : PolygonalSet :=
  Finset.univ.biUnion fun e ↦ (P e).parts

/-- Lemma D.10. The faces of the drawing also exclude isolated vertices. -/
def Face [Fintype E] (v : V → ℂ) (P : E → PolygonalPath) :=
  Side (locus (drawingParts P) ∪ Set.range v)

end GroupOptimization.DeltaModularIP.PlaneWall

namespace GroupOptimization.DeltaModularIP.BinaryCharts

open PlaneWall (PolygonalPath Sphere)

/-- Lemma D.10(3). Test a side at the midpoint of the first segment, approaching
along either normal. The two signs select the two open half-disks and can give
the same face. -/
def SideOnFace (P : PolygonalPath) (side : Bool) (f : Set Sphere) : Prop :=
  let p := (P.w 0 + P.w 1) / 2
  let d := Complex.I * (P.w 1 - P.w 0)
  ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r, OnePoint.some (p + t • (if side then d else -d)) ∈ f

end GroupOptimization.DeltaModularIP.BinaryCharts
