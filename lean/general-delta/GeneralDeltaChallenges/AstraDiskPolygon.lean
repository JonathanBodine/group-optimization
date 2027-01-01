import GeneralDeltaChallenges.AstraDiskDrawing

/-! # Polygonal paths, their simplifications, and general position -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

abbrev seg (x y : Plane) := _root_.segment ℝ x y

def carrier (S : Set (Plane × Plane)) := ⋃ e ∈ S, seg e.1 e.2

def tips (S : Set (Plane × Plane)) := Prod.fst '' S ∪ Prod.snd '' S

def PlaneArc (x y : Plane) (A : Set Plane) :=
  ∃ f : ℝ → Plane, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
    f 0 = x ∧ f 1 = y ∧ f '' Icc 0 1 = A

/-- A records the trace. B records all bends, endpoints and points
appearing on two or more segments. In a simple chain these are just the
vertices. Appending a segment introduces exactly the intersections with
the preceding trace and the new endpoint. -/
inductive Chain (simple : Bool) (x : Plane) : Plane → Set Plane → Set Plane → Prop
  | start : Chain simple x x {x} {x}
  | step {y z : Plane} {A B : Set Plane} : Chain simple x y A B →
      (simple = true → y ≠ z ∧ A ∩ seg y z = {y}) →
      Chain simple x z (A ∪ seg y z) (insert z (B ∪ A ∩ seg y z))

def SimplePolygon (x y : Plane) (A B : Set Plane) :=
  Chain true x y A B ∧ PlaneArc x y A ∧ Polygonal A

/-- On an arc this is precisely general position. Each intersection is
interior to both segments, and parallel segments meeting in their relative
interiors would have an infinite intersection. -/
def GeneralPosition (A B : Set Plane) (S : Set (Plane × Plane)) :=
  (A ∩ carrier S).Finite ∧ Disjoint A (tips S) ∧ Disjoint B (carrier S)

def SimplifyPaths : Prop :=
  ∀ x y A B, Chain false x y A B → x ≠ y →
    ∃ A' ⊆ A, ∃ B' ⊆ B, SimplePolygon x y A' B'

def GeneralArcs : Prop :=
  ∀ O : Set Sphere, IsOpen O → IsConnected O →
    ∀ S : Set (Plane × Plane), S.Finite →
    ∀ x y : Plane, x ≠ y → (x : Sphere) ∈ O → (y : Sphere) ∈ O →
      x ∉ carrier S → y ∉ carrier S →
      ∃ A B, SimplePolygon x y A B ∧ OnePoint.some '' A ⊆ O ∧ GeneralPosition A B S

def PolygonAccess : Prop :=
  ∀ S : Set (Plane × Plane), S.Finite → Jordan (OnePoint.some '' carrier S) →
    ∀ O : Set Sphere, Region (OnePoint.some '' carrier S)ᶜ O →
    ∀ x y : Plane, x ∈ carrier S → (y ∈ carrier S ∨ (y : Sphere) ∈ O) → x ≠ y →
      ∃ A B, SimplePolygon x y A B ∧ OnePoint.some '' (A \ {x,y}) ⊆ O

def PolygonalPaths : Prop := SimplifyPaths ∧ GeneralArcs ∧ PolygonAccess

end GroupOptimization.GeneralDeltaIP.Astra.Disk
