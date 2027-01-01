import GeneralDeltaChallenges.AstraDiskSphere

/-! # Polygonal traces and plane drawings -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function

variable {E V : Type} {a b : E → V} {f : V → Plane} {γ : E → ℝ → Plane}

def polyline : List Plane → Set Plane
  | [] => ∅
  | [v] => {v}
  | u :: v :: rest => segment ℝ u v ∪ polyline (v :: rest)

def Polygonal (A : Set Plane) := ∃ vs, A = polyline vs

def trace (γ : E → ℝ → Plane) (e : E) := γ e '' Icc 0 1

/-- Arc edges of a drawing. The orientation is immaterial. -/
structure PlaneDrawing (a b : E → V) (f : V → Plane) (γ : E → ℝ → Plane) : Prop where
  vertices : Injective f
  edges : ∀ e, ContinuousOn (γ e) (Icc 0 1) ∧ InjOn (γ e) (Icc 0 1) ∧
    ((γ e 0 = f (a e) ∧ γ e 1 = f (b e)) ∨ (γ e 0 = f (b e) ∧ γ e 1 = f (a e)))
  through : ∀ e v, f v ∈ trace γ e → v = a e ∨ v = b e
  meet : ∀ e e', e ≠ e' → trace γ e ∩ trace γ e' ⊆ range f

/-- Every edge is represented by two arcs with a marked interior point.
This permits loops (two parallel arcs with the same endpoints) and
parallel edges, and splitting does not change the carrier. -/
def tip (a b : E → V) (i : E × Bool) : V ⊕ E :=
  Sum.inl (if i.2 then b i.1 else a i.1)

def mid (V : Type) (i : E × Bool) : V ⊕ E := Sum.inr i.1

/-- D.14. Use the closed-disk chart to view the original drawing in the
plane. In fact the redrawing exists for every plane drawing and keeps all
the vertices and the marked interior points fixed. -/
def PolygonalRedrawing : Prop :=
  ∀ {E V : Type} [Finite E] [Finite V] (a b : E → V) (f : V ⊕ E → Plane)
    (γ : E × Bool → ℝ → Plane), PlaneDrawing (tip a b) (mid V) f γ →
    ∃ γ', PlaneDrawing (tip a b) (mid V) f γ' ∧ ∀ i, Polygonal (trace γ' i)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
