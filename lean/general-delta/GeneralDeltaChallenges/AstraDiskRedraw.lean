import GeneralDeltaChallenges.AstraDiskFaces

/-! # Local straight redrawing (D.20) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set

def sight (y x : Plane) := unitDir (x-y)

def Turn (N : Set Plane) (y : Plane) (e : Plane × Plane) :=
  e.1 ∈ N ∧ e.2 ∈ N ∧
    consecutive (sight y '' N) (sight y e.1) (sight y e.2)

def bend (e : Plane × Plane) (p : Plane) := seg e.1 p ∪ seg e.2 p

/-- A is the unchanged part of the drawing, including all vertices other
than y, represented as degenerate segments if necessary. The conclusions
hold simultaneously for all sectors, so one may keep any desired subset.
In fact the size of N is arbitrary. -/
def StraightRedraw : Prop :=
  ∀ (A N : Set Plane) (y : Plane), PTrace (OnePoint.some '' A) →
    N.Finite → y ∉ N → InjOn (sight y) N →
    (∀ x ∈ N, seg x y ∩ A ⊆ {x}) →
    ∀ ε > 0, ∃ f : Plane × Plane → Plane,
      (∀ e, Turn N y e →
        f e ∈ wedge y (sight y e.1) (sight y e.2) ε ∧
        f e ∉ A ∧ f e ∉ N ∧
        seg e.1 (f e) ∩ seg e.2 (f e) = {f e} ∧
        seg e.1 (f e) ∩ A ⊆ {e.1} ∧ seg e.2 (f e) ∩ A ⊆ {e.2}) ∧
      (∀ e e', Turn N y e → Turn N y e' → e ≠ e' →
        f e ≠ f e' ∧ bend e (f e) ∩ bend e' (f e') ⊆ {e.1,e.2} ∩ {e'.1,e'.2})

end GroupOptimization.GeneralDeltaIP.Astra.Disk
