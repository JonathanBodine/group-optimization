import GeneralDeltaChallenges.BoxGeometry

/-! # Oriented half steps and their active pair constraints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

/-- At a changed position, the indicated sign sees the outward step as positive. -/
structure Step (V : Type) where
  D : Finset V
  dir : V → Bool

variable {V : Type} {H : Type} (s : Step V)

def Step.pos (i : V) : Literal V := (i,s.dir i)
def Step.neg (i : V) : Literal V := (i,!s.dir i)

def Step.offset (S : Finset V) (i : V) : ℤ :=
  if i ∈ S then act (s.dir i) 1 else 0

def Step.orient [Neg H] (w : V → H) (i : V) := act (s.dir i) (w i)

def Step.close (x t : V → ℤ) :=
  ∀ i, t i = 2 * x i + (if i ∈ s.D then act (s.dir i) 1 else 0)

def tight (C : System V) (z : V → ℚ) (i j : Literal V) :=
  edge C i j ∧ atLit z i + atLit z j = (C.bound i j : ℚ)

def Step.rules (C : System V) (z : V → ℚ) : Motion.Rules V where
  changed := s.D
  arrow i j := i ∈ s.D ∧ j ∈ s.D ∧ tight C z (s.pos i) (s.neg j)
  conflict i j := i ∈ s.D ∧ j ∈ s.D ∧ tight C z (s.pos i) (s.pos j)
  symm := by
    rintro i j ⟨hi,hj,h,e⟩
    exact ⟨hj,hi,(signs C).symm h,by rw [add_comm,C.symm]; exact e⟩
  ends := by
    rintro i j (⟨hi,hj,_⟩|⟨hi,hj,_⟩) <;> exact ⟨hi,hj⟩

def Step.still (v : V → ℚ) (i : V) := if i ∈ s.D then 0 else v i
def Step.moving (v : V → ℚ) (i : V) := if i ∈ s.D then s.orient v i else 0

def Step.pins (T : Finset V) := T.image s.pos

def allLimits (x : V → ℤ) (i : Literal V) := 2 * atLit x i + 1

def SafeStep : Prop :=
  ∀ {V : Type} (C : System V) (s : Step V) (x t : V → ℤ),
    holds C x → s.close x t → region C (allLimits x) (grid t) →
    ∀ S, Motion.safe (s.rules C (grid t)) S → holds C (x + s.offset S)

def BackStep : Prop :=
  ∀ {V : Type} (C : System V) (s : Step V) (x t : V → ℤ),
    holds C x → s.close x t → region C (allLimits x) (grid t) →
    ∀ N, Motion.backward (s.rules C (grid t)) N →
      tangent C (allLimits x) (grid t) (fun i ↦ -(s.offset N i : ℚ))

def SplitStep : Prop :=
  ∀ {V : Type} (C : System V) (s : Step V) (x t : V → ℤ),
    holds C x → s.close x t → region C (allLimits x) (grid t) →
    ∀ (T : Finset V), T ⊆ s.D →
    ∀ v, tangent C (limits C x (s.pins T)) (grid t) v →
      tangent C (allLimits x) (grid t) (s.still v) ∧
      Motion.permits (s.rules C (grid t)) (s.moving v) ∧
      ∀ i ∈ T, s.moving v i ≤ 0

end Box

end GroupOptimization.GeneralDeltaIP.Stable
