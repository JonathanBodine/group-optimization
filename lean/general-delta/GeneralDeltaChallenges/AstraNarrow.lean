import GeneralDeltaChallenges.AstraBoxes
import GeneralDeltaChallenges.AstraBasics
import Challenges.GroupConstrainedIP.LinearStatus

/-! # Lemmas 2.8–2.9. A narrow interval about an optimum of the relaxation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

namespace RawBox

variable (I : RawBox)

def radius (g C : ℕ) := (Module.finrank ℚ I.space + g - 1) * C

def Relax {r : ℕ} (A : Mat ℤ r I.n) (x : Vec ℝ I.n) :=
  x - ratVec ℝ I.a.val ∈ Circuits.columns Aᵀ ∧ RealIntervals I.lower I.upper x

def CircuitBound (C : ℕ) : Prop :=
  ∀ {r} (A : Mat ℤ r I.n), Cap.Presents A I.space →
    ∀ c, GroupConstrainedIP.Circuit (Circuits.columns Aᵀ) c → ∀ j, (c j).natAbs ≤ C

/-- Intersect the original box with the returned integral intervals. The
unbounded branch uses zero profit on that intersection. The infeasible
branch has no further obligations. -/
def Clip (R : ℕ) (a : LinearReply I.n) (l u : Vec ℤ I.n) : Prop :=
  (∀ j, u j - l j ≤ 2 * (R : ℤ)) ∧
  ((∃ x, I.Feasible x ∧ l ≤ x ∧ x ≤ u) ↔ ∃ x, I.Feasible x) ∧
  match a with
  | .infeasible => I.Correct .infeasible
  | .optimal _ => (∃ x, I.Feasible x) → ∃ x, I.Correct (.optimal x) ∧ l ≤ x ∧ x ≤ u
  | .unbounded _ _ d => ∀ x, I.Feasible x → I.Correct (.unbounded x d)

def Clipped (R : ℕ) (out : Value) :=
  ∃ a l u, out = .pair (LinearReply.encode a)
    (.pair (.integerVector l) (.integerVector u)) ∧ I.Clip R a l u

end RawBox

def NarrowBoxes : Prop :=
  ∀ D g : ℕ, 1 ≤ D → 1 ≤ g →
    ∃ (q : ICode) (d e : ℕ), ∀ I : RawBox, I.Promised D g →
      Runs q d e (I.n + I.m) I.input (I.Clipped (I.radius g D))

/-- Proximity uses any real maximizing point and the same integral
row basis in the real and rational versions of the space. -/
def Proximity : Prop :=
  ∀ g C : ℕ, 1 ≤ C → ∀ I : RawBox, I.L.m ≤ g → I.CircuitBound C →
    ∀ {r} (A : Mat ℤ r I.n), Cap.Presents A I.space →
      ∀ x, I.Relax A x →
        (∀ y, I.Relax A y → intVec ℝ I.c ⬝ᵥ y ≤ intVec ℝ I.c ⬝ᵥ x) →
        (∃ z, I.Feasible z) → ∃ z, I.Correct (.optimal z) ∧
          ∀ j, |(z j : ℝ) - x j| ≤ (I.radius g C : ℝ)

def CircuitClipping : Prop :=
  Proximity ∧
  ∀ g : ℕ, 1 ≤ g → ∃ (q : ICode) (d e : ℕ), ∀ (C : ℕ) (I : RawBox),
    1 ≤ C → I.L.m ≤ g → I.CircuitBound C →
    Runs q d e (I.n + I.m + C) (.pair I.input (.idx C)) (I.Clipped (I.radius g C))

end GroupOptimization.GeneralDeltaIP.Astra
