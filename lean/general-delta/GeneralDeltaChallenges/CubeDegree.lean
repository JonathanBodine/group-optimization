import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! # Squarefree coefficients with additive values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K]

/-- On membership bits, a squarefree term contributes exactly when its index is a subset. -/
def evaluate (w : Finset V → K) (S : Finset V) : K := ∑ T ∈ S.powerset, w T

def OrderBound (d : ℕ) (w : Finset V → K) : Prop :=
  ∀ T, d < T.card → w T = 0

def Degree (d : ℕ) (f : Finset V → K) : Prop :=
  ∃ w, OrderBound d w ∧ ∀ S, f S = evaluate w S

/-- Only the indicated bits can affect the output. -/
def Uses (R : Finset V) (f : Finset V → K) : Prop :=
  ∀ X Y, (∀ v ∈ R, v ∈ X ↔ v ∈ Y) → f X = f Y

def LocalDegree : Prop :=
  ∀ {V K : Type} [DecidableEq V] [AddCommGroup K] {d : ℕ}
    (R : Finset V) (f : Finset V → K), R.card ≤ d → Uses R f → Degree d f

/-- A substitution may set coordinates to constants, repeat a bit, or flip a bit. -/
def UnaryMap {W : Type} (u : Finset W → Finset V) : Prop :=
  ∀ v : V, ∃ R : Finset W, R.card ≤ 1 ∧
    ∀ X Y, (∀ i ∈ R, i ∈ X ↔ i ∈ Y) → (v ∈ u X ↔ v ∈ u Y)

def Substitution : Prop :=
  ∀ {V W K : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [AddCommGroup K]
    {d : ℕ} {f : Finset V → K} {u : Finset W → Finset V},
    Degree d f → UnaryMap u → Degree d (fun X => f (u X))

end GroupOptimization.GeneralDeltaIP.PolyHit
