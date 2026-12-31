import GeneralDeltaChallenges.BinaryClauses
import GeneralDeltaChallenges.GridDigits
import GeneralDeltaChallenges.Implications

/-! # Bounded signed inequalities and outward half bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

variable {V : Type} {H : Type}

def act [Neg H] (s : Bool) (x : H) := if s then x else -x

def atLit [Neg H] (x : V → H) (i : Literal V) := act i.2 (x i.1)

structure System (V : Type) where
  k : ℕ
  upper : Literal V → ℤ
  bound : Literal V → Literal V → ℤ
  box : ∀ i, upper i ≤ k
  symm : ∀ i j, bound i j = bound j i

variable (C : System V)

def edge (i j : Literal V) := i.1 ≠ j.1 ∧ C.bound i j < 2 * (C.k : ℤ)

def signs : Clause.System V :=
  ⟨fun _ ↦ True,edge C,fun {i j} h ↦ ⟨h.1.symm,(C.symm i j) ▸ h.2⟩,fun h ↦ h.1⟩

def holds (x : V → ℤ) :=
  (∀ i, atLit x i ≤ C.upper i) ∧
  ∀ i j, edge C i j → atLit x i + atLit x j ≤ C.bound i j

/-- All original pair bounds are integral. Auxiliary unary bounds are doubled. -/
def region (d : Clause.Literal V → ℤ) (x : V → ℚ) :=
  (∀ i, atLit x i ≤ (C.upper i : ℚ)) ∧
  (∀ i j, edge C i j → atLit x i + atLit x j ≤ (C.bound i j : ℚ)) ∧
  ∀ i, 2 * atLit x i ≤ (d i : ℚ)

def limits (x : V → ℤ) (T : Finset (Literal V)) (i : Literal V) :=
  if i ∈ T then 2 * atLit x i + 1 else 2 * (C.k : ℤ)

def profit [Fintype V] (w : V → ℤ) (x : V → ℚ) :=
  ∑ i, (w i : ℚ) * x i

def best [Fintype V] (d : Literal V → ℤ) (w : V → ℤ) (z : V → ℚ) :=
  region C d z ∧ ∀ y, region C d y → profit w y ≤ profit w z

def lifted (x : V → ℤ) (i : V) : ℚ := x i

def grid (x : V → ℤ) (i : V) : ℚ := (x i : ℚ) / 2

def tag [Fintype V] [AddCommGroup H] (l : V → H) (x : V → ℤ) : H :=
  ∑ i, x i • l i

def wins [Fintype V] [AddCommGroup H] (w : V → ℤ) (l : V → H) (x : V → ℤ) :=
  holds C x ∧ ∀ y, holds C y → tag l y = tag l x → w ⬝ᵥ y ≤ w ⬝ᵥ x

end Box

end GroupOptimization.GeneralDeltaIP.Stable
