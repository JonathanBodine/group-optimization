import GeneralDeltaChallenges.SortedLift

/-! # Maximum local profit at ordinary and doubled terminal heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Gain Matrix

/-- A private block with an affine offset, a binary box, and a profit vector. -/
structure Site (n k : ℕ) where
  T : Matrix (Fin k) (Fin n) ℤ
  a : Fin n → ℤ
  b : Fin n → ℤ
  c : Fin n → ℤ
  I : Box n
  w : Fin n → ℤ

/-- Round half an integer to the nearest integer, choosing even on ties. -/
def evenHalf (z : ℤ) := (z+1)/4 + (z+2)/4

/-- Round half an integer to the nearest integer, choosing odd on ties. -/
def oddHalf (z : ℤ) := z/4 + (z+3)/4

def middle (h : Fin 3 → ℤ) := evenHalf ∘ h
def outer (h : Fin 3 → ℤ) := oddHalf ∘ h

namespace Site

variable {n k : ℕ} (D : Site n k) (h : Fin 3 → ℤ)

def Valid := ∃ t : ℕ, ∃ u v : Fin t → ℚ, PortMinor.Given D.T D.a D.b u v

def accepts (x : Fin n → ℤ) := D.I.Contains x ∧ Fiber D.T D.a D.b D.c 1 h x

def feasible := ∃ x, D.accepts h x

/-- Only used on feasible heights. -/
def score := sSup ((fun x ↦ D.w ⬝ᵥ x) '' {x | D.accepts h x})

def doubled := D.feasible (layer 2 h 0) ∧ D.feasible (layer 2 h 1)

def doubleScore := D.score (layer 2 h 0) + D.score (layer 2 h 1)

def total (N : ℕ) (x : Fin n → ℤ) := Bounds D.I N x ∧ Fiber D.T D.a D.b D.c N h x

end Site

def SortedScore : Prop :=
  ∀ {n k : ℕ} {D : Site n k}, D.Valid →
    (∀ {h r}, D.feasible h → D.feasible r →
      D.feasible (h ⊓ r) ∧ D.feasible (h ⊔ r) ∧
        D.score h + D.score r ≤ D.score (h ⊓ r) + D.score (h ⊔ r)) ∧
    (∀ {h r}, D.doubled h → D.doubled r →
      D.doubled (middle (h+r)) ∧ D.doubled (outer (h+r)) ∧
        D.doubleScore h + D.doubleScore r ≤ D.doubleScore (middle (h+r)) +
          D.doubleScore (outer (h+r)))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
