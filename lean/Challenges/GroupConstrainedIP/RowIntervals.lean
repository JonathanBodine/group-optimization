module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntervalOptimization

/-!
# Integral interval constraints in Corollaries 1.2 and 10.4
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.IP

open Polyhedra GroupSFM GroupSFM.Machine Matrix

/-- Corollaries 1.2 and 10.4 add up to k rows wᵢ to a problem in n variables.
The input contains only the rows actually supplied. Each endpoint may be infinite. -/
structure AdditionalRows (n : ℕ) where
  count : ℕ
  w : Mat ℤ count n
  lower : Vec (Option ℤ) count
  upper : Vec (Option ℤ) count

namespace AdditionalRows

variable {n : ℕ} (Q : AdditionalRows n)

/-- Corollaries 1.2 and 10.4 impose the additional intervals on wᵢx. -/
def Allows (x : Vec ℤ n) : Prop := Within Q.lower Q.upper (Q.w *ᵥ x)

/-- Homogeneous bounds on wᵢd for an improving direction in Corollaries 1.2 and 10.4. -/
def Direction (d : Vec ℤ n) : Prop := Recedes Q.lower Q.upper (Q.w *ᵥ d)

/-- Corollaries 1.2 and 10.4 append the rows and both endpoint arrays to the base input. -/
def input (base : Value) : Value :=
  .pair base (.pair (.integerMatrix Q.w) (.pair (.ends Q.lower) (.ends Q.upper)))

end AdditionalRows

/-- Corollary 10.4 starts with bounds on Tx, a rational cost and a prescribed label. -/
structure RowIntervalProblem where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  T : Mat ℤ p n
  lower : Vec (Option ℤ) p
  upper : Vec (Option ℤ) p
  c : Fractions n

namespace RowIntervalProblem

variable (I : RowIntervalProblem)

/-- Corollary 10.4 counts rows, columns and group elements before the extra rows. -/
def size := I.p + I.n + I.L.m

/-- Corollary 10.4 supplies the group, T, both endpoint arrays and displayed costs. -/
def input : Value := GroupConstrainedIP.rowInput I.L I.c I.T I.lower I.upper

end RowIntervalProblem

end GroupOptimization.IP
