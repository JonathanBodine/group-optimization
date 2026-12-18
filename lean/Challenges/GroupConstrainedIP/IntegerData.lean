module

public import Mathlib
public import Challenges.Model
public import Challenges.Labels

/-!
# Integral systems, group labels and the three optimization outcomes
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupSFM.Machine.Value

variable {m n : ℕ}

/-- A vector of values already represented in rational registers. For rational inputs
such as the objective in Theorem 1.1, `Value.fractions` stores separate numerator and
positive denominator vectors as specified in Section 2.1. -/
def rats (x : Fin n → ℚ) := vec n fun i ↦ rat (x i)

/-- Integral coordinates in (1.1) occupy rational registers. -/
def integerVector (x : Fin n → ℤ) : Value := rats fun j ↦ x j

/-- Matrix encoding of (1.1) and (1.2). Store one vector per row. -/
def integerMatrix (A : Matrix (Fin m) (Fin n) ℤ) : Value :=
  vec m fun i ↦ integerVector (A i)

end GroupSFM.Machine.Value

namespace Polyhedra

/-- Coordinate vectors in (1.1), indexed from zero. -/
abbrev Vec (K : Type) (n : ℕ) := Fin n → K

/-- Row and column indices for the matrices in (1.1) and (1.2). -/
abbrev Mat (K : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) K

/-- The TU hypothesis of Theorem 1.1 uses Mathlib’s determinant definition. -/
abbrev TotallyUnimodular {I J : Type} (A : Matrix I J ℤ) : Prop := A.IsTotallyUnimodular

end Polyhedra

namespace IP

open Polyhedra

variable {n : ℕ}

/-- Section 2.1 gives each rational as a numerator and a positive denominator. -/
structure Fractions (n : ℕ) where
  num : Vec ℤ n
  den : Vec ℕ n
  pos : ∀ j, 0 < den j

namespace Fractions

variable (v : Fractions n)

/-- The objective vector of (1.1), obtained by dividing each numerator by its denominator. -/
def val : Vec ℚ n := fun j ↦ (v.num j : ℚ) / (v.den j : ℚ)

end Fractions

end IP

namespace GroupSFM.Machine

/-- Section 2.1 supplies a numerator and positive denominator for each rational.
We store the two arrays separately. The fractions need not be reduced. -/
def Value.fractions {n : ℕ} (w : IP.Fractions n) : Value :=
  .pair (.integerVector w.num) (.rats fun j ↦ (w.den j : ℚ))

end GroupSFM.Machine

/-- Theorems 1.5 and 5.1 compute ranks and row independence over the rationals. -/
def overQ {ι κ : Type*} (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map (Int.castRingHom ℚ)

namespace IP

open Polyhedra

variable {n : ℕ}

/-- In (1.1), sum the labels or rational costs with integer multiplicities. -/
def evaluate {G : Type*} [AddCommGroup G] (γ : Fin n → G) (x : Fin n → ℤ) : G :=
  ∑ j, x j • γ j

/-- Theorem 1.1 requires only a minimizer in the finite case. -/
inductive Answer (n : ℕ)
  | infeasible
  | optimal (x : Vec ℤ n)
  | unbounded (x d : Vec ℤ n)

/-- Theorem 1.1. The direction predicate includes homogeneous bounds and zero label.
Together with feasibility of x, it keeps x + td feasible for every integer t ≥ 0. -/
def Outcome (feasible direction : Vec ℤ n → Prop) (cost : Vec ℤ n → ℚ) : Answer n → Prop
  | .infeasible => ∀ x, ¬ feasible x
  | .optimal x => feasible x ∧ ∀ y, feasible y → cost x ≤ cost y
  | .unbounded x d => feasible x ∧ direction d ∧ cost d < 0

/-- The integral intervals of (1.1). Each missing endpoint is infinite. -/
def Within (l u : Vec (Option ℤ) n) (x : Vec ℤ n) :=
  (∀ i b, l i = some b → b ≤ x i) ∧ (∀ i b, u i = some b → x i ≤ b)

/-- Recession conditions for (1.1). Every finite endpoint restricts the sign. -/
def Recedes (l u : Vec (Option ℤ) n) (z : Vec ℤ n) :=
  (∀ i b, l i = some b → 0 ≤ z i) ∧ (∀ i b, u i = some b → z i ≤ 0)

end IP

namespace GroupSFM.Machine.Value

/-- Theorem 1.1. The first bit says whether a feasible point exists. If so, the next
bit says whether an improving direction accompanies it. Two false bits encode
infeasibility. Even a zero-dimensional instance can form these tags by comparison,
without a padding register or a positive index. -/
def ipAnswer {n : ℕ} : IP.Answer n → Value
  | .infeasible => .pair (.bit false) (.bit false)
  | .optimal x => .pair (.bit true) (.pair (.bit false) (.integerVector x))
  | .unbounded x d =>
    .pair (.bit true) (.pair (.bit true) (.pair (.integerVector x) (.integerVector d)))

end GroupSFM.Machine.Value

namespace GroupSFM

open Machine

universe w

/-- In (1.1) and (1.2), e numbers G, γ lists the labels and r is the target. -/
structure Labelling (n : ℕ) where
  m : ℕ
  G : Type w
  add : AddCommGroup G
  e : Fin m ≃ G
  γ : Fin n → G
  r : G

namespace Labelling

attribute [instance] add

variable {n : ℕ} (L : Labelling n)

/-- The numbering e of the group in (1.1) induces its finite enumeration.
The program receives the addition table, labels and target encoded below. -/
instance instFintype : Fintype L.G := Fintype.ofEquiv _ L.e

/-- The group table, labels and target of (1.1). -/
def input : Value :=
  .pair (.fixedTable L.e) (.pair (.labels L.e L.γ) (.groupIndex L.e L.r))

end Labelling

end GroupSFM

namespace IP

open Polyhedra Matrix

variable {p n : ℕ} {G : Type} [AddCommGroup G]

/-- Equations and coordinate box of (1.1). Either endpoint may be infinite. -/
structure System (p n : ℕ) where
  T : Mat ℤ p n
  b : Vec ℤ p
  lower : Vec (Option ℤ) n
  upper : Vec (Option ℤ) n

namespace System

variable (A : System p n)

/-- The integer points of (1.1) before the label is imposed. -/
def Contains (x : Vec ℤ n) : Prop :=
  A.T *ᵥ x = A.b ∧ Within A.lower A.upper x

/-- Homogeneous constraints of (1.1). From a feasible point these are equivalent to remaining in
the box and equations after every nonnegative integer multiple of d. -/
def Recession (d : Vec ℤ n) : Prop :=
  A.T *ᵥ d = 0 ∧ Recedes A.lower A.upper d

end System

/-- Add the rational cost, labels and target of (1.1). -/
structure Instance (p n : ℕ) (G : Type) extends System p n where
  c : Vec ℚ n
  γ : Vec G n
  r : G

namespace Instance

variable (P : Instance p n G)

/-- The integer points satisfying all constraints of (1.1). -/
def Feasible (x : Vec ℤ n) : Prop := P.Contains x ∧ evaluate P.γ x = P.r

/-- Certificates for Theorem 1.1. A recession direction must also have zero label. -/
def Correct : Answer n → Prop :=
  Outcome P.Feasible (fun d ↦ P.Recession d ∧ evaluate P.γ d = 0) (evaluate P.c)

end Instance

end IP

namespace GroupSFM.Machine.Value

open Polyhedra

/-- An endpoint of (1.1). A false flag denotes an infinite end and discards the zero. -/
def endpoint (a : Option ℤ) : Value := .pair (.bit a.isSome) (.rat (a.getD 0))

/-- One side of the box in (1.1), in coordinate order. -/
def ends {n : ℕ} (v : Vec (Option ℤ) n) : Value := .vec n fun i ↦ endpoint (v i)

end GroupSFM.Machine.Value

namespace Center

open Polyhedra GroupSFM GroupSFM.Machine

/-- Theorem 1.1 input with n variables, p rows and a numbered group. -/
structure Data where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  sys : IP.System p n
  c : IP.Fractions n

namespace Data

variable (I : Data)

/-- The mathematical instance of (1.1) represented by the input. -/
def problem : IP.Instance I.p I.n I.L.G := ⟨I.sys, I.c.val, I.L.γ, I.L.r⟩

/-- Theorem 1.1 dimension sum, including the group order. -/
def size := I.p + I.n + I.L.m

/-- Theorem 1.1 stores the label data, T, b, box and cost, in that order. -/
def input : Value :=
  .pair I.L.input (.pair (.integerMatrix I.sys.T) (.pair (.integerVector I.sys.b)
    (.pair (.ends I.sys.lower) (.pair (.ends I.sys.upper) (.fractions I.c)))))

end Data

end Center

end GroupOptimization
