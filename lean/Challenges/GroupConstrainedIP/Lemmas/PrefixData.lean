module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.Lemmas.LinearData

@[expose] public section

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits

/-- Theorem 10.1 supplies an integral row w and a rational target num / den. -/
structure OrderedRow (n : ℕ) where
  w : Vec ℤ n
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace OrderedRow

variable {n k : ℕ}

/-- The row and the two displayed integers of its target in Theorem 10.1. -/
def input (r : OrderedRow n) : Value :=
  .pair (.integerVector r.w) (.pair (.rat r.num) (.rat r.den))

/-- Hᵢ in Theorem 10.1 stacks the first i unscaled rows below T. The inequality
i ≤ k embeds each of their indices in the input order. -/
def H {p : ℕ} (T : Mat ℤ p n) (rows : Fin k → OrderedRow n) (i : ℕ) (hi : i ≤ k) :=
  T.fromRows (Matrix.of fun j : Fin i ↦ (rows (j.castLE hi)).w)

/-- Theorem 10.1 promises the height bound for every prefix, including H₀ = T.
The columns of the transpose span the row space. -/
def PrefixBounds {p : ℕ} (T : Mat ℤ p n) (rows : Fin k → OrderedRow n) (D : ℕ) : Prop :=
  ∀ i (hi : i ≤ k), μ (columns (H T rows i hi)ᵀ) ≤ D

end OrderedRow

/-- Equation (G.1). Bound on the total coefficient of a conformal expansion at stage j. -/
def Λ (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let a := Λ D j
    1 + (a - 1 + 2*D^2*a) * (2*D^2*a + 1)

variable {p n k : ℕ}

/-- Section 10.1. Solutions of the equations alone at a prefix, before imposing the box. -/
def PrefixSolution (T : Mat ℤ p n) (b : Vec ℤ p) (w : Fin k → OrderedRow n)
    (j : ℕ) (x : Vec ℚ n) :=
  overQ T *ᵥ x = intVec ℚ b ∧
  ∀ i : Fin k, i.val < j → ((w i).den : ℚ) * (intVec ℚ (w i).w ⬝ᵥ x) = (w i).num

/-- Claim 10.A. Retain only independent rows in order. -/
def Retained (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (D : ℕ) :=
  TotallyUnimodular T ∧ 1 ≤ D ∧ OrderedRow.PrefixBounds T w D ∧
    LinearIndependent ℚ (overQ (OrderedRow.H T w k le_rfl)).row

/-- Claim 10.A and (10.1). Normalized equations have integral targets and bounded changes. -/
def Normalized (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (D : ℕ) :=
  Retained T w D ∧ ∀ i, (w i).den = 1 ∧ (∀ a, ((w i).w a).natAbs ≤ D) ∧
    ∀ f, Circuit (kernel (OrderedRow.H T w i.val i.isLt.le)) f →
      ((w i).w ⬝ᵥ f).natAbs ≤ D^2

/-- Lemma 10.2. Split h into two conformal integer vectors in the kernel of H. -/
def ConformalSplit {ι : Type} (H : Matrix ι (Fin n) ℤ) (h x y : Vec ℤ n) :=
  H *ᵥ x = 0 ∧ H *ᵥ y = 0 ∧ x + y = h ∧ ConformalTo x h ∧ ConformalTo y h

/-- Lemma 10.2. A Graver vector admits no nontrivial conformal splitting. -/
def Graver {ι : Type} (H : Matrix ι (Fin n) ℤ) (h : Vec ℤ n) :=
  h ≠ 0 ∧ H *ᵥ h = 0 ∧ ∀ x y, ConformalSplit H h x y → (x = 0 ∨ y = 0)

/-- Lemma 10.2 at one stage. Zero coefficients are allowed. -/
def LengthBound {ι : Type} (H : Matrix ι (Fin n) ℤ) (B : ℕ) : Prop :=
  ∀ h, Graver H h → ∀ (l : ℕ) (f : Fin l → Vec ℤ n) (c : Vec ℝ l),
    Expansion (kernel H) (intVec ℝ h) f c → 0 ≤ c → ∑ i, c i ≤ (B : ℝ)

/-- Section 10.2.1. Moduli defined backwards from the enlarged group orders.
Lean index i corresponds to step i.val + 1, so Λ at the preceding stage is Λ D i.val. -/
def Moduli (D m : ℕ) (M : Fin k → ℕ) :=
  ∀ i, let E := m * (∏ j with i < j, M j) * D^2 * Λ D i.val
       M i = E * Nat.factorial E

/-- Lemma G.1 and Claim 15.C. A failed trial excludes feasible points only under
the prefix promises. A returned point is always feasible, and cheapest under the promises. -/
def TrialGuarantee {α : Type} (promised : Prop) (F : α → Prop) (cost : α → ℚ) :
    Option α → Prop
  | none => promised → ¬∃ x, F x
  | some x => F x ∧ (promised → ∀ y, F y → cost x ≤ cost y)

end GroupOptimization.GroupConstrainedIP
