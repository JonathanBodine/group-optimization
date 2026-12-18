module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Systems of inequalities with a prescribed label
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra Matrix

variable {p n : ℕ} {G : Type} [AddCommGroup G]

/-- Equation (1.2) with optional coordinate bounds and equality flags as in Corollary 5.4. -/
structure Inequalities (p n : ℕ) (G : Type) where
  A : Mat ℤ p n
  b : Vec ℤ p
  c : Vec ℚ n
  γ : Vec G n
  r : G
  eqRow : Vec Bool p
  lower : Vec (Option ℤ) n
  upper : Vec (Option ℤ) n

namespace Inequalities

/-- The input format of equation (1.2), with just the row inequalities. -/
def plain (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℚ n) (γ : Vec G n) (r : G) :
    Inequalities p n G :=
  ⟨A, b, c, γ, r, fun _ ↦ false, fun _ ↦ none, fun _ ↦ none⟩

variable (P : Inequalities p n G)

/-- Corollary 5.4 imposes equality on flagged rows and an upper bound on every row. -/
def Feasible (x : Vec ℤ n) : Prop :=
  P.A *ᵥ x ≤ P.b ∧ (∀ i, P.eqRow i → (P.A *ᵥ x) i = P.b i) ∧
    Within P.lower P.upper x ∧ evaluate P.γ x = P.r

/-- Homogeneous inequalities, flagged equalities and coordinate bounds of Corollary 5.4. -/
def Direction (d : Vec ℤ n) : Prop :=
  P.A *ᵥ d ≤ 0 ∧ (∀ i, P.eqRow i → (P.A *ᵥ d) i = 0) ∧
    Recedes P.lower P.upper d ∧ evaluate P.γ d = 0

/-- The three outcomes of Theorem 1.1 for the constraints in Corollary 5.4. -/
def Correct : Answer n → Prop := Outcome P.Feasible P.Direction (evaluate P.c)

end Inequalities

end IP

namespace StrictIP

open Polyhedra GroupSFM GroupSFM.Machine IP

/-- The input of (1.2) for Theorems 1.4 and 1.5. -/
structure Data where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  A : Mat ℤ p n
  b : Vec ℤ p
  c : Fractions n

namespace Data

variable (I : Data)

/-- The labelled inequality problem (1.2) with no coordinate bounds. -/
def problem := Inequalities.plain I.A I.b I.c.val I.L.γ I.L.r

/-- The arrays in (1.2). Neither the rank nor a basis is supplied. -/
def input : Value :=
  .pair I.L.input (.pair (.integerMatrix I.A) (.pair (.integerVector I.b) (.fractions I.c)))

/-- Dimension sum for (1.2), including the group order. -/
def size := I.p + I.n + I.L.m

end Data

end StrictIP

namespace InequalityIP

open Polyhedra IP GroupSFM.Machine

/-- Corollary 5.4 adds one bit for each row to the data of (1.1). -/
structure Trial where
  base : Center.Data
  eqRow : Vec Bool base.p

namespace Trial

variable (I : Trial)

/-- The system of Corollary 5.4 obtained by interpreting the row flags. -/
def problem : Inequalities I.base.p I.base.n I.base.L.G :=
  ⟨I.base.sys.T, I.base.sys.b, I.base.c.val, I.base.L.γ, I.base.L.r, I.eqRow,
    I.base.sys.lower, I.base.sys.upper⟩

/-- Corollary 5.4 keeps the dimensions of (1.1). -/
def size := I.base.size

/-- Corollary 5.4 appends the flags in row order. -/
def input : Value := .pair I.base.input (.vec I.base.p fun i ↦ .bit (I.eqRow i))

end Trial

end InequalityIP

end GroupOptimization
