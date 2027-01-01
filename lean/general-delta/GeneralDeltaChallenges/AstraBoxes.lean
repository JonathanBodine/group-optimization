import GeneralDeltaChallenges.Paper1Slices

/-! # Theorems 1.2 and 1.4. Both input formats for the labelled box problem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1

/-- A list of integral vectors and one bit. With the bit set, each row
is an equation. Otherwise the rows span the space. Both formats permit
redundant rows. -/
structure RawBox where
  n : ℕ
  m : ℕ
  equations : Bool
  B : Mat ℤ m n
  a : Fractions n
  lower : Vec (Option ℤ) n
  upper : Vec (Option ℤ) n
  c : Vec ℤ n
  L : Labelling.{0} n

namespace RawBox

variable (I : RawBox)

def space : Submodule ℚ (Vec ℚ I.n) :=
  if I.equations then LinearMap.ker (overQ I.B).mulVecLin else Cap.rowSpace I.B

def input : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair I.L.input (.pair
    (.pair (.bit I.equations) (.integerMatrix I.B))
    (.pair (.fractions I.a) (.pair (.ends I.lower) (.pair (.ends I.upper) (.integerVector I.c))))))

def Promised (D g : ℕ) : Prop := Cap.AtMost I.space D ∧ I.L.m ≤ g

def Feasible (y : Vec ℤ I.n) :=
  intVec ℚ y - I.a.val ∈ I.space ∧ Within I.lower I.upper y ∧ evaluate I.L.γ y = I.L.r

def Direction (w : Vec ℤ I.n) :=
  intVec ℚ w ∈ I.space ∧ Recedes I.lower I.upper w ∧ evaluate I.L.γ w = 0

def Correct : Answer I.n → Prop
  | .infeasible => ∀ y, ¬ I.Feasible y
  | .optimal y => I.Feasible y ∧ ∀ z, I.Feasible z → I.c ⬝ᵥ z ≤ I.c ⬝ᵥ y
  | .unbounded y w => I.Feasible y ∧ I.Direction w ∧ w ≠ 0 ∧ 0 < I.c ⬝ᵥ w

def view {r : ℕ} (A : Mat ℤ I.n r) : Box :=
  ⟨I.n, r, A, I.a, I.lower, I.upper, I.c, I.L⟩

/-- A price record includes a basis for the input space, the localized
instance, a partition into exact slices and the least-modulus certificate
and query transcript on each retained slice. -/
def Priced (D g R L Z M : ℕ) (out : Value) :=
  ∃ (r : ℕ) (A : Mat ℤ I.n r) (z : Value), Cap.Presents Aᵀ I.space ∧
    out = .pair (.integerMatrix A) z ∧ (I.view A).combined D g R L Z M z

end RawBox

/-- Theorem 1.2. The cost of reading redundant equations is charged. -/
def BoxOptimization : Prop :=
  ∀ D g : ℕ, 1 ≤ D → 1 ≤ g →
    ∃ (q : ICode) (d e : ℕ), ∀ I : RawBox, I.Promised D g →
      Solves q d e (I.n + I.m) I.input I.Correct

/-- Corollary 1.4. The bounds on the slicing matrices precede the choice
of the group bound. The search is not given a successful modulus. -/
def BoxPricing : Prop :=
  Slice.LeastModulus ∧
  ∀ D : ℕ, 1 ≤ D → ∃ R L Z : ℕ, ∀ g : ℕ, 1 ≤ g →
    ∃ (M : ℕ) (q : ICode) (d e : ℕ), ∀ I : RawBox, I.Promised D g →
      Runs q d e (I.n + I.m) I.input (I.Priced D g R L Z M)

end GroupOptimization.GeneralDeltaIP.Astra
