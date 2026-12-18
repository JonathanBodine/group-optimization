import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.LinearStatus
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-!
# Corollary E.4. Finite intervals and improving directions
-/

noncomputable section

namespace GroupOptimization

namespace FiniteBox

open IP Polyhedra Matrix Circuits GroupSFM GroupSFM.Machine

/-- Corollary E.4 supplies a point b and basis vectors v when the flag is true. Otherwise v lists
equation rows and b lists right-hand sides. -/
structure Presentation (basis : Bool) where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  lower : Vec (Option ℤ) n
  upper : Vec (Option ℤ) n
  c : Fractions n
  v : Fin p → Fractions n
  b : Fractions (if basis then n else p)

namespace Presentation

variable {basis : Bool} (I : Presentation basis)

/-- Dimension sum in Corollary E.4, including the number of rows or basis vectors. -/
def size := I.p + I.n + I.L.m

/-- The first input bit of Corollary E.4 selects the presentation. A true bit
specifies a point and basis, a false bit equations. Both use the same program. -/
def input : Value :=
  let rows := Value.vec I.p fun i ↦ .fractions (I.v i)
  .pair (.bit basis) (.pair I.L.input (.pair (.ends I.lower) (.pair (.ends I.upper)
    (.pair (.fractions I.c) (.pair rows (.fractions I.b))))))

/-- The subspace U of Corollary E.4 is the equation kernel or the span of the given basis. -/
noncomputable def space : {b : Bool} → (I : Presentation b) → Submodule ℝ (Vec ℝ I.n)
  | false, I => LinearMap.ker (Matrix.of fun i ↦ ratVec ℝ (I.v i).val).mulVecLin
  | true, I => Submodule.span ℝ (Set.range fun i ↦ ratVec ℝ (I.v i).val)

/-- Membership in the given affine space of Corollary E.4 before imposing the box. -/
def affine : {b : Bool} → (I : Presentation b) → Vec ℝ I.n → Prop
  | false, I, x => ∀ i, ratVec ℝ (I.v i).val ⬝ᵥ x = ratVec ℝ I.b.val i
  | true, I, x =>
    -- For a basis presentation the length of b reduces to the ambient dimension.
    let point : Fractions I.n := I.b
    x - ratVec ℝ point.val ∈ I.space

/-- The original relaxation in Corollary E.4 imposes the box on the given affine space
before integrality and the label equation. -/
def relaxation (x : Vec ℝ I.n) : Prop :=
  I.affine x ∧ GroupConstrainedIP.RealIntervals I.lower I.upper x

/-- The labelled integer feasible set in Corollary E.4. -/
def feasible (x : Vec ℤ I.n) : Prop :=
  I.relaxation (intVec ℝ x) ∧ evaluate I.L.γ x = I.L.r

/-- The restricted problem of Corollary E.4 intersects the original search with
the returned finite intervals. Inward rounding may leave an empty interval. -/
def restricted (lo hi x : Vec ℤ I.n) : Prop :=
  I.feasible x ∧ lo ≤ x ∧ x ≤ hi

/-- Corollary E.4 bounds every width, preserves feasibility and keeps at least one
minimizer of the working objective whenever the original problem is feasible. -/
def Preserves (D : ℕ) (c : Vec ℚ I.n) (lo hi : Vec ℤ I.n) : Prop :=
  (∀ j, hi j - lo j ≤ 2 * (I.n : ℤ) * I.L.m * D) ∧
  ((∃ x, I.restricted lo hi x) ↔ ∃ x, I.feasible x) ∧
  ((∃ x, I.feasible x) → ∃ x, I.restricted lo hi x ∧
    ∀ y, I.feasible y → evaluate c x ≤ evaluate c y)

end Presentation
end FiniteBox

namespace GroupConstrainedIP

open GroupSFM.Machine IP Polyhedra Circuits FiniteBox

/-- Corollary E.4 returns the preprocessing reply and both arrays of finite endpoints.
After an infeasibility report the arrays can be arbitrary intervals of the stated width. -/
def Preprocessed {basis : Bool} (I : Presentation basis) (D : ℕ) (out : Value) : Prop :=
  ∃ (a : LinearReply I.n) (lo hi : Vec ℤ I.n),
    out = .pair a.encode (.pair (.integerVector lo) (.integerVector hi)) ∧
    a.Correct I.relaxation I.c.val I.L.γ ∧ I.Preserves D (a.workingCost I.c.val) lo hi

/-- One execution in Corollary E.4. In the indexed case D is supplied in addition to
the presentation. The indexed program takes time polynomial in the dimensions and D,
hence polynomial in the dimensions whenever D is polynomially bounded. -/
def Restricts {basis : Bool} (G : Type) [AddCommGroup G] (indexed : Bool)
    (p : ICode) (d e D : ℕ) (I : Presentation basis) (C : ℕ) : Prop :=
  (I.L.G ≃+ G) →
  (basis = true → LinearIndependent ℝ (fun i ↦ ratVec ℝ (I.v i).val)) →
  (∃ x, I.affine x) → μ I.space ≤ D →
  let input := if indexed then Value.pair I.input (.idx D) else I.input
  Runs p d e (if indexed then I.size + D else I.size) input (Preprocessed I D) C

/-- Corollary E.4 (Finite intervals and improving directions).
Preprocess either presentation, scaling an improving ray in the original coordinates
as in Appendix E.3 if the relaxation is unbounded. Restrict the search to intervals of
width at most 2NmD, preserving feasibility and an optimum of the working objective.
For fixed D or a polynomially bounded index D, one program per case handles both
presentations and all groups. The time and register-width degrees are computable
functions of m = |G|. Only the coefficient C may depend on the individual group. -/
theorem finiteIntervals :
    (∀ D : ℕ, 1 ≤ D →
      ∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
        ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
        ∀ (basis : Bool) (I : Presentation basis),
          Restricts G false p (d I.L.m) (e I.L.m) D I C) ∧
    -- The same program reads D for every polynomial range. Count D in the dimension sum.
    (∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (D : ℕ) (basis : Bool) (I : Presentation basis),
        1 ≤ D → Restricts G true p (d I.L.m) (e I.L.m) D I C) := by
  sorry

end GroupConstrainedIP

end GroupOptimization
