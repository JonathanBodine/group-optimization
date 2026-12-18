module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.Relaxation
public import Challenges.GroupConstrainedIP.MinorHeight
public import Challenges.GroupConstrainedIP.Tables

@[expose] public section

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits

variable {p n : ℕ}

/-- Lemmas 4.6, E.3 and Corollary E.4. A real point lies between the supplied
integral endpoints. A missing lower or upper endpoint leaves that side unbounded. -/
def RealIntervals {ι : Type} (l u : ι → Option ℤ) (x : ι → ℝ) : Prop :=
  (∀ i a, l i = some a → (a : ℝ) ≤ x i) ∧ (∀ i a, u i = some a → x i ≤ a)

/-- Corollary 10.4 and Claim 15.C. Rank over ℚ of all rows of T vanishing on v. -/
def vanishingRank {ι : Type} (T : Matrix ι (Fin n) ℤ) (v : Vec ℤ n) :=
  let rows := {i // (T *ᵥ v) i = 0}
  (overQ (T.submatrix (Subtype.val : rows → ι) id)).rank

/-- Circuit direction in the paragraph before Corollary 10.4, also used in Claim 15.C.
The direction is primitive and the vanishing rows have rank n − 1. -/
def IndexedCircuitDirection {ι : Type} (T : Matrix ι (Fin n) ℤ) (v : Vec ℤ n) : Prop :=
  v ≠ 0 ∧ Finset.univ.gcd (fun j ↦ (v j).natAbs) = 1 ∧ vanishingRank T v + 1 = n

/-- Section 2.2. Rational subspaces are exactly the spans of integral columns. -/
def RationalSpace (U : Submodule ℝ (Vec ℝ n)) : Prop :=
  ∃ (k : ℕ) (B : Mat ℤ n k), U = columns B

/-- Section 2.2. Test both orientations of a primitive integral vector for minimal
nonempty support in U. The map ι views the integer vector in the coordinates of U.
For a real subspace use the real inclusion. For an integer kernel use the identity. -/
def CircuitIn {J K : Type} [Fintype J] [Zero K] (ι : (J → ℤ) → J → K)
    (U : Set (J → K)) (f : J → ℤ) : Prop :=
  f ≠ 0 ∧ ι f ∈ U ∧ Finset.univ.gcd (fun j ↦ (f j).natAbs) = 1 ∧
    ∀ y, y ≠ 0 → y ∈ U → Function.support y ⊆ Function.support f →
      Function.support y = Function.support f

/-- Section 2.2. A circuit of a rational subspace. Each coordinate subspace cuts out
a rational subspace, so clearing denominators gives the integral test in Corollary 1.2. -/
def Circuit (U : Submodule ℝ (Vec ℝ n)) (f : Vec ℤ n) : Prop :=
  CircuitIn (intVec ℝ) U f

/-- Section 2.2. The real kernel of the displayed integral system. -/
def kernel {ι : Type} (T : Matrix ι (Fin n) ℤ) := LinearMap.ker (realMat T).mulVecLin

/-- Lemmas 2.2 and 10.2. Each circuit in the expansion conforms to the vector. -/
def Expansion {k : ℕ} (U : Submodule ℝ (Vec ℝ n)) (x : Vec ℝ n)
    (f : Fin k → Vec ℤ n) (a : Vec ℝ k) : Prop :=
  (∀ i, Circuit U (f i) ∧ ∀ j, (x j = 0 → f i j = 0) ∧ 0 ≤ x j * f i j) ∧
    x = ∑ i, a i • intVec ℝ (f i)

/-- Lemma 2.1 and Appendix E. For max cᵀx subject to Ax ≤ b, read the bit bound B
as an index, the integral matrix A, then the right side b and cost c as fractions. -/
def lpInput (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n) (B : ℕ) : Value :=
  .pair (.idx B) (.pair (.integerMatrix A) (.pair (.fractions b) (.fractions c)))

/-- Claim E.B. A feasible rational point is a vertex when its tight rows span. -/
def Vertex (A : Mat ℤ p n) (b : Vec ℚ p) (x : Vec ℚ n) : Prop :=
  overQ A *ᵥ x ≤ b ∧
    ∀ d : Vec ℚ n, (∀ i, (overQ A *ᵥ x) i = b i → (overQ A *ᵥ d) i = 0) → d = 0

/-- Claim E.B. A nonnegative multiplier combining the inequalities to give a contradiction. -/
def Farkas (A : Mat ℤ p n) (b y : Vec ℚ p) : Prop :=
  0 ≤ y ∧ (overQ A)ᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0

/-- Lemma 2.1. The first flag means feasible, the second bounded on the feasible branch.
False gives a Farkas multiplier, true/false a point and improving direction, true/true
primal and dual optima. The latter arrays can both be empty. Full column rank makes a
nonempty feasible polyhedron pointed, so a finite optimum then has an optimal vertex. -/
def LPReply (A : Mat ℤ p n) (b : Vec ℚ p) (c : Vec ℚ n) (out : Value) : Prop :=
  (∃ y : Fractions p,
    out = .pair (.pair (.bit false) (.bit false)) (.fractions y) ∧ Farkas A b y.val) ∨
  (∃ x d : Fractions n, out = .pair (.pair (.bit true) (.bit false))
      (.pair (.fractions x) (.fractions d)) ∧
    overQ A *ᵥ x.val ≤ b ∧ overQ A *ᵥ d.val ≤ 0 ∧ 0 < c ⬝ᵥ d.val) ∨
  ∃ (x : Fractions n) (y : Fractions p),
    out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions x) (.fractions y)) ∧
    overQ A *ᵥ x.val ≤ b ∧ 0 ≤ y.val ∧ (overQ A)ᵀ *ᵥ y.val = c ∧
    c ⬝ᵥ x.val = b ⬝ᵥ y.val ∧ ((overQ A).rank = n → Vertex A b x.val)

end GroupOptimization.GroupConstrainedIP
