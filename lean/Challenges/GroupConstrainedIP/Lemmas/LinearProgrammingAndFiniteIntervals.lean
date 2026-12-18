import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinearData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits

/-- Claims E.A–E.C. Extend ordinary integer code by the permitted comparison at t.
The two explicit fractions are the slope and intercept. All other operations are those
of Model.lean. The unknown real parameter is never stored in a register. -/
inductive AffineCode where
  | ordinary (q : ICode)
  | compare
  | pair (left right : AffineCode)
  | comp (first second : AffineCode)
  | branch (test yes no : AffineCode)
  | tab (count body : AffineCode)
  | loop (count init body : AffineCode)

/-- Claims E.A–E.C. The sign test reads a and b from numerator and positive denominator arrays.
Cost.step includes the widths of all four integers. Thus Lemma E.1 can form −b/a for a
changing comparison and shift the LP right side using explicit fractions. The ordinary
code pays for producing the arrays. Only the branch taken can depend on t. -/
def AffineCode.run (t : ℝ) : AffineCode → RunSpec
  | .ordinary q => fun x post ↦ ∃ c y, IExec q x c y ∧ post c y
  | .compare => fun x post ↦ ∃ coeff : Fractions 2, x = .fractions coeff ∧
      let y := Value.bit (decide ((coeff.val 0 : ℝ) * t + coeff.val 1 ≤ 0))
      post (.step x y) y
  | .pair p q => RunSpec.pair (run t p) (run t q)
  | .comp p q => RunSpec.comp (run t p) (run t q)
  | .branch p q r => RunSpec.branch (run t p) (run t q) (run t r)
  | .tab p q => RunSpec.tab (run t p) (run t q)
  | .loop p q r => RunSpec.loop (run t p) (run t q) (run t r)

/-- Claims E.A–E.C. As in Runs, bound time by the dimension parameter and register
width by dimensions and input width. Comparisons at t incur no solver calls. -/
def AffineCode.Runs (q : AffineCode) (t : ℝ) (d e s : ℕ)
    (input : Value) (accept : Value → Prop) :=
  AffineCode.run t q input fun cost out ↦
    cost.calls = 0 ∧ cost.time ≤ (s+2)^d ∧ cost.bits ≤ (s+input.width+2)^e ∧ accept out

/-- Claims E.A–E.C. The two signed unit rows bounding each coordinate of x have
zero coefficient in the adjoined column. The bounds on t are supplied separately. -/
def FixedBoxRows {p n : ℕ} (A : Mat ℤ p n) (a : Vec ℤ p) :=
  ∀ j, ∀ s : ℤ, |s| = 1 → ∃ i, A i = s • (1 : Mat ℤ n n) j ∧ a i = 0

/-- Claim E.A. A polynomial bound on the given right-side numerators and denominators.
The exponent K is fixed before the algorithm. The arbitrary cost is outside this bound. -/
def PolynomialRightSide (n B K : ℕ) {p : ℕ} (b : Fractions p) :=
  (Value.fractions b).width ≤ (p+n+B+2)^K

/-- Claim E.A. On a nonempty bounded polyhedron, find independent tight rows
whose span contains c and whose equalities cut out precisely the optimal face. -/
def OptimalFaceEquations :=
  ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n),
    (∀ i j, (A i j).natAbs.size ≤ B) →
    let P := {x | overQ A *ᵥ x ≤ b.val}
    P.Nonempty → Bornology.IsBounded P →
    Runs q d e (p+n+B) (lpInput A b c B) fun out ↦
      ∃ E : Finset (Fin p), out = .mask E ∧ LinearIndepOn ℚ (overQ A).row E ∧
        c.val ∈ Submodule.span ℚ ((overQ A).row '' E) ∧
        ∀ x ∈ P, ((∀ y ∈ P, c.val ⬝ᵥ y ≤ c.val ⬝ᵥ x) ↔
          (∀ i ∈ E, (overQ A *ᵥ x) i = b.val i))

/-- Claim E.A, computing the multipliers. With data of polynomial size, return
an explicit maximizer for arbitrary rational cost, as used for the Farkas test
in Claim E.B and the improving direction in Lemma 2.1. -/
def PolynomialDataOptimizer :=
  ∀ K : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n),
      (∀ i j, (A i j).natAbs.size ≤ B) → PolynomialRightSide n B K b →
      let P := {x | overQ A *ᵥ x ≤ b.val}
      P.Nonempty → Bornology.IsBounded P →
      Runs q d e (p+n+B) (lpInput A b c B) fun out ↦
        ∃ x : Fractions n, out = .fractions x ∧ x.val ∈ P ∧
          ∀ y ∈ P, c.val ⬝ᵥ y ≤ c.val ⬝ᵥ x.val

/-- Claim E.A as used in Claim E.C. The multiplier polytope is fixed and has data
of polynomial size. For objective c + t v, each branch gives a fixed rational optimizer.
Both cost vectors are explicit and only the affine tests can depend on t. -/
def AffineObjectiveOptimizer :=
  ∀ K : ℕ, ∃ (q : AffineCode) (d e : ℕ),
    ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c v : Fractions n),
      (∀ i j, (A i j).natAbs.size ≤ B) → PolynomialRightSide n B K b →
      let P := {x | realMat A *ᵥ x ≤ ratVec ℝ b.val}
      P.Nonempty → Bornology.IsBounded P →
      ∀ t : ℝ, let cost := ratVec ℝ c.val + t • ratVec ℝ v.val
      q.Runs t d e (p+n+B) (.pair (lpInput A b c B) (.fractions v)) fun out ↦
        ∃ x : Fractions n, out = .fractions x ∧ ratVec ℝ x.val ∈ P ∧
          ∀ y ∈ P, cost ⬝ᵥ y ≤ cost ⬝ᵥ ratVec ℝ x.val

/-- Claim E.A on a feasible slice in Claim E.C. With right side b − ta, return
the independent tight rows defining the optimal face using only affine tests at t. -/
def AffineFaceEquations :=
  ∃ (q : AffineCode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (a : Vec ℤ p)
    (b : Fractions p) (c : Fractions n) (bounds : Fractions 2),
    (∀ i j, (A i j).natAbs.size ≤ B) → FixedBoxRows A a →
    ∀ t : ℝ, bounds.val 0 ≤ t → t ≤ (bounds.val 1 : ℝ) →
    let input := Value.pair (lpInput A b c B) (.pair (.integerVector a) (.fractions bounds))
    let rhs := ratVec ℝ b.val - t • intVec ℝ a
    let P := {x | realMat A *ᵥ x ≤ rhs}
    P.Nonempty → q.Runs t d e (p+n+B) input fun out ↦
      ∃ E : Finset (Fin p), out = .mask E ∧ LinearIndepOn ℚ (overQ A).row E ∧
        c.val ∈ Submodule.span ℚ ((overQ A).row '' E) ∧
        ∀ x ∈ P, ((∀ y ∈ P, ratVec ℝ c.val ⬝ᵥ y ≤ ratVec ℝ c.val ⬝ᵥ x) ↔
          (∀ i ∈ E, (realMat A *ᵥ x) i = rhs i))

/-- Claim E.A (Equations for the optimal face). In the bounded nonempty maximization
problem of Lemma 2.1, return independent tight rows spanning c and defining exactly the face.
For polynomial data also find an optimizer. Claim E.C uses the affine versions for
a varying multiplier objective and for the right side of the original problem. -/
theorem equationsForOptimalFace :
    -- Lemma 2.1 uses the face equations to recover an optimum of the bounded LP.
    OptimalFaceEquations ∧
    -- Claim E.B and Lemma 2.1 use a maximizer for the Farkas and improving-direction tests.
    PolynomialDataOptimizer ∧
    -- Claim E.C varies the objective of the fixed multiplier problem.
    AffineObjectiveOptimizer ∧
    -- Claim E.C also needs the optimal face for the varying right side b − ta.
    AffineFaceEquations := by
  sorry

/-- Claim E.B. A false bit carries a Farkas certificate. A true bit carries a
feasible point, a vertex for full column rank. With no rows the second false bit
represents the implicit zero vector. -/
def FeasibilityReply {p n : ℕ} (A : Mat ℤ p n) (b : Vec ℚ p) (out : Value) :=
  (∃ y : Fractions p, out = .pair (.bit false) (.fractions y) ∧ Farkas A b y.val) ∨
  ∃ x : Fractions n,
    out = .pair (.bit true) (if p = 0 then .bit false else .fractions x) ∧
    (p = 0 → x.val = 0) ∧ overQ A *ᵥ x.val ≤ b ∧
    ((overQ A).rank = n → Vertex A b x.val)

/-- Claim E.B in the proof of E.C. A false bit gives a fixed Farkas multiplier
on the branch. A true bit gives both coefficient arrays of a feasible x = u + tv.
The tight rows determine x uniquely in full column rank. -/
def AffineFeasibilityReply {p n : ℕ} (A : Mat ℤ p n) (rhs : Vec ℝ p) (t : ℝ) (out : Value) :=
  (∃ y : Fractions p, out = .pair (.bit false) (.fractions y) ∧
    0 ≤ y.val ∧ (overQ A)ᵀ *ᵥ y.val = 0 ∧ rhs ⬝ᵥ ratVec ℝ y.val < 0) ∨
  ∃ u v : Fractions n, out = withResult (.pair (.fractions u) (.fractions v)) ∧
    let x := ratVec ℝ u.val + t • ratVec ℝ v.val
    realMat A *ᵥ x ≤ rhs ∧
    ((overQ A).rank = n → ∀ z : Vec ℝ n,
      (∀ i, (realMat A *ᵥ x) i = rhs i → (realMat A *ᵥ z) i = 0) → z = 0)

/-- Claim E.B on the slices in Claim E.C. Read the same feasibility input together
with the adjoined column and endpoints. Only A enters the matrix bit bound B.
The program pays for all affine comparisons and for both recovery arrays. -/
def AffineFeasibility :=
  ∃ (q : AffineCode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (a : Vec ℤ p)
    (b : Fractions p) (bounds : Fractions 2),
    (∀ i j, (A i j).natAbs.size ≤ B) → FixedBoxRows A a →
    ∀ t : ℝ, bounds.val 0 ≤ t → t ≤ (bounds.val 1 : ℝ) →
    let base := Value.pair (.pair (.idx B) (.idx n)) (.pair (.integerMatrix A) (.fractions b))
    let input := Value.pair base (.pair (.integerVector a) (.fractions bounds))
    let rhs := ratVec ℝ b.val - t • intVec ℝ a
    q.Runs t d e (p+n+B) input (AffineFeasibilityReply A rhs t)

/-- Claim E.B (Feasibility and recovery). With arbitrary rational right side and integral
matrix as in Lemma 2.1, return a Farkas certificate or a point, a vertex in full column rank.
With no inequalities, true followed by false encodes the feasible zero vector.
On the slices of Claim E.C, comparisons and primal recovery are affine in t. -/
theorem feasibilityAndRecovery :
    (∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      let input := Value.pair (.pair (.idx B) (.idx n)) (.pair (.integerMatrix A) (.fractions b))
      Runs q d e (p+n+B) input (FeasibilityReply A b.val)) ∧
    AffineFeasibility := by
  sorry

/-- Lemma E.1. As in Lemma 2.1 the first two bits indicate feasibility and boundedness.
Read both before the payload, which is unused, a maximizer or a point and improving ray. -/
def ArbitraryColumnReply {p n : ℕ} (A : Mat ℤ p n) (b : Vec ℚ p) (c : Vec ℚ n)
    (out : Value) :=
  let F := fun x ↦ overQ A *ᵥ x ≤ b
  (out = .pair (.pair (.bit false) (.bit false)) (.bit false) ∧ ¬∃ x, F x) ∨
  ∃ x : Fractions n, F x.val ∧
    ((out = .pair (.pair (.bit true) (.bit true)) (.fractions x) ∧
        ∀ y, F y → c ⬝ᵥ y ≤ c ⬝ᵥ x.val) ∨
    ∃ v : Fractions n,
      out = .pair (.pair (.bit true) (.bit false)) (.pair (.fractions x) (.fractions v)) ∧
      overQ A *ᵥ v.val ≤ 0 ∧ 0 < c ⬝ᵥ v.val)

/-- Lemma E.1 (LP with one arbitrary column). Return a finite optimum, an improving ray and
point, or infeasibility. Only the other columns enter the operation parameter B. Register
sizes depend on the full input, including the arbitrary last column. -/
theorem lpWithOneArbitraryColumn :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p (n+1))
      (b : Fractions p) (c : Fractions (n+1)), (∀ i (j : Fin n), (A i j.castSucc).natAbs.size ≤ B) →
      Runs q d e (p+n+1+B) (lpInput A b c B) (ArbitraryColumnReply A b.val c.val) := by
  sorry

/-- Claim E.C. Report infeasibility by a false first bit, or an optimal point by the
two arrays of coefficients u and v of x = u + tv. -/
def AffineReply {n : ℕ} (F : Vec ℝ n → Prop) (c : Vec ℚ n) (t : ℝ) (out : Value) :=
  (out = noResult ∧ ¬∃ x, F x) ∨ ∃ u v : Fractions n,
    out = withResult (.pair (.fractions u) (.fractions v)) ∧
    let x := ratVec ℝ u.val + t • ratVec ℝ v.val
    F x ∧ ∀ y, F y → ratVec ℝ c ⬝ᵥ y ≤ ratVec ℝ c ⬝ᵥ x

/-- Claim E.C (Dependence on the adjoined variable). In the proof of Lemma E.1 assume finite
bounds on t and bound rows for x independent of t. Affine comparisons at t suffice to
report infeasibility or give an optimal point u + tv. The coefficients u and v are fixed
along each branch. -/
theorem dependenceOnAdjoinedVariable :
    ∃ (q : AffineCode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (a : Vec ℤ p)
      (b : Fractions p) (c : Fractions n) (bounds : Fractions 2),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      FixedBoxRows A a →
      ∀ t : ℝ, bounds.val 0 ≤ t → t ≤ (bounds.val 1 : ℝ) →
      let input := Value.pair (lpInput A b c B) (.pair (.integerVector a) (.fractions bounds))
      let F := fun x ↦ realMat A *ᵥ x ≤ ratVec ℝ b.val - t • intVec ℝ a
      q.Runs t d e (p+n+B) input (AffineReply F c.val t) := by
  sorry

/-- Equation (E.1). The orthogonal complement of U under the ordinary dot product.
Intersect the kernels of the linear forms y ↦ x ⬝ᵥ y for x in U. -/
def orthogonalSpace {n : ℕ} (U : Submodule ℝ (Vec ℝ n)) : Submodule ℝ (Vec ℝ n) :=
  ⨅ x : U, LinearMap.ker (dotProductEquiv ℝ (Fin n) x.val)

/-- Lemma E.2. In the column order K, delete column i and sign its determinant
as in expansion along an appended last row. Both row and column numbers start at zero. -/
def signedCofactor {p n : ℕ} (A : Mat ℤ p n) (K : Fin (p+1) ↪ Fin n) (i : Fin (p+1)) : ℤ :=
  (-1 : ℤ) ^ (p + i.val) * (A.submatrix id (K ∘ i.succAbove)).det

/-- Lemma E.2 (Circuit entries). Orthogonal complements preserve the normalized height
as in (E.1), and that height bounds every coordinate of each circuit.

For Claim 10.A, take a primitive circuit f of ker A. The columns K contain its support
and deleting the support column K j leaves a basis. Dividing the signed cofactors by
the gcd g of all maximal minors gives one nonzero integral multiple a of f on K.
The product identity expresses this division exactly, including the zeros off the support. -/
theorem circuitEntries :
    (∀ n (U : Submodule ℝ (Vec ℝ n)), RationalSpace U →
      μ U = μ (orthogonalSpace U) ∧
      ∀ f, Circuit U f → ∀ i, (f i).natAbs ≤ μ U) ∧
    ∀ (p n : ℕ) (A : Mat ℤ p n), (overQ A).rank = p →
      ∀ f, Circuit (kernel A) f →
      ∀ (K : Fin (p+1) ↪ Fin n) (j : Fin (p+1)),
        f (K j) ≠ 0 → Function.support f ⊆ Set.range K →
        (A.submatrix id (K ∘ j.succAbove)).det ≠ 0 →
        let g := Finset.univ.gcd fun J : Fin p → Fin n ↦ (A.submatrix id J).det.natAbs
        0 < g ∧ ∃ a : ℤ, a ≠ 0 ∧ ∀ i, signedCofactor A K i = a * (g : ℤ) * f (K i) := by
  sorry

/-- Lemma E.3. Choose an integral preimage for each unoriented circuit line. -/
def Images {p n : ℕ} (R : Mat ℤ p n) (V : Finset (Vec ℤ n)) :=
  let line := fun x ↦ Submodule.span ℝ ({x} : Set (Vec ℝ p))
  let L := fun v ↦ line (intVec ℝ (R *ᵥ v))
  Set.InjOn L V ∧ (∀ v ∈ V, R *ᵥ v ≠ 0) ∧
    L '' V = (fun f ↦ line (intVec ℝ f)) '' {f | Circuit (columns R) f}

/-- Lemma E.3 (i). In an affine translate of a rational space intersected with
a box, bound the distance in the original coordinates. -/
def AffineSpaceBound {n : ℕ} (m : ℕ) (F : Vec ℝ n → Prop) (x₀ : Vec ℝ n)
    (opt : Vec ℤ n → Prop) :=
  ∀ U, RationalSpace (n := n) U → ∀ a l u,
    (∀ y, F y ↔ y - a ∈ U ∧ RealIntervals l u y) →
    ∃ x, opt x ∧ ∀ i, |(x i : ℝ) - x₀ i| ≤
      (((Module.finrank ℝ U + m - 1) * μ U : ℕ) : ℝ)

/-- Lemma E.3 (ii), equation (E.2). For intervals on the row image, use a separate
bound for each row, taking the maximum over the chosen integral preimages. -/
def RowImageBound {n : ℕ} (m : ℕ) (F : Vec ℝ n → Prop) (x₀ : Vec ℝ n)
    (opt : Vec ℤ n → Prop) :=
  ∀ (p : ℕ) (R : Mat ℤ p n) l u V, (∀ y, F y ↔ RealIntervals l u (realMat R *ᵥ y)) →
    Images R V → ∃ x, opt x ∧ ∀ i, |(realMat R *ᵥ (intVec ℝ x - x₀)) i| ≤
      ((((overQ R).rank + m - 1) * V.sup (fun v ↦ ((R *ᵥ v) i).natAbs) : ℕ) : ℝ)

/-- Lemma E.3 (Proximity in two coordinate systems), parts (i) and (ii).
Every given real minimum has a nearby labelled integer optimum when feasible.
The directional estimate (E.2) uses zero for the empty maximum. -/
theorem proximityInTwoCoordinateSystems :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ) (c : Vec ℚ n) (γ : Vec G n) (r : G)
      (F : Vec ℝ n → Prop) (x₀ : Vec ℝ n), F x₀ →
      (∀ y, F y → ratVec ℝ c ⬝ᵥ x₀ ≤ ratVec ℝ c ⬝ᵥ y) →
      let feasible := fun x ↦ F (intVec ℝ x) ∧ evaluate γ x = r
      let opt := fun x ↦ feasible x ∧ ∀ y, feasible y → evaluate c x ≤ evaluate c y
      (∃ x, feasible x) →
        (AffineSpaceBound (Fintype.card G) F x₀ opt ∧ RowImageBound (Fintype.card G) F x₀ opt) := by
  sorry

end GroupOptimization.GroupConstrainedIP
