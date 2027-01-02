module

public import Challenges.DeltaModularIP.Defs
public import Challenges.DeltaModularIP.Algorithms
public import Challenges.GroupConstrainedIP.InequalityData

/-!
# The labelled maximization problems (Theorems 1.1–1.3 and C)

`Labelling` numbers a finite abelian group by an equivalence from `Fin m`.
Only the addition table, coordinate labels and target reach the program.
`Fractions` gives a numerator and positive denominator for each rational.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM GroupSFM.Machine IP

variable {n p : ℕ}

/-- Section 1.4. Compute γᵀx by the integer action of each coordinate on its label. -/
def label (G : Labelling.{0} n) (x : Fin n → ℤ) : G.G := evaluate G.γ x

/-- Theorem 1.1 (Δ-modular integer programming). Reuse Paper II's table, integral A and
b, and rational c. The field `p` counts the rows m, and `L` holds the group data. -/
abbrev IPData := StrictIP.Data

/-- Equation (1.2). The feasible integer vectors for the labelled inequalities. -/
def IPFeasible (I : IPData) (x : Fin I.n → ℤ) : Prop :=
  I.A *ᵥ x ≤ I.b ∧ label I.L x = I.L.r

/-- Theorem 1.1 (Δ-modular integer programming). Infeasibility, a maximizer, or a feasible
vector and an integral improving direction of label zero. The objective is rational. -/
def IPCorrect (I : IPData) : Answer I.n → Prop
  | .infeasible => ∀ x, ¬ IPFeasible I x
  | .optimal x => IPFeasible I x ∧
      ∀ y, IPFeasible I y → evaluate I.c.val y ≤ evaluate I.c.val x
  | .unbounded x w => IPFeasible I x ∧ I.A *ᵥ w ≤ 0 ∧
      0 < evaluate I.c.val w ∧ label I.L w = 0

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio). The input is either p
integral basis columns or p integral equations. Dependent equations are allowed. -/
inductive Presentation (n p : ℕ) where
  | basis (Φ : Matrix (Fin n) (Fin p) ℤ)
  | equations (Q : Matrix (Fin p) (Fin n) ℤ)

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio) and Theorem 1.3
(Spaces along a tree). The matrix describes L in the indicated format. -/
def Presentation.Describes (L : RationalSpace (Fin n)) : Presentation n p → Prop
  | .basis Φ => IntegralBasis Φ L
  | .equations Q => kernel Q = L

/-- Appendix A. The first bit distinguishes a column basis from equations.
The size p is explicit even when a matrix has no rows. -/
def Presentation.input : Presentation n p → Value
  | .basis Φ => .pair (.bit true) (.pair (.idx p) (.integerMatrix Φ))
  | .equations Q => .pair (.bit false) (.pair (.idx p) (.integerMatrix Q))

/-- Equation (1.3). Data in addition to the space. A missing lower or upper
endpoint means −∞ or +∞ respectively. The profit is integral. -/
structure Box (n : ℕ) where
  y₀ : Fractions n
  lower : Fin n → Option ℤ
  upper : Fin n → Option ℤ
  profit : Fin n → ℤ
  labels : Labelling.{0} n

namespace Box

variable (B : Box n)

/-- Appendix A. An infinite endpoint carries just a false bit. -/
def endpoint : Option ℤ → Value
  | none => .bit false
  | some a => .pair (.bit true) (.rat a)

/-- Section 2.3. The translate, endpoints, profit and label constraint in coordinate order. -/
def input : Value :=
  .pair (.fractions B.y₀) (.pair (.vec n fun i ↦ endpoint (B.lower i))
    (.pair (.vec n fun i ↦ endpoint (B.upper i))
      (.pair (.integerVector B.profit) B.labels.input)))

/-- Equations (1.3) and (2.2). Integer points in the translate, box and target class. -/
def Feasible (L : RationalSpace (Fin n)) (y : Fin n → ℤ) : Prop :=
  (fun i ↦ (y i : ℚ) - B.y₀.val i) ∈ L ∧ Within B.lower B.upper y ∧
    label B.labels y = B.labels.r

/-- Section 1.4. An integral improving direction from y has positive profit,
has label zero, lies in L and stays feasible at all nonnegative integral steps. -/
def Improving (L : RationalSpace (Fin n)) (y w : Fin n → ℤ) : Prop :=
  w ∈ lattice L ∧ 0 < B.profit ⬝ᵥ w ∧ label B.labels w = 0 ∧
    ∀ t : ℕ, B.Feasible L (y + t • w)

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio), Theorem 1.3
(Spaces along a tree) and Theorem C (Box optimization on TU blocks coupled
through a signed graph). The three answers to the labelled box problem. -/
def Correct (L : RationalSpace (Fin n)) : Answer n → Prop
  | .infeasible => ∀ y, ¬ B.Feasible L y
  | .optimal y => B.Feasible L y ∧ ∀ z, B.Feasible L z → B.profit ⬝ᵥ z ≤ B.profit ⬝ᵥ y
  | .unbounded y w => B.Feasible L y ∧ B.Improving L y w

end Box

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio) and Theorem 1.3 (Spaces
along a tree), equation (1.3). The two bits at coordinate i mark the finite lower and
upper bounds. The program can read these bits before accessing an endpoint, which carries
a register only when finite. The mask repeats data determined by the endpoint tags. Its
words are charged in the packed input and it adds no mathematical input dimension. -/
def Box.boundMask (B : Box n) : Value :=
  .vec n fun i ↦ .pair (.bit (B.lower i).isSome) (.bit (B.upper i).isSome)

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio), Lemma 2.8 (Narrow boxes) and
Lemma 2.9 (Narrow boxes from a circuit bound). The space, finite endpoint flags and box
data. The translate supplies the ground set size even if there are no equation rows. -/
def Box.problemInput (B : Box n) (A : Presentation n p) : Value :=
  .pair A.input (.pair B.boundMask B.input)

end GroupOptimization.DeltaModularIP
