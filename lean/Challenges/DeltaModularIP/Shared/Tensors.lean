module

public import Challenges.DeltaModularIP.Defs

/-!
# Multilinear forms and Boolean test polynomials
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Tensor

variable {p q d s : ℕ}

/-- Appendix O. A Boolean input consists of d slots, each a vector of s bits. -/
abbrev Input (d s : ℕ) := Fin d → Fin s → Bool

/-- Appendix O. Read a Boolean coordinate as zero or one in the field in use. -/
def bit {K : Type*} [Zero K] [One K] (b : Bool) : K := if b then 1 else 0

/-- Appendix O. The coefficients of a d-linear form over 𝔽ₚ, indexed by one coordinate
from each slot. -/
abbrev Form (p d s : ℕ) := (Fin d → Fin s) → ZMod p

/-- Appendix O. Evaluate the form by summing aᵢ times the product of the selected bits. -/
def Form.eval (A : Form p d s) (x : Input d s) : ZMod p :=
  ∑ i : Fin d → Fin s, A i * ∏ j, bit (x j (i j))

/-- Appendix O. Every entry A(eᵢ,…,eᵢ) = aᵢ⋯ᵢ on the diagonal is nonzero. -/
def Form.NonzeroDiagonal (A : Form p d s) : Prop :=
  ∀ i : Fin s, A (fun _ ↦ i) ≠ 0

/-- Appendix O.1. Evaluate a polynomial on the Boolean cube of its variables. -/
def cubeEval {ι K : Type*} [CommSemiring K] (f : MvPolynomial ι K) (x : ι → Bool) : K :=
  MvPolynomial.eval (fun i ↦ bit (x i)) f

/-- Appendix O. The variables of a secondary polynomial are the pairs (slot, coordinate). -/
abbrev TestPolynomial (q d s : ℕ) := MvPolynomial (Fin d × Fin s) (ZMod q)

/-- Appendix O. A test with degree bound dP is nonzero at the zero input.
The prime q and its distinction from p are specified in the statements. -/
def IsTest {ι : Type} (dP : ℕ) (P : MvPolynomial ι (ZMod q)) : Prop :=
  P.totalDegree ≤ dP ∧ MvPolynomial.eval 0 P ≠ 0

/-- Appendix O. The input passes P when this value is nonzero. At (j,i) use bit i of
slot j, so the same input is read in both characteristics. -/
def testValue (P : TestPolynomial q d s) (x : Input d s) : ZMod q :=
  cubeEval P (Function.uncurry x)

/-- Appendix O. A sufficient length for one secondary test works at every length s ≥ s₀
for all forms with nonzero diagonal and all tests of the given degree bound. -/
def Sufficient (p q d dP s₀ : ℕ) : Prop :=
  ∀ (s : ℕ), s₀ ≤ s → ∀ (A : Form p d s) (P : TestPolynomial q d s),
    A.NonzeroDiagonal → IsTest dP P → ∃ x : Input d s, A.eval x ≠ 0 ∧ testValue P x ≠ 0

/-- Equation (O.1). Starting at t₁(dP) = 2dP + 1, apply the recurrence d − 1 times. -/
def t (d dP : ℕ) : ℕ :=
  (fun u ↦ 1 + (dP + 2) * (3 * u + 2 * dP))^[d - 1] (2 * dP + 1)

/-- Lemma O.3. The matrix B has entries A(eⱼ,eᵢ,…,eᵢ). Slot zero is the first slot. -/
def firstSlotMatrix (A : Form p d s) : Matrix (Fin s) (Fin s) (ZMod p) :=
  Matrix.of fun i j ↦ A (fun l ↦ if l.val = 0 then j else i)

/-- Lemma O.3. The restriction P₀(x) = P(x,0,…,0) to the first slot. -/
def P₀ (P : TestPolynomial q d s) (x : Fin s → Bool) : ZMod q :=
  testValue P (fun j i ↦ if j.val = 0 then x i else false)

/-- Lemma O.3. Weight counts the nonzero coordinates of a finite vector. -/
def wt {ι : Type} [Fintype ι] (v : ι → ZMod p) : ℕ :=
  {i | v i ≠ 0}.ncard

/-- Lemma O.4. The degree bound d̄ⱼ for the new test in a pool, with q = pⱼ and u = Sⱼ₋₁. -/
def barDegree (q d dP u : ℕ) : ℕ :=
  (q - 1) * dP * (1 + d * u) ^ dP

/-- Lemma O.4. The length Sᵣ starts at S₂ = t_d(dP) and includes one factor t_d(d̄ⱼ)
for each j from 3 through r, in order. The secondary primes are q j = pⱼ for 2 ≤ j ≤ r. -/
def S (q : ℕ → ℕ) (d dP r : ℕ) : ℕ :=
  (List.range' 3 (r - 2)).foldl (fun u j ↦ u * t d (barDegree (q j) d dP u)) (t d dP)

/-- Lemma O.4. Each slot of the pool input y is supported on the pool B. -/
def SupportedOn (y : Input d s) (B : Finset (Fin s)) : Prop :=
  ∀ j i, y j i = true → i ∈ B

/-- Lemma O.4. In slot j, x(θ) takes the coordinatewise Boolean OR of the vectors
from all pools whose switch is on in that slot. Disjoint supports ensure that at most
one pool contributes a 1 at each coordinate, so this OR equals the sum in the paper. -/
def switchedInput {m : ℕ} (y : Fin m → Input d s) (θ : Fin m → Fin d → Bool) : Input d s :=
  fun j i ↦ decide (∃ a, θ a j = true ∧ y a j i = true)

end GroupOptimization.DeltaModularIP.Tensor
