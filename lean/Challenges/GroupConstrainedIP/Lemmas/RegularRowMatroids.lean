import Mathlib
import Challenges.GroupConstrainedIP.Lemmas.Subruns
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinearData
import Challenges.GroupConstrainedIP.Lemmas.RegularData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

/-- Section 12.1. Sign pattern of the normalized rational matrix. -/
def signMatrix (M : Mat ℚ p n) : Mat ℤ p n :=
  Matrix.of fun i j ↦ if M i j < 0 then -1 else if M i j = 0 then 0 else 1

/-- Equation (12.1). Row and column scales are strictly positive. -/
def Scales (M : Mat ℚ p n) (u : Vec ℚ p) (t : Vec ℚ n) : Prop :=
  (∀ i, 0 < u i) ∧ (∀ j, 0 < t j) ∧
    ∀ i j, M i j = (u i / t j) * (signMatrix M i j : ℚ)

/-- Section 12.1. Explicit fractions, one vector per row. -/
def rationalRows (n : ℕ) (A : Fin p → Fractions n) : Value :=
  .pair (.idx n) (.vec p fun i ↦ .fractions (A i))

/-- Lemma 12.1. Append the indices of the chosen basis in basis order. -/
def scalingInput (A : Fin p → Fractions n) (r : Fin n → Fin p) :=
  Value.pair (rationalRows n A) (.vec n fun j ↦ .idx (r j).val)

/-- Lemma 12.1. The first flag indicates success. With no columns all scales are
implicitly one, including those of zero rows. No register is needed in this case. -/
def ScalingReply (M : Mat ℚ p n) (out : Value) :=
  let tu := TotallyUnimodular (signMatrix M)
  (out = .pair (.bit false) (.bit false) ∧ ¬(tu ∧ ∃ u t, Scales M u t)) ∨
  (tu ∧ ((n = 0 ∧ Scales M 1 1 ∧ out = .pair (.bit true) (.bit false)) ∨
    ∃ (u : Fractions p) (t : Fractions n), Scales M u.val t.val ∧
      out = .pair (.bit true) (.pair (.fractions u) (.fractions t))))

/-- Lemma 12.1. The scaling test on the normalized matrix for any supplied row basis. -/
def ScalingTest (q : ICode) :=
  ∃ d e : ℕ, ∀ (p n : ℕ) (A : Fin p → Fractions n) (r : Fin n → Fin p),
    let C := Matrix.of fun i ↦ (A i).val
    (C.submatrix r id).det ≠ 0 →
    let M := Regular.normalize C r
    Runs q d e (p+n) (scalingInput A r) (ScalingReply M)

/-- Lemma 12.1 (Scaling test). For any basis the TU sign pattern and positive scales
characterize regularity. A strongly polynomial test also finds the scales. -/
theorem scalingTest :
    (∀ (C : Mat ℚ p n) (r : Fin n → Fin p), (C.submatrix r id).det ≠ 0 →
      let M := Regular.normalize C r
      (Regular.RegularRows C ↔
        (TotallyUnimodular (signMatrix M) ∧ ∃ u t, Scales M u t))) ∧
    -- The algorithm finds the scales for the supplied basis when they exist and the sign is TU.
    (∃ q, ScalingTest q) := by
  sorry

/-- Claim 12.A (Block structure). In the proof of Theorem 1.6 fix a regular matrix, basis and
scales as in Lemma 12.1. Matching scale classes select disjoint rectangular blocks of T.
Each basis row stays with its unit column, and the resulting matrix T₀ is TU. -/
theorem blockStructure :
    ∀ (A : Mat ℤ p n) (r : Fin n → Fin p), Regular.RegularRows (overQ A) →
      (A.submatrix r id).det ≠ 0 →
      let M := Regular.normalize (overQ A) r
      let T := signMatrix M
      -- Each retained entry is ±1, so its sign gives the same entry over ℤ for the TU test.
      let T₀ := signMatrix (Regular.unitPart M)
      ∀ u t, Scales M u t → TotallyUnimodular T →
        (∀ i j, T₀ i j = if u i = t j then T i j else 0) ∧
        (∀ j, u (r j) = t j ∧ T₀ (r j) j = 1) ∧ TotallyUnimodular T₀ := by
  sorry

/-- Claim 12.B. The rows of A retained by a mask S, in the original column space. -/
def selectedRows (A : Mat ℚ p n) (S : Finset (Fin p)) :=
  A.submatrix (Subtype.val : S → Fin p) id

/-- Claim 12.B. The retained rows have regular row matroid and the omitted rows
have rank at most k. Full column rank is required only of the answer. -/
def RegularSelection (A : Mat ℚ p n) (k : ℕ) (S : Finset (Fin p)) :=
  Regular.RegularRows (selectedRows A S) ∧ (selectedRows A Sᶜ).rank ≤ k

/-- Claim 12.B. A candidate succeeds exactly when the rows selected by S span,
their matroid is regular and the omitted rows have rank at most k. -/
def SuccessfulCandidate (A : Mat ℚ p n) (k : ℕ) (S : Finset (Fin p)) :=
  (selectedRows A S).rank = n ∧ RegularSelection A k S

/-- Appendix H, proof of Claim 12.B. Keep every row outside the span of the guess.
Restore a minimal subset of the other rows to recover full column rank. Removing
any one restored row must reduce that rank. -/
def RestoredRows (A : Mat ℚ p n) (R S : Finset (Fin p)) :=
  let span := Submodule.span ℚ (A.row '' (R : Set (Fin p)))
  (∀ i, A.row i ∉ span → i ∈ S) ∧ (selectedRows A S).rank = n ∧
    ∀ i ∈ S, A.row i ∈ span → (selectedRows A (S.erase i)).rank < n

/-- Claim 12.B. The search constructs a candidate S from an independent guess R.
One request records R and S. Run the test on the matrix and S, charging the whole
execution. Correctness is required on the candidates of this search. -/
def rowTrial (rows : Fin p → Fractions n) (k : ℕ) (test : ICode)
    (request : Value) (cost : Cost) (reply : Value) :=
  let A := Matrix.of fun i ↦ (rows i).val
  ∃ (R S : Finset (Fin p)) (ok : Bool),
    R.card ≤ k ∧ LinearIndepOn ℚ A.row (R : Set (Fin p)) ∧ RestoredRows A R S ∧
    request = .pair (.mask R) (.pair (rationalRows n rows) (.mask S)) ∧
    chargedCall test (fun _ args ↦ args = .pair (rationalRows n rows) (.mask S))
      request cost reply ∧
    reply = .pair (.bit ok) (.mask S) ∧ (ok = true ↔ SuccessfulCandidate A k S)

/-- Claim 12.B. CountedRuns separately requires the original search to finish successfully.
Here we remove the selected successful reply from the allowed trials. The deterministic
search can no longer finish, so some trial in the original run used this reply. -/
def UsedReply (search : ICode) (input : Value) (call : Value → Cost → Value → Prop)
    (answer : Value) :=
  ¬IWithRequests (fun x t y ↦ call x t y ∧ y ≠ answer) search input (fun _ _ ↦ True)

/-- Claim 12.B (Finding a regular submatrix). Under the full-rank and deletion hypotheses
of Theorem 1.5, try at most (p + 1)^k independent guesses as in Appendix H. Charge
the search, restorations and tests, including failures. Return an actually tested
full-column-rank regular submatrix omitting rows of rank at most k. -/
theorem findingRegularSubmatrix :
    ∀ k : ℕ, ∃ (search test : ICode) (d e : ℕ),
      ∀ (p n : ℕ) (rows : Fin p → Fractions n),
        let A := Matrix.of fun i ↦ (rows i).val
        A.rank = n → (∃ S, RegularSelection A k S) →
        let input := rationalRows n rows
        let trial := rowTrial rows k test
        CountedRuns search trial ((p+1)^k) d e (p+n) input fun out ↦
          ∃ S, out = .pair (.bit true) (.mask S) ∧ SuccessfulCandidate A k S ∧
            UsedReply search input trial out := by
  sorry

/-- Lemma 12.2 (Circuits on each block). Keep disjoint rectangular blocks of M with
each identity row in its column's block to obtain TU T₀. For each circuit direction v
of T₀, Mv spans a circuit line of col M and ‖(M − T₀)v‖∞ ≤ μ(col M) + 1. As in Corollary 10.4,
v is primitive and the rows of T₀ vanishing on v have rank n − 1.
The retained identity rows give full column rank. -/
theorem circuitsOnEachBlock :
    ∀ (M : Mat ℚ p n) (T₀ : Mat ℤ p n) (a : Fin p → ℕ) (b : Fin n → ℕ),
      TotallyUnimodular T₀ →
      (∀ i j, (T₀ i j : ℚ) = if a i = b j then M i j else 0) →
      (∀ j, ∃ i, M i = (1 : Mat ℚ n n) j ∧ a i = b j) →
      let R := M.map (Rat.castHom ℝ)
      let U := LinearMap.range R.mulVecLin
      ∀ v : Vec ℤ n, IndexedCircuitDirection T₀ v →
        (∃ f, Circuit U f ∧ ∃ c : ℝ, c ≠ 0 ∧ R *ᵥ intVec ℝ v = c • intVec ℝ f) ∧
        ∀ i, |((M - overQ T₀) *ᵥ intVec ℚ v) i| ≤ (Circuits.μ U : ℚ) + 1 := by
  sorry

end GroupOptimization.GroupConstrainedIP
