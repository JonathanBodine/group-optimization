module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.RowIntervals
public import Challenges.GroupConstrainedIP.MatrixPromises

@[expose] public section

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Theorem 15.6 and Lemma H.1. Intervals on the row values, including (1.2). -/
def RowAnswer {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n) (A : Mat ℤ p n)
    (l u : Vec (Option ℤ) p) :=
  Outcome (fun x ↦ Within l u (A *ᵥ x) ∧ evaluate L.γ x = L.r)
    (fun z ↦ Recedes l u (A *ᵥ z) ∧ evaluate L.γ z = 0) (evaluate c.val)

/-- The integer polynomial bound of Proposition 15.2, evaluated at the row and column
counts. The hypothesis Φ ≥ ω ensures that the value is positive. -/
def columnBound (Φ : MvPolynomial (Fin 2) ℤ) (p n : ℕ) : ℤ :=
  MvPolynomial.eval ![(p : ℤ), (n : ℤ)] Φ

variable {p n : ℕ}

/-- Claim 13.A and step (a) of Proposition 15.2. First close J under column span.
Then close R under row span on the remaining columns. -/
def ClosedPair (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  let C := overQ (A.submatrix id (Subtype.val : ↥(Jᶜ) → Fin n))
  (∀ j, (overQ A).col j ∈ Submodule.span ℚ ((overQ A).col '' J) → j ∈ J) ∧
  ∀ i, C.row i ∈ Submodule.span ℚ (C.row '' R) → i ∈ R

/-- Claim 13.A. Enumerating independent sets of at most h columns and then at most k
restricted rows reaches exactly the closed pairs satisfying both rank bounds. -/
def CandidatePair (A : Mat ℤ p n) (h k : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  ClosedPair A J R ∧ DeletionTest A h k J R (fun _ ↦ True)

/-- Proof of Proposition 15.2, step (a). The two rank tests and TU test on a candidate.
The entry bound holds on the entire matrix in this case. -/
def Kept (A : Mat ℤ p n) (h k : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  DeletionTest A h k J R fun B ↦ B.IsTotallyUnimodular

/-- Proposition 15.2 and Claim 15.C. In addition to the rank and TU tests, require
the minor bound for each single row restored to the retained block. Proposition 15.2
also limits the number of exceptional columns. -/
def CorrectPair (A : Mat ℤ p n) (h k ω : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  Kept A h k J R ∧ ∀ i ∈ R, AllMinors (Near.restrict A (insert i Rᶜ) Jᶜ) ω

/-- Proof of Proposition 15.2, step (a). The enumeration reaches the closed pairs and keeps
those passing the two rank tests and the TU test. -/
def RetainedPair (A : Mat ℤ p n) (h k : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  ClosedPair A J R ∧ Kept A h k J R

/-- Claim 13.A and Proposition 15.2, step (a). Each list entry is a column mask
followed by a row mask in the input order. For the 0 × 0 matrix the length bound
is one and there is only the empty mask pair. A presence bit suffices in this case,
where the input supplies no positive index for tabulating a singleton. -/
def deletionList (xs : List (Finset (Fin n) × Finset (Fin p))) : Value :=
  if p + n = 0 then .bit (!xs.isEmpty)
  else .ofList (fun pair ↦ .pair (.mask pair.1) (.mask pair.2)) xs

/-- Claim 13.A. Both lists cover exactly their specified pairs. Padding the two
independent sets with null positions gives the polynomial bound for fixed h and k.
The second list is the TU filter used in step (a) of Proposition 15.2. -/
def DeletionLists (A : Mat ℤ p n) (h k : ℕ) (out : Value) :=
  ∃ candidates retained : List (Finset (Fin n) × Finset (Fin p)),
    out = .pair (deletionList candidates) (deletionList retained) ∧
    candidates.length ≤ (n+1)^h * (p+1)^k ∧ retained.length ≤ candidates.length ∧
    (∀ J R, (J,R) ∈ candidates ↔ CandidatePair A h k J R) ∧
    (∀ J R, (J,R) ∈ retained ↔ RetainedPair A h k J R)

end GroupOptimization.GroupConstrainedIP
