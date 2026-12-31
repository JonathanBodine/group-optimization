import GeneralDeltaChallenges.Programs

/-! # IP after deleting a bounded-rank set of rows

The promise of Paper II, Theorem 1.5, with the three integer arrays of
`GeneralDeltaChallenges.Main`. Neither a deletion nor a totally unimodular
representation is given to the algorithm.
-/

namespace GroupOptimization.GeneralDeltaIP

/-- The deleted rows have rank at most `k` over ℚ. There is no bound on
their number. Regularity concerns the row matroid of the complement. -/
def Instance.RegularAfter (I : Instance) (k : ℕ) : Prop :=
  ∃ O : Finset (Fin I.m), ((overQ I.A).submatrix (Subtype.val : O → Fin I.m) id).rank ≤ k ∧
    Regular.RegularRows ((overQ I.A).submatrix (Subtype.val : ↥(Oᶜ) → Fin I.m) id)

/-- A single program and pair of polynomial bounds for fixed Δ and k. -/
def RegularSolverAt (Δ k : ℕ) : Prop :=
  SolvesOn fun I ↦ I.Promised Δ ∧ I.RegularAfter k

/-- All nonzero maximal minors have the same magnitude. The magnitude need
not equal the cap Δ and is not a further input to the algorithm. -/
def Instance.StrictlyModular (I : Instance) : Prop :=
  ∃ d : ℕ, ∀ rows : Fin I.n → Fin I.m, (I.A.submatrix rows id).det ≠ 0 →
    (I.A.submatrix rows id).det.natAbs = d

end GroupOptimization.GeneralDeltaIP
