import GeneralDeltaChallenges.CliqueBasis
import GeneralDeltaChallenges.CliqueDisplay

/-!
# Lemma 3.8. A spanning clique in a binary space of bounded flag number

`CompleteAt` fixes the labelled clique. Its coordinates have precisely
the complete-graph cut space, and restriction to them is injective on
the whole space (the spanning hypothesis).
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Clique GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

/-- The numerical recurrence of Lemma 3.8. -/
def cliqueBound : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | k+2 => max (503 + cliqueBound (k+1))
      ((66*(k+2) + 8) * 2^(5 + 37*cliqueBound (k+1)))

/-- Incidence form, including the chosen edge labels and parity of
every column. The extra columns are indexed by the complement of the
image of `q`. -/
def IncidenceForm {E : Type} {p : ℕ} (U : Space E) (q : Edge p → E)
    (A : Matrix (Fin p) E (ZMod 2)) : Prop :=
  Shows U A ∧
  (∀ e, A.col (q e) = Pi.single e.val.1 1 + Pi.single e.val.2 1) ∧
  ∀ e, ∑ i, A.col e i = 0

def SpanningClique : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (k p : ℕ) (q : Edge p → E),
    nonregularity U ≤ k → CompleteAt U q →
    (∃ A, IncidenceForm U q A ∧ (∀ B, IncidenceForm U q B → B = A) ∧
      ∃ W : Space (Fin p), finrank (ZMod 2) W ≤ cliqueBound k ∧
        ∀ e, ∃ u ∈ W, ∃ x : Bits (Fin p), A.col e = u + x ∧ (wt x = 0 ∨ wt x = 2)) ∧
      regularDistance U ≤ cliqueBound k

end GroupOptimization.GeneralDeltaIP.Paper.S3
