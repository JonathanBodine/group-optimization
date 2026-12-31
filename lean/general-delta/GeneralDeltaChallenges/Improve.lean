import GeneralDeltaChallenges.Bid
import GeneralDeltaChallenges.PinnedSets

/-! # Improving the guessed price objective without knowing the optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Bid

variable {V : Type} [DecidableEq V] {m : ℕ}

/-- There is no need to predict which patterns can be completed.
Repeated entries and fallback independent sets are allowed. -/
structure Covers (G : Graph V) (A : Finset V) (w : V → ℤ) (P : Finset V)
    (S : Fin m → Finset V) : Prop where
  valid : ∀ j, S j ⊆ A ∧ Independent G (S j)
  dominates : ∀ Y ⊆ A, Independent G Y → ∃ j, S j ∩ P = Y ∩ P ∧
    (∑ i ∈ Y, w i) ≤ ∑ i ∈ S j, w i

def Improve : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    (G : Graph V) (A P Y U : Finset V) (w p c : V → ℤ) (S : Fin m → Finset V),
    Covers G A w P S → priced P (budget w) p → beats G A Y U (w+p) →
    (∀ i ∈ P, c i = coeff Y U i) →
    ∀ Z, Bound w (budget w) P c S Z → beats G A Y U (adjust w Z)

end Bid

end GroupOptimization.GeneralDeltaIP.Stable
