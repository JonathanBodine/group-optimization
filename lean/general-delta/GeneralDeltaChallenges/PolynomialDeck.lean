import GeneralDeltaChallenges.Proposals
import GeneralDeltaChallenges.PolynomialHits

/-! # A proposal catalogue for bounded-degree set labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-- Optimality within the fiber of a set label. -/
def wins {V H : Type} (G : Graph V) (A : Finset V) (w : V → ℤ)
    (l : Finset V → H) (Y : Finset V) : Prop :=
  Y ⊆ A ∧ Independent G Y ∧ ∀ S ⊆ A, Independent G S →
    l S = l Y → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i

/-- One catalogue covers every label within the order and degree bounds. -/
def Finds (g d : ℕ) {n m : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n))
    (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)) : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (l : Finset (Fin n) → H) (Y : Finset (Fin n)),
    Fintype.card H ≤ g → PolyHit.Degree d l → wins G A (tilt w) l Y →
      ∃ j, (a j).set = Y ∨ goodPrice G A (a j).price Y

def CatalogueCode : Prop :=
  ∀ g d r : ℕ, ∃ (q : ICode) (u e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Pack G A r → let x := input G A w
      Runs q u e (Gain.cost x) x fun out ↦ ∃ m : ℕ, ∃ a : Fin m → Proposal (Fin n),
        Finds g d G A w a ∧ out = catalogue (Numbering.fin n) a

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
