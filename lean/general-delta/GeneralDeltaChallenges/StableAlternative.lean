import GeneralDeltaChallenges.Flips
import GeneralDeltaChallenges.GoodPrice

/-! # Integral witnesses to a strict gap at the halfway point -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} [DecidableEq V]

/-- Three times membership in Y off the flipped set, and one
plus membership on the flipped set. -/
def coeff (Y U : Finset V) (i : V) : ℤ :=
  if i ∈ U then (if i ∈ Y then 2 else 1) else if i ∈ Y then 3 else 0

def priced (P : Finset V) (W : ℤ) (p : V → ℤ) : Prop :=
  (∀ i, i ∉ P → p i = 0) ∧ ∀ i, |p i| ≤ 2*W

variable [Fintype V]

def beats (G : Graph V) (A Y U : Finset V) (v : V → ℤ) : Prop :=
  ∀ S ⊆ A, Independent G S → 3 * (∑ i ∈ S, v i) < ∑ i, coeff Y U i * v i

def alternatives (G : Graph V) (A : Finset V) (w : V → ℤ) (Y : Finset V) (K : ℕ) : Prop :=
  ∃ P ⊆ A, P.card ≤ K ∧
    ((∀ S ⊆ A, Independent G S → S ∩ P = Y ∩ P → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i) ∨
      ∃ U p, closed G A Y U ∧ priced P (budget w) p ∧ beats G A Y U (w+p))

def StableAlternative : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, ∀ {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] [Fintype H]
    (G : Graph V) (A : Finset V) (w : V → ℤ) (l : V → H) (Y : Finset V),
    Fintype.card H ≤ g → wins G A w l Y → alternatives G A w Y K

def PriceGap : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (G : Graph V) (A Y U : Finset V) (v : V → ℤ),
    Y ⊆ A → Independent G Y → closed G A Y U → beats G A Y U v → goodPrice G A v Y

end GroupOptimization.GeneralDeltaIP.Stable
