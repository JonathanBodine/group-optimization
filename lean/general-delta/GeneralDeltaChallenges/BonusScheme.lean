import GeneralDeltaChallenges.TestedClauses

/-! # Nonnegative rewards for conjunctions in a signed system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine

structure Scheme (n m : ℕ) where
  reward : Fin m → ℤ
  forbid : Fin m → Literal (Fin n) → Prop

variable {n m : ℕ} (G : Scheme n m)

def Scheme.input : Value := .pair (.idx n) (.pair (.integerVector G.reward)
  (.vec m fun j => (Numbering.fin n).node.table fun p => .bit (decide (G.forbid j p))))

def paid (j : Fin m) (b : Fin n → Bool) := ∀ i, ¬ G.forbid j (i,b i)

def score (b : Fin n → Bool) := ∑ j, if paid G j b then G.reward j else 0

/-- In each balanced region the forbidden literals for one bonus have a common color. -/
def colors (S : Finset (Fin n)) :=
  ∃ c : Fin n → Bool, ∀ j, ∀ x y : Literal (Fin n), x.1 ∈ S → y.1 ∈ S →
    G.forbid j x → G.forbid j y → (c x.1 == x.2) = (c y.1 == y.2)

def Packable (r : ℕ) :=
  ∀ {k : ℕ} (B : Fin k → Finset (Fin n)), Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, ¬ colors G (B i)) → k ≤ r

def answer (L : Finset (Fin n) → Prop) (a : Reply (Fin n)) :=
  (a.ok → L a.chosen) ∧ ∀ b : Fin n → Bool, L (Tested.bits b) →
    a.ok ∧ score G b ≤ score G (fun i => decide (i ∈ a.chosen))

def Pricing : Prop :=
  ∀ {g d r : ℕ} {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Scheme (n i) (m i)} {L : ∀ i, Finset (Fin (n i)) → Prop},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i => (G i).input) →
    Polynomial.Tests src L → (∀ i, Polynomial.Checkable g d (L i)) →
    (∀ i j, 0 ≤ (G i).reward j) → (∀ i, Packable (G i) r) →
    ∃ b : ∀ i, Reply (Fin (n i)), (∀ i, answer (G i) (L i) (b i)) ∧
      BitData src (fun i => (b i).encode (Numbering.fin (n i)))

end GroupOptimization.GeneralDeltaIP.Stable.Bonus
