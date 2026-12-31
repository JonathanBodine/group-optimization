import GeneralDeltaChallenges.DisplayBranch

/-! # Selecting a center or two strictly simpler subproblems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

abbrev Rational (n : ℕ) := Submodule ℚ (Fin n → ℚ)
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

def shore (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) (j : Fin k) :=
  univ.filter fun i ↦ home i ∈ wing S u j

def ready (L : Rational n) (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) :=
  ∀ j, S.incident u j → clean L W (↑(shore S home u j))

def fork (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  ¬ clean L W (↑X) ∧ ¬ clean L W (↑X : Set (Fin n))ᶜ

def ForkOrCenter : Prop :=
  ∀ {n b k : ℕ} (L : Rational n) (W : Space n) (S : SignedTree n b k)
    (home : Fin n → Fin b),
    (∃ j, fork L W (branch S home j)) ∨ ∃ u, ready L W S home u

def smaller (L : Rational n) (W : Space n) (X : Set (Fin n)) (pin : Bool) :=
  score (slice L X pin) (slice W X pin) < score L W

def split (L : Rational n) (W : Space n) (X : Finset (Fin n)) (left right : Bool) :=
  cutOrder L (↑X) ≤ 2 + 2*score L W ∧ smaller L W (↑X) left ∧
    smaller L W (↑X : Set (Fin n))ᶜ right

def ForkStep : Prop :=
  ∀ {n : ℕ} {L : Rational n} {W : Space n} {X : Finset (Fin n)} {p q : Bool},
    cutOrder W (↑X) ≤ 2 → fallback L W (↑X) p → fallback L W (↑X : Set (Fin n))ᶜ q →
    split L W X p q

def ForkCost : Prop :=
  ∀ {n : ℕ} (L : Rational n) (X : Set (Fin n)) (p q : Bool),
    codimSum L (cutSum X (slice L X p) (slice L Xᶜ q)) ≤ 2*cutOrder L X

end GroupOptimization.GeneralDeltaIP.DisplayTree
