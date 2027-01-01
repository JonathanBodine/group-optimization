import GeneralDeltaChallenges.Paper3Cells
import GeneralDeltaChallenges.Paper3Clique
import GeneralDeltaChallenges.Shore

/-!
# Theorem 3.14. Uniform triangle displays for specified clique minors
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


def NearTriangle {E : Type} [Fintype E] (U : Space E) (Q : Set E) (b l : ℕ) :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C) (R : Space E),
    TriangleDisplay R t ∧ distance U R ≤ b ∧ Pair.Marked t Q l

def FlagApprox (k : ℕ) :=
  ∃ b l N : ℕ, 1 ≤ l ∧ 4 ≤ N ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
      N ≤ n → nonregularity U ≤ k → Specified U q P → NearTriangle U (Set.range q) b l

/-- Finite, uniform formulation of the sequence conclusion. -/
def FlagExclusion (k : ℕ) :=
  ∀ g : ℕ → ℕ, Monotone g → ∃ a N : ℕ, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → Minimum.Controlled U g → a < regularDistance U →
      ∀ n ≥ N, ¬ HasMinor U (gradient n) ∧ ¬ HasMinor (dual U) (gradient n)

def UniformClique : Prop := ∀ k : ℕ, FlagApprox k ∧ FlagExclusion k

/-- The induction step after releasing a single pin. -/
def Tighten (k : ℕ) :=
  ∃ b l N : ℕ, cliqueBound k ≤ b ∧ 1 ≤ l ∧ 4 ≤ N ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
      N ≤ n → nonregularity U ≤ k → Specified U q P →
      NearTriangle U (Set.range q) (b+1) l → NearTriangle U (Set.range q) b l

def SingletonStart : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (k n : ℕ) (q : Edge n → E),
    nonregularity U ≤ k → CompleteAt U q →
      ∃ R : Space E, TriangleDisplay R id ∧ distance U R ≤ cliqueBound k

def UniformReduction : Prop :=
  SingletonStart ∧ (∀ k, FlagApprox k → FlagExclusion k) ∧
    (UniformClique ↔ ∀ k, Tighten k)

end GroupOptimization.GeneralDeltaIP.Paper.S3
