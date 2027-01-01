import GeneralDeltaChallenges.Paper5Lattices
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Theorem 5.8. The two possible readings of the default condition

An offer records a finite penalty. Missing offers have infinite penalty.
The pair of witnesses in the uncrossing inequality implements the minimum
over decompositions of the label, since the group is finite.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V G J : Type} [Fintype J] [DecidableEq V] [AddCommGroup G]

structure Terms (V G J : Type) where
  U : J → Finset V
  cost : J → Finset V → G → ℝ → Prop
  slack : J → Finset V → Finset V → ℝ

def Terms.pay (T : Terms V G J) (j : J) (X : Finset V) := T.cost j (X ∩ T.U j)

structure Tables (k : ℕ) (L : Finset (Finset V)) (F : Finset V → ℝ)
    (Z : Set G) (T : Terms V G J) : Prop where
  reward : RealReward L F
  forbidden : 0 ∈ Z
  size : ∀ j, (T.U j).card ≤ k
  nonneg : ∀ j X a p, T.pay j X a p → 0 ≤ p
  unique : ∀ j X a p q, T.pay j X a p → T.pay j X a q → p = q
  empty : ∀ j, T.pay j ∅ 0 0
  uncross : ∀ j A B a b p q, A ∈ L → B ∈ L → T.pay j A a p → T.pay j B b q →
    ∃ c d r s, c + d = a + b ∧ T.pay j (A ∩ B) c r ∧ T.pay j (A ∪ B) d s ∧
      r + s ≤ p + q + T.slack j A B
  budget : ∀ A ∈ L, ∀ B ∈ L, ∑ j, T.slack j A B ≤ F (A ∩ B) + F (A ∪ B) - F A - F B
  block : ∀ X ∈ L, ∀ (a : J → G) (p : J → ℝ),
    (∀ j, T.pay j X (a j) (p j)) → (∑ j, a j) ∈ Z → F X ≤ ∑ j, p j

/-- The default convention used in Paper I, required only on realized patterns. -/
def Defaults (L : Finset (Finset V)) (T : Terms V G J) :=
  ∀ j X, X ∈ L → ∃ a, T.pay j X a 0

def MenuBound (useDefaults : Bool) : Prop :=
  ∀ (g k : ℕ), 1 ≤ g → 1 ≤ k → ∃ b : ℕ,
    ∀ {G V J : Type} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype J]
      (L : Finset (Finset V)) (F : Finset V → ℝ) (Z : Set G) (T : Terms V G J),
      Fintype.card G = g → Tables k L F Z T → (useDefaults = true → Defaults L T) →
      Transversal L F b

def EmptyOnlyFails : Prop := ¬ MenuBound false

def DefaultTransversal : Prop := MenuBound true

end GroupOptimization.GeneralDeltaIP.Paper.S5
