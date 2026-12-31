import GeneralDeltaChallenges.CliqueStars

/-! # The common rational parameters of an ordered subchart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def pattern (n : ℕ) (s u v w d f : ℚ) : Matrix (Axis n) (Axis n) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s) (Matrix.of fun _ _ ↦ u)
    (Matrix.of fun _ _ ↦ v) (Matrix.of fun i j ↦ if i = j then w else if i < j then d else f)

def Uniform (P : Finset ℚ) (n : ℕ) : Prop :=
  ∃ s u v w d f : ℚ, (∃ t, digit s t) ∧ digit u 1 ∧ digit v 1 ∧ digit w 1 ∧
    digit d 0 ∧ digit f 0 ∧ InPalette P (pattern n s u v w d f)

def Extract : Prop :=
  ∀ (P : Finset ℚ) (n : ℕ), 2 ≤ n → ∃ h : ℕ,
    ∀ {α β : Type} {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
      (r : Fin m → α) (q : Fin m → β), InPalette P A → OddStar A a x r q →
      h < m → Uniform P n

def FinitePattern : Prop :=
  ∀ (P : Finset ℚ), ¬ Uniform P (2 * (P.card * P.card + P.card + 2))

end GroupOptimization.GeneralDeltaIP.Clique
