import GeneralDeltaChallenges.ForestMatch

/-! # What the differences of shared chart columns determine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def unchanged (T : Tree V) (A : View → V → ℚ) (R : View → Prop)
    (b₁ b₂ : View → ℚ) (x y u v : V) :=
  ∀ i, R i → ∀ j, R j →
    column T (A i) x y (b₁ i) (b₂ i) - column T (A j) x y (b₁ j) (b₂ j) =
    column T (A i) u v (b₁ i) (b₂ i) - column T (A j) u v (b₁ j) (b₂ j)

def Swap : Prop :=
  ∀ {V : Type} (T : Tree V) (D : Set V) (x y u v : V),
    (∀ t ∈ D, mark (T.P x) t + mark (T.P y) t = mark (T.P u) t + mark (T.P v) t) →
    (T.P x ∩ D = T.P u ∩ D ∧ T.P y ∩ D = T.P v ∩ D) ∨
      (T.P x ∩ D = T.P v ∩ D ∧ T.P y ∩ D = T.P u ∩ D)

def Mixed : Prop :=
  ∀ {V : Type} (T : Tree V) (A : View → V → ℚ) (R : View → Prop)
    (b₁ b₂ : View → ℚ) (x y u v : V),
    (∀ i t, polarity (A i t)) → (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
    (∀ i, R i) → ¬ opposite R b₁ b₂ → b₁ ≠ b₂ → unchanged T A R b₁ b₂ x y u v →
    T.P x ∩ disagree A b₁ R = T.P u ∩ disagree A b₁ R

def Transfer : Prop :=
  ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (R : View → Prop)
    (b₁ b₂ : View → ℚ) (x y u v : V),
    (∀ i t, polarity (A i t)) → (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
    ((∀ i, R i) ∨ b₁ = b₂) → unchanged T A R b₁ b₂ x y u v →
    cleanColumn T H A R x y b₁ b₂ → cleanColumn T H A R u v b₁ b₂

end GroupOptimization.GeneralDeltaIP.ForestLift
