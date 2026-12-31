import GeneralDeltaChallenges.ForestVote

/-! # Endpoint columns and the space of terminal corrections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def mark (S : Set V) (t : V) : ℚ := if t ∈ S then 1 else 0

def term (a : V → ℚ) (S : Set V) (x : ℚ) := fun t ↦ a t * x * mark S t

def column (T : Tree V) (a : V → ℚ) (u v : V) (x y : ℚ) :=
  term a (T.P u) x + term a (T.P v) y

def correction (T : Tree V) (H : Finset V) (a : V → ℚ) :=
  Submodule.span ℚ ((fun t ↦ term a (T.P t) 1) '' (H : Set V))

def FitsOne (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u : V) (b : View → ℚ) :=
  ∃ x, polarity x ∧ ∀ i, R i →
    term (chooseRow A f) (T.P u) x - term (A i) (T.P u) (b i) ∈
      correction T H (chooseRow A f) ⊔ correction T H (A i)

def Fits (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ) :=
  ∃ x y, polarity x ∧ polarity y ∧ ∀ i, R i →
    column T (chooseRow A f) u v x y - column T (A i) u v (b₁ i) (b₂ i) ∈
      correction T H (chooseRow A f) ⊔ correction T H (A i)

def opposite (R : View → Prop) (b₁ b₂ : View → ℚ) :=
  (∀ i, R i) ∧ (∀ i, b₂ i = -b₁ i)

def cleanColumn (T : Tree V) (H : Finset V) (A : View → V → ℚ)
    (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ) :=
  if opposite R b₁ b₂ then
    T.blocks H (T.arm u v ∩ disagree A b₁ R) ∧
    T.blocks H (T.arm v u ∩ disagree A b₁ R)
  else
    T.blocks H (T.P u ∩ disagree A b₁ R) ∧
    T.blocks H (T.P v ∩ disagree A b₂ R)

def AlignOne : Prop :=
  ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u : V) (b : View → ℚ),
    T.Regions H f → (∀ i t, polarity (A i t)) → many R → (∀ i, polarity (b i)) →
    T.blocks H (T.P u ∩ disagree A b R) → FitsOne T H A f R u b

def AlignOpposite : Prop :=
  ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
    T.Regions H f → (∀ i t, polarity (A i t)) → opposite R b₁ b₂ →
    (∀ i, polarity (b₁ i)) → cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂

def Align : Prop :=
  ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
    T.Regions H f → (∀ i t, polarity (A i t)) → many R →
    (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
    cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂

end GroupOptimization.GeneralDeltaIP.ForestLift
