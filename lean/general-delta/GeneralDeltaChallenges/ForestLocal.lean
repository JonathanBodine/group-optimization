import GeneralDeltaChallenges.ForestNormalize

/-! # Signed incidences with fixed surviving endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

def Fixed (T : Tree V) (a z : E → V) (X : E → V → ℚ) :=
  ∀ e v, if v ∈ live T ∧ (v = a e ∨ v = z e) then polarity (X e v) else X e v = 0

def Columns : Prop :=
  ∀ {V E : Type} (T : Tree V) (a z : E → V), (∀ e, a e ≠ z e) →
    ∀ X, Fixed T a z X ↔ ∃ x y, (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
      incidence T a z x y = X

def Adapt : Prop :=
  ∀ {V E : Type} (T : Tree V) (a z : E → V) (r : V → ℚ)
    (x y : E → ℚ), Valid T → (∀ e, polarity (x e)) → (∀ e, polarity (y e)) →
    ∃ x' y', (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
      (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x' e = y' e) ∧
      chart T a z r x' y' = chart T a z r x y

def Install : Prop :=
  ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
    (X : E → V → ℚ), Valid T → (∀ e, a e ≠ z e) → Fixed T a z X →
    ∃ r x y, (∀ t, polarity (r t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
      (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x e = y e) ∧
      Identity T a z P r x y ∧ rows (chart T a z r x y) = rows X

structure Local (T : Tree V) (a z : E → V) (P : Basis T a z) (R : E → View → Prop)
    (L : Submodule ℚ (E → ℚ)) (X : View → E → V → ℚ) (d : ℕ) : Prop where
  valid : Valid T
  root : ∃ o, T.P o = ∅
  links : ∀ e, a e ≠ z e
  signed : ∀ i, Fixed T a z (X i)
  seen : ∀ e, many (R e)
  internal : ∀ e, a e ∈ live T → z e ∈ live T → ∀ i, R e i
  fixed : ∀ t i, R (P.atEdge t) i
  inside : ∀ i, project (rows (X i)) {e | R e i} ≤ project L {e | R e i}
  cost : finrank ℚ L ≤ finrank ℚ (rows (X 0)) + d

def Glue : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (a z : E → V)
    (P : Basis T a z) (R : E → View → Prop) (L : Submodule ℚ (E → ℚ))
    (X : View → E → V → ℚ), Local T a z P R L X d →
    ∃ Y, Fixed T a z Y ∧ distance L (rows Y) ≤ d + joinBound d

end GroupOptimization.GeneralDeltaIP.ForestLift
