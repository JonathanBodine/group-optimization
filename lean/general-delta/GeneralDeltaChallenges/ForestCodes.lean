import GeneralDeltaChallenges.ForestPattern

/-! # A bounded list of patterns for the columns on shared domains -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def delta (T : Tree V) (A : View → V → ℚ) (R : View → Prop)
    (u v : V) (b₁ b₂ : View → ℚ) (i j : View) :=
  if R i ∧ R j then column T (A i) u v (b₁ i) (b₂ i) -
    column T (A j) u v (b₁ j) (b₂ j) else 0

structure Charts (T : Tree V) (E : Type) where
  A : View → V → ℚ
  R : E → View → Prop
  u : E → V
  v : E → V
  a : E → View → ℚ
  b : E → View → ℚ
  signed : ∀ i t, polarity (A i t)
  left : ∀ e i, polarity (a e i)
  right : ∀ e i, polarity (b e i)
  seen : ∀ e, many (R e)
  missing : ∀ e, (∀ i, R e i) ∨ a e = b e

def Charts.gap (C : Charts T E) (i j : View) (e : E) :=
  delta T C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) i j

def Charts.Close (C : Charts T E) (d : ℕ) :=
  ∀ i j, finrank ℚ (Submodule.span ℚ (Set.range (C.gap i j))) ≤ d

def Charts.Twins (C : Charts T E) (e g : E) :=
  C.R e = C.R g ∧ C.a e = C.a g ∧ C.b e = C.b g ∧ ∀ i j, C.gap i j e = C.gap i j g

def Alphabet : Prop :=
  ∀ {V E : Type} [Fintype V] {d : ℕ} (L : Submodule ℚ (V → ℚ)) (f : E → V → ℚ),
    finrank ℚ L ≤ d → (∀ e, f e ∈ L) →
    (∀ e t, ∃ x : ℤ, |x| ≤ 4 ∧ f e t = (x : ℚ)) →
    ∃ code : E → Fin (9^d), ∀ e g, code e = code g → f e = f g

def codeCount (d : ℕ) := 2^9 * (9^d)^9

def Classify : Prop :=
  ∀ {V E : Type} [Fintype V] {d : ℕ} (T : Tree V) (C : Charts T E),
    C.Close d → ∃ code : E → Fin (codeCount d), ∀ e g, code e = code g → C.Twins e g

def Screen : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (C : Charts T E),
    C.Close d → ∃ H : Finset V, H.card ≤ 4 * codeCount d ∧
      ∀ e, cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e)

end GroupOptimization.GeneralDeltaIP.ForestLift
