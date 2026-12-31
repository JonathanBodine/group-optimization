import GeneralDeltaChallenges.PerimeterFill

/-! # Controlling the marks at the two ends of a pair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

def AtEnd (s t : V → ℕ) (A : ℕ) (a z : E → V) (D : E → ℕ)
    (v : Nodes V D) (y : ℕ) :=
  Sum.elim (fun P ↦ t P = y ∧ 1 ≤ s P ∧ s P + 2 ≤ A)
    (fun e ↦ t (a e.1) = y ∧ 1 ≤ s (a e.1) ∧ s (a e.1) + 2 ≤ A ∧
      ((s (a e.1) = s (z e.1) ∧ t (z e.1) = y+1) ∨
      (t (z e.1) = y ∧ 1 ≤ s (z e.1) ∧
       (s (a e.1)+1 = s (z e.1) ∨ s (z e.1)+1 = s (a e.1))))) v

def onEnd (side : Bool) (c : ℕ → Bool) (x : ℕ) := decide (c x ≠ side)

def EndChoice : Prop :=
  ∀ {E V : Type} (s t : V → ℕ) (A : ℕ) (a z : E → V) (D : E → ℕ) (v : Nodes V D)
    (y : ℕ) (f side : Bool), AtEnd s t A a z D v y →
      ∃ c : Bool → ℕ → Bool, (∀ b, Cut A f (c b)) ∧
      (∀ b P, v = Sum.inl P → onEnd side (c b) (s P) = b) ∧
      (∀ b x, (∀ P, v = Sum.inl P → s P ≠ x) → c b x = c false x) ∧
      ∀ b e (j : Fin (D e)), v = Sum.inr ⟨e,j⟩ →
        (t (z e) = y → c b (s (a e)) ≠ c b (s (z e))) ∧
        (t (z e) ≠ y → c b (s (a e)) = false)

def AtEnds : Prop :=
  ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
    (u : PairIndex J → ℕ) (x : PairIndex J → Nodes V D),
    Canvas a z s t A N f → (∀ P Q, s P = s Q → t P = t Q → P = Q) →
    Schedule N u → (∀ i, AtEnd s t A a z D (x i) (u i)) →
      SitePaint a z D (layer s A) x

end GroupOptimization.GeneralDeltaIP.Perimeter
