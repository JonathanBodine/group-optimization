import GeneralDeltaChallenges.ExchangeMoves

/-! # Restricting a two-way line to a finite interval -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def positions (d : ℤ) (i : Fin n) := d + i.val

def portion (A : Data R C S T) (p : ℤ → R) (e : E → R) (d : ℤ) (n : ℕ) :
    Board n E C S T :=
  sub A (Sum.elim (p ∘ positions d) e) id

def columns (q : ℤ → C) (d : ℤ) (n : ℕ) : Fin n → C := q ∘ positions d

def Section : Prop :=
  ∀ {R C S T E : Type} (A : Data R C S T) (p : ℤ → R) (q : ℤ → C) (e : E → R),
    admissible A → line A p q → ∀ d n, admissible (portion A p e d n) ∧
      path (road (portion A p e d n) (columns q d n))

def Window : Prop :=
  ∀ (b : ℕ) (x y : ℤ), x ≤ y → ∃ (d : ℤ) (n : ℕ) (i j : Fin (n+1)),
    positions d i = x ∧ positions d j = y ∧ room b i j

def Middle : Prop :=
  ∀ {n : ℕ} (h : Fin n → Prop) (i k : Fin n), i.val+1 < k.val → h i → h k →
    ∀ l : Fin n, l.val+1 = i.val →
    (∃ a b, l ≤ a ∧ a < b ∧ b < k ∧ h a ∧ h b ∧ ∀ t, a < t → t < b → ¬h t) ∨
      ∃ j, i < j ∧ j < k ∧ ∀ t, l ≤ t → t ≤ j → t ≠ i → ¬h t

def FiniteContact : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ,
    ∀ {n : ℕ} {C : Type} (P : Board n Empty C S T) (q : Fin n → C),
      admissible P → path (road P q) → ∀ (c : C) (i j : Fin (n+1)),
      room b i j → hit P c i → hit P c j → j.val ≤ i.val+1

end GroupOptimization.GeneralDeltaIP.Exchange
