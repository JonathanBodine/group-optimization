import GeneralDeltaChallenges.TransferSlots

/-! # Orienting the exchange towards a usable side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def tight (h : State (n+1)) :=
  ∀ i j : Fin n, h i.castSucc ≠ h i.succ → h j.castSucc ≠ h j.succ →
    i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

def flanked (h : State (n+1)) (i : Fin (n+1)) :=
  ∀ j : Fin n, j.castSucc = i ∨ j.succ = i → h j.castSucc ≠ h j.succ

def Orient : Prop :=
  ∀ {n : ℕ} (h : State (n+1)) (i l r : Fin (n+1)),
    l.val+4 = i.val → i.val+4 = r.val → tight h → ¬flanked h i →
      ∃ L : Slots (n+1), L.tip = i ∧ ordered L l r ∧ aligned L h

def Switch : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
    Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
      ∃ i j a b, occupied l r i j ∧ occupied l r a b ∧ moves P o (exchanged l r i j a b)

def FiniteSingle : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ, 4 ≤ b ∧
    ∀ {n : ℕ} {C : Type} (P : Board n Unit C S T) (q : Fin n → C) (h : State (n+1)),
      admissible P → path (road P q) → parity P q h → tight h → ∀ c i, room b i i →
        singletonAt P c i → flanked h i

end GroupOptimization.GeneralDeltaIP.Transfer
