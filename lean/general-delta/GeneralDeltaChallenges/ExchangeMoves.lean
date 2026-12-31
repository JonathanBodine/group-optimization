import GeneralDeltaChallenges.ConsolePark
import GeneralDeltaChallenges.AlignmentLocal

/-! # Two and three contacts with the same column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def hit (P : Board n Empty C S T) (c : C) (i : Fin (n+1)) :=
  P.jump (.inl i) c = 1

def Reread : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (x : Bits R) (z : Bits T) (a b : Bits R) (c : C) (i j : R), i ≠ j →
    P.jump i c = 1 → P.jump j c = 1 → value P o x z a c = 0 → value P o x z b c = 0 →
    (∀ r, P.jump r c = 1 → r ≠ i → r ≠ j → b r = a r) → a i + b i = a j + b j

def Slide : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
    (q : Fin n → C), path (road P q) → ∀ (i j : Fin (n+1)), i ≤ j →
    performs P (start P q) (fun _ _ a b ↦ sites b i = sites a j ∧
      ∀ t, t < i ∨ j ≤ t → sites b t = sites a t)

def Triple : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
    (q : Fin n → C), path (road P q) → ∀ (c : C) (i j k : Fin (n+1)), i < j → j < k →
    hit P c i → hit P c j → hit P c k → (∀ t, i < t → t < j → ¬hit P c t) →
    moves P (start P q) (exchanged i k i j i j)

def Pair : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
    (q : Fin n → C), path (road P q) → ∀ (c : C) (l i j k : Fin (n+1)), l < i → i < j → j < k →
    hit P c i → hit P c k → (∀ t, l ≤ t → t ≤ j → t ≠ i → ¬hit P c t) →
    moves P (start P q) (exchanged l k i j l i)

end GroupOptimization.GeneralDeltaIP.Exchange
