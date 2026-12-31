import GeneralDeltaChallenges.TransferSteps

/-! # Copying along links with a fixed extra value -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Cell (n : ℕ) := Bits (Rows n Unit)

def auxValue (a : Cell n) := a (.inr ())

def betweenSites (i j t : Fin n) := (i ≤ t ∧ t ≤ j) ∨ (j ≤ t ∧ t ≤ i)

def fixed (i j : Fin n) (a b : Cell n) :=
  ∀ t, ¬betweenSites i j t → sites b t = sites a t

def relay (h : State n) (i j : Fin n) (a b : Cell n) :=
  auxValue b = auxValue a ∧ sites b i = sites a i ∧
    sites b j = sites a i + (h i + h j)*auxValue a ∧ fixed i j a b

def Relays [Fintype T] (P : Data (Rows n Unit) C S T) (o : Offset (Rows n Unit) T)
    (h : State n) :=
  ∀ i j, performs P o (fun _ _ ↦ relay h i j)

def Along : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (h : State n),
    (∀ i j : Fin n, (i.val+1 = j.val ∨ j.val+1 = i.val) →
      performs P o (fun _ _ ↦ relay h i j)) → Relays P o h

def parity (P : Board n Unit C S T) (q : Fin n → C) (h : State (n+1)) :=
  ∀ j : Fin n, h j.castSucc + h j.succ = P.jump (.inr ()) (q j)

def LinkMove : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Unit C S T)
    (q : Fin n → C) (h : State (n+1)), path (road P q) → parity P q h →
    ∀ i j : Fin (n+1), (i.val+1 = j.val ∨ j.val+1 = i.val) →
      performs P (start P q) (fun _ _ ↦ relay h i j)

def Route : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Unit C S T)
    (q : Fin n → C) (h : State (n+1)), path (road P q) → parity P q h →
    Relays P (start P q) h

end GroupOptimization.GeneralDeltaIP.Transfer
