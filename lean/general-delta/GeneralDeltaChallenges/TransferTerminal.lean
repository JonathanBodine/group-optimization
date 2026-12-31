import GeneralDeltaChallenges.TransferRelay

/-! # Using a singleton column to store or retrieve a signal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Shift (n : ℕ) (T : Type) := Cell n → Bits T → ZMod 2

def singletonAt (P : Data (Rows n Unit) C S T) (c : C) (i : Fin n) :=
  P.jump (.inr ()) c = 1 ∧ ∀ j, P.jump (.inl j) c = 1 ↔ j = i

def bias [Fintype T] (P : Data (Rows n Unit) C S T) (o : Offset (Rows n Unit) T)
    (c : C) : Shift n T := fun x z ↦ value P o x z 0 c

def SingletonReading : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (c : C) (i : Fin n), singletonAt P c i →
    ∀ x z a, value P o x z a c = 0 ↔ sites a i = bias P o c x z + auxValue a

structure Terminal [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (u : Shift n T) (i : Fin n) : Prop where
  load : performs P o (fun x z a b ↦ auxValue b = sites a i + u x z ∧ sites b = sites a)
  read : performs P o (fun x z a b ↦ auxValue b = auxValue a ∧ sites b i = u x z + auxValue a ∧
    ∀ t, t ≠ i → sites b t = sites a t)

def Node : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (c : C) (i : Fin n), singletonAt P c i →
    Terminal P o (bias P o c) i

end GroupOptimization.GeneralDeltaIP.Transfer
