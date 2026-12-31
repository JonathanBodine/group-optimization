import GeneralDeltaChallenges.TransferTerminal

/-! # Transmitting signals between a terminal and a distant site -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def writeSlot (u : Shift n T) (i j : Fin n) : Rule (Rows n Unit) T :=
  fun x z a b ↦ auxValue b = sites a j + u x z ∧ sites b j = sites a j ∧ fixed i j a b

def readSlot (u : Shift n T) (i j : Fin n) : Rule (Rows n Unit) T :=
  fun x z a b ↦ auxValue b = auxValue a ∧ sites b j = u x z + auxValue a ∧ fixed i j a b

def Access : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (i j : Fin n),
    Relays P o h → Terminal P o u i → h i = h j →
    performs P o (writeSlot u i j) ∧ performs P o (readSlot u i j)

structure Slots (n : ℕ) where
  far : Fin n
  mid : Fin n
  near : Fin n
  tip : Fin n
  across : Fin n
  store : Fin n

def ordered (L : Slots n) (l r : Fin n) :=
  (l ≤ L.far ∧ L.far < L.mid ∧ L.mid < L.near ∧ L.near < L.tip ∧
    L.tip < L.across ∧ L.across < L.store ∧ L.store ≤ r) ∨
  (l ≤ L.store ∧ L.store < L.across ∧ L.across < L.tip ∧ L.tip < L.near ∧
    L.near < L.mid ∧ L.mid < L.far ∧ L.far ≤ r)

def aligned (L : Slots n) (h : State n) :=
  h L.far = h L.mid ∧ h L.mid = h L.near ∧ h L.near = h L.tip ∧ h L.across = h L.store

def inspect (L : Slots n) (k : ZMod 2) (a : Cell n) : Registers :=
  ⟨sites a L.far+k,sites a L.mid+k,sites a L.near+k,
    sites a L.across+k,sites a L.store+k,auxValue a⟩

def execute [Fintype T] (P : Data (Rows n Unit) C S T) (o : Offset (Rows n Unit) T)
    (u : Shift n T) (L : Slots n) (l r : Fin n) (f : Step) :=
  performs P o (fun x z a b ↦ inspect L (u x z) b = f (inspect L (u x z) a) ∧ fixed l r a b)

def Implement : Prop :=
  ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
    Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
      Operations (execute P o u L l r) (h L.near + h L.across)

end GroupOptimization.GeneralDeltaIP.Transfer
