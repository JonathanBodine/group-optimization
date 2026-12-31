import GeneralDeltaChallenges.RailStrands
import GeneralDeltaChallenges.ReadoutDiagonal

/-! # An exact encoding of the mark variables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Marks (p : ℕ) := Fin p → Bits (Fin 3)

def valid [Fintype J] (P : J → Bits (Rim n)) (g : F → Bool → Rim n)
    (A : Set J) (z : Bits J) :=
  (∀ j ∈ A, z j = 0) ∧
    ∀ i, SquareTest.transpose P z (g i false) = SquareTest.transpose P z (g i true)

def letter (e : Equiv.Perm (Fin 3)) (m : Bits (Fin 3)) (b : Bool) (a : Fin 3) :=
  if b then Readout.bottom m a else Readout.top m (e a)

structure Decoder [Fintype J] (P : J → Bits (Rim n)) (f : Node p → Rim n)
    (g : F → Bool → Rim n) (A : Set J) (unit : Fin p → Fin 3 → J)
    (enc : Marks p → Bits J) (e : Equiv.Perm (Fin 3)) : Prop where
  includes : ∀ z, valid P g A (enc z)
  covers : ∀ x, valid P g A x → ∃ z, enc z = x
  units : ∀ z i a, enc z (unit i a) = z i a
  labels : ∀ z i, (∀ j, i < j → z j = 0) → ∀ b a,
    SquareTest.transpose P (enc z) (f (i,b,a)) = letter e (z i) b a

def display [Fintype J] (P : J → Bits (Rim n)) (f : Node p → Rim n)
    (enc : Marks p → Bits J) (x : Fin p → LadderInput) :
    Bits (Fin p × LadderLabel) :=
  let z := enc (fun i ↦ (x i).1)
  fun y ↦
    let i := y.1
    let v := (x i).2
    Sum.elim (x i).1 (Sum.elim
      (fun e ↦ v (e.1,e.2.castSucc) + v (e.1,e.2.succ))
      (Sum.elim (fun j ↦ v (false,j) + v (true,j))
        (fun t ↦ v t + SquareTest.transpose P z (f (i,t))))) y.2

def Extract : Prop :=
  ∀ {J F : Type} [Fintype J] {n p : ℕ} {P : J → Bits (Rim n)} {f : Node p → Rim n}
    {g : F → Bool → Rim n} {A : Set J} {unit : Fin p → Fin 3 → J}
    {enc : Marks p → Bits J} {e : Equiv.Perm (Fin 3)},
    network f g → Decoder P f g A unit enc e → extracts (attached P) (display P f enc)

def Count : Prop :=
  ∀ {J F : Type} [Fintype J] {n p k : ℕ} {P : J → Bits (Rim n)} {f : Node p → Rim n}
    {g : F → Bool → Rim n} {A : Set J} {unit : Fin p → Fin 3 → J}
    {enc : Marks p → Bits J} {e : Equiv.Perm (Fin 3)},
    network f g → Decoder P f g A unit enc e → limited (attached P) k → p ≤ k

end GroupOptimization.GeneralDeltaIP.RailRead
