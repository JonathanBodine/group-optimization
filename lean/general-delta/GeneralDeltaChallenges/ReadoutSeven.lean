import GeneralDeltaChallenges.ReadoutFlags

/-! # The seven readings in the cycle and ladder tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def seven (x : Bits (Fin 3)) : Bits (Fin 7) :=
  ![x 0,x 1,x 2,x 0 + x 1,x 1 + x 2,x 0 + x 2,x 0 + x 1 + x 2]

def Seven : Prop := obstructs seven

abbrev CycleLabel := Fin 2 ⊕ Fin 4 ⊕ Fin 4
abbrev CycleInput := Bits (Fin 2) × Bits (Fin 4)

def cycle (w : CycleInput) : Bits CycleLabel :=
  let m := w.1
  let x := w.2
  Sum.elim m (Sum.elim
    ![x 0+x 1,x 1+x 2,x 2+x 3,x 3+x 0]
    ![x 0+m 0+m 1,x 1+m 1,x 2+m 0,x 3])

def Cycle : Prop := extracts cycle seven

abbrev LadderLabel := Fin 3 ⊕ (Bool × Fin 2) ⊕ Fin 3 ⊕ (Bool × Fin 3)
abbrev LadderInput := Bits (Fin 3) × Bits (Bool × Fin 3)

def top (m : Bits (Fin 3)) : Bits (Fin 3) := ![m 0,m 1,m 0+m 1]
def bottom (m : Bits (Fin 3)) : Bits (Fin 3) := ![m 2,0,m 2]

def ladder (p : Equiv.Perm (Fin 3)) (w : LadderInput) : Bits LadderLabel :=
  let m := w.1
  let x := w.2
  Sum.elim m (Sum.elim
    (fun e ↦ x (e.1,e.2.castSucc) + x (e.1,e.2.succ))
    (Sum.elim (fun j ↦ x (false,j) + x (true,j))
      (fun v ↦ x v + if v.1 then bottom m v.2 else top m (p v.2))))

def Middle : Prop :=
  ∀ p : Equiv.Perm (Fin 3), p 1 = 2 → extracts (ladder p) seven

def Outer : Prop :=
  ∀ p : Equiv.Perm (Fin 3), p 1 ≠ 2 → extracts (ladder p) seven

def CycleBad : Prop := obstructs cycle

def LadderBad : Prop :=
  ∀ p : Equiv.Perm (Fin 3), obstructs (ladder p)

end GroupOptimization.GeneralDeltaIP.Readout
