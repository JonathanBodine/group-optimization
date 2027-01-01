import GeneralDeltaIP.Paper6.PartitionLock

/-! # Computing the modified implication graph using class numbers -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions

open Finset Matrix Function Binary Block
open GroupSFM GroupSFM.Machine BinaryCode RecoverRegular
open scoped Classical

variable {n m d : ℕ} {U : Space n} {K S X : Finset (Fin n)} {p q : Fin n → Fin n}
  {B C : Mat n} {b : Bool}

variable {Ω : Type} {E : Env Ω} {N : Ω → ℕ}
  {P Q : ∀ i, Fin (N i) → Fin (N i)} {A H : ∀ i, Mat (N i)}
  {J D : ∀ i, Finset (Fin (N i))} {x y : ∀ i, Fin (N i)}

theorem classCode (part : SP E (fun i ↦ classes (P i)))
    (a : SP E (fun i ↦ .idx (x i).val)) (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (P i (x i) = P i (y i)))) :=
  ((part.get (i := x) a).eq (part.get (i := y) b)).iff fun _ ↦ Fin.val_inj

theorem lockedCode (data : SP E (fun i ↦ matrix (A i))) (pred : SP E (fun i ↦ matrix (H i)))
    (part : SP E (fun i ↦ classes (P i))) :
    SP E (fun i ↦ matrix (lock (P i) (A i) (H i))) := by
  refine data.len.vec fun _ l a ↦ (data.len.pull l).vec fun _ t b ↦ ?_
  have test := classCode (part.pull (t.trans l)) (a.pull t) b
  have orig := (((data.pull l).get (i := fun i ↦ i.2) a).pull t).get (i := fun i ↦ i.2) b
  have new := (((pred.pull l).get (i := fun i ↦ i.2) a).pull t).get (i := fun i ↦ i.2) b
  refine (test.ite orig.neg new).congr fun i ↦ ?_
  simp only [lock,of_apply]
  split
  · apply congrArg Value.bit
    apply decide_eq_decide.mpr
    exact (show ∀ z : ZMod 2, ¬ z ≠ 0 ↔ z + 1 ≠ 0 by decide) _
  rfl

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
