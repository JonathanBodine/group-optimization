import GeneralDeltaIP.Paper6.PartitionLoop

/-! # Strongly polynomial code for a full round of merges -/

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

theorem mergedCode (part : SP E (fun i ↦ classes (P i))) (masks : SP E (fun i ↦ .mask (D i)))
    (a : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ classes (merge (P i) (↑(D i)) (x i))) := by
  have use := part.get (i := x) a
  refine part.len.vec fun _ l j ↦ ?_
  refine (((masks.pull l).mem j).ite (use.pull l)
    ((part.pull l).get (i := fun i ↦ i.2) j)).congr fun i ↦ ?_
  simp only [merge,mem_coe]
  split <;> rfl

variable {L : Roster (limit b)}

theorem stepCode (ls : Lists L) (data : SP E (fun i ↦ matrix (A i)))
    (marks : SP E (fun i ↦ .mask (J i))) (base : SP E (fun i ↦ classes (Q i)))
    (part : SP E (fun i ↦ classes (P i))) :
    SP E (fun i ↦ classes (step L (A i) (J i) (Q i) (P i))) := by
  have table := ls.code data part
  let R := fun i j ↦ passes (J i) b (Q i) (P i) (L.table (A i) (P i) j)
  have check := table.len.any (R := R) fun _ l j ↦
    passesCode b (marks.pull l) (base.pull l) (part.pull l) ((table.pull l).get (i := fun i ↦ i.2) j)
  refine check.branchOn ?_ ?_
  · intro F l
    have idx : SP F (fun i ↦ .idx (Machine.pick i.property).val) :=
      (table.len.pull l).selectIndex (fun i ↦ i.property) fun _ t j ↦
        passesCode b (marks.pull (t.trans l)) (base.pull (t.trans l)) (part.pull (t.trans l))
          ((table.pull (t.trans l)).get (i := fun i ↦ i.2) j)
    have masks := (table.pull l).get (i := fun i ↦ Machine.pick i.property) idx
    have a : SP F (fun i ↦ .idx (Machine.pick (pick_spec i.property).2).val) :=
      (part.len.pull l).selectIndex (fun i ↦ (pick_spec i.property).2) fun _ t z ↦
        startCode (part.pull (t.trans l)) (masks.pull t) z
    exact (mergedCode (part.pull l) masks a).congr fun i ↦ by rw [step,dite_eq_left i.property]
  intro F l
  exact (part.pull l).congr fun i ↦ by rw [step,dite_eq_right i.property]

theorem loopCode (ls : Lists L) (data : SP E (fun i ↦ matrix (A i)))
    (marks : SP E (fun i ↦ .mask (J i))) (base : SP E (fun i ↦ classes (Q i))) :
    SP E (fun i ↦ classes (loop L (A i) (J i) (Q i) (Q i) (N i))) := by
  let seq := fun i ↦ loop L (A i) (J i) (Q i) (Q i)
  let v := fun i j ↦ classes (seq i j)
  have store : Storage E N v (fun _ _ _ ↦ True) := by
    constructor
    · have size := base.len.idx_time
      refine ((((size.mul size).add size).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
      simp only [v,classes,Value.words]
      have le : ∑ j, ((seq i.1 i.2.val j).val + 1) ≤ N i.1 * N i.1 := by
        simpa using (Finset.sum_le_sum (s := univ)
          (f := fun j ↦ (seq i.1 i.2.val j).val + 1)
          (g := fun _ ↦ N i.1) (fun j _ ↦ (seq i.1 i.2.val j).isLt))
      omega
    · refine (GroupSFM.Machine.Small.const 0).mono fun i ↦ ?_
      simp only [v,classes,Value.width,Finset.sup_le_iff]
      exact fun _ _ ↦ le_rfl
  refine base.len.fold (s := v) base store fun F l _ here ↦ ?_
  exact stepCode (Ω := Steps N) (P := fun i ↦ seq i.1 i.2.val) ls (data.pull l) (marks.pull l) (base.pull l) here

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
