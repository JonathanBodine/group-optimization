import GeneralDeltaIP.Paper3.WallProgramSteps
import GeneralDeltaIP.ForestBallCode.Results
import GroupOptimization.Graphic.GridProgram

/-! # Compilation of the orientation tests and the sign loop -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r h n m : Ω → ℕ}
  {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
  {B : ∀ i, Matrix (Fin (h i)) (Fin (n i)) ℚ}
  {S : ∀ i, Finset (Fin (n i))}

theorem pairCode (a : SP E fun i ↦ .mat (A i)) (b : SP E fun i ↦ .mat (B i))
    (size : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .mat (pairs (A i) (B i)) := by
  refine (a.len.mul b.len).vec fun _ l j ↦ ?_
  have p := (a.len.pull l).gridRow (b.len.pull l) j
  have q := (b.len.pull l).unpackVertex (a.len.pull l) j
  have u := (a.pull l).line p
  have v := (b.pull l).line q
  exact (size.pull l).vector fun _ k p ↦ ((u.pull k).entry p).mulQ ((v.pull k).entry p)

theorem systemCode (b : SP E fun i ↦ .mat (B i)) (size : SP E fun i ↦ .idx (n i))
    (pos : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ .mat (system (B i) (m i)) := by
  have low : SP E (fun i ↦ .mat (Matrix.of fun j : Fin (n i) ↦
      if j.val ≤ m i then (1 : Matrix (Fin (n i)) (Fin (n i)) ℚ).row j else 0)) := by
    refine size.vec fun F l j ↦ ?_
    have yes := (size.identityMatrix.pull l).line j
    have no : SP F (fun i ↦ .rats (0 : Fin (n i.1) → ℚ)) :=
      (size.pull l).vector fun D _ _ ↦ Run.zeroQ D
    refine ((j.le (pos.pull l)).ite yes no).congr fun i ↦ ?_
    change _ = Value.rats (if i.2.val ≤ m i.1 then
      (1 : Matrix (Fin (n i.1)) (Fin (n i.1)) ℚ).row i.2 else 0)
    by_cases e : i.2.val ≤ m i.1 <;> simp [e,Matrix.row]
  exact Run.concat (U := fun i ↦ Fin (n i) → ℚ) (encode := fun _ ↦ Value.rats)
    (x := fun i ↦ (B i).row) (y := fun i (j : Fin (n i)) ↦
      if j.val ≤ m i then (1 : Matrix (Fin (n i)) (Fin (n i)) ℚ).row j else 0) b low

theorem rhsCode (count : SP E fun i ↦ .idx (h i)) (data : SP E fun i ↦ .mask (S i))
    (pos : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ .rats (rhs (h i) (sign (S i)) (m i)) := by
  have first : SP E (fun i ↦ .rats (fun _ : Fin (h i) ↦ (0 : ℚ))) :=
    count.vector fun F _ _ ↦ Run.zeroQ F
  have last : SP E (fun i ↦ .rats (fun j : Fin (n i) ↦
      if j.val ≤ m i then scalar (sign (S i)) j else 0)) := by
    refine data.len.vector fun F l j ↦ ?_
    have s := ((data.pull l).mem j).iteQ (Run.oneQ F).negQ (Run.oneQ F)
    exact ((j.le (pos.pull l)).iteQ s (Run.zeroQ F)).congr fun i ↦ by simp [scalar,sign]
  exact Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat)
    (x := fun i (_ : Fin (h i)) ↦ (0 : ℚ)) (y := fun i (j : Fin (n i)) ↦
      if j.val ≤ m i then scalar (sign (S i)) j else 0) first last

theorem testCode (a : SP E fun i ↦ .mat (A i)) (b : SP E fun i ↦ .mat (B i))
    (data : SP E fun i ↦ .mask (S i)) (pos : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ .bit (decide (trial (rows (A i)) (null (B i)) (sign (S i)) (pins (n i) (m i)))) := by
  have c := pairCode a b data.len
  have u := (systemCode c data.len pos).transposed data.len
  exact (StarCode.inRowsCode u (rhsCode c.len data pos)).iff fun i ↦ linear_trial _ _ _ _

theorem stepCode (a : SP E fun i ↦ .mat (A i)) (b : SP E fun i ↦ .mat (B i))
    (data : SP E fun i ↦ .mask (S i)) (pos : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ .mask (advance (rows (A i)) (null (B i)) (m i) (S i)) := by
  have t := testCode a b data pos
  refine data.len.mask fun _ l j ↦ ?_
  have old := (data.pull l).mem j
  have eq := j.eq (pos.pull l)
  have next := (eq.conj old.neg).disj (eq.neg.conj old)
  exact (((t.pull l).conj old).disj ((t.pull l).neg.conj next)).iff fun i ↦ by
    unfold advance
    split <;> simp_all

theorem sweepCode (a : SP E fun i ↦ .mat (A i)) (b : SP E fun i ↦ .mat (B i))
    (size : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .mask (sweep (rows (A i)) (null (B i)) (n i)) := by
  let state := fun i ↦ sweep (rows (A i)) (null (B i))
  have store : Storage E n (fun i t ↦ .mask (state i t)) (fun _ _ _ ↦ True) :=
    Storage.masks size.idx_time
  have init : SP E (fun i ↦ .mask (state i 0)) := size.empty
  refine size.fold init store fun _ l j current ↦ ?_
  exact stepCode (S := fun i : Steps n ↦ state i.1 i.2.val) (a.pull l) (b.pull l) current j

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
