import GeneralDeltaIP.PathTestsCode.Columns

namespace GroupOptimization.GeneralDeltaIP.PathPlacement.Tests

open Matrix Finset GroupSFM GroupSFM.Machine BinaryCode PathCube PathTest
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)}
    {A : ∀ i, Finset (Fin (r i))} {j : ∀ i, Fin (n i)}

private theorem marksCode {U : Ω → Type} (enc : ∀ i, U i → Value)
    (o : ∀ i, U i) (a c : ∀ i, Fin (n i) → U i)
    (base : SP E (fun i ↦ enc i (o i)))
    (left : SP E (fun i ↦ .vec (n i) fun j ↦ enc i (a i j)))
    (right : SP E (fun i ↦ .vec (n i) fun j ↦ enc i (c i j))) :
    SP E (fun i ↦ .vec (1+(n i+n i)) fun j ↦ enc i (marks (o i) (a i) (c i) j)) := by
  have pair := Run.concat (U := U) (encode := enc) (x := a) (y := c) left right
  exact Run.concat (U := U) (encode := enc) (x := fun i (_ : Fin 1) ↦ o i)
    (y := fun i ↦ Fin.append (a i) (c i)) ((Run.one E).vec fun _ l _ ↦ base.pull l) pair

theorem startIdx (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (start (j i)).val) :=
  (Run.one E).add idx

theorem finishIdx (size : SP E (fun i ↦ .idx (n i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (finish (j i)).val) :=
  (Run.one E).add (size.add idx)

theorem groupsCode (plan : SP E (fun i ↦ (P i).encode)) :
    SP E (fun i ↦ points (groups (P i))) := by
  refine marksCode (U := fun i ↦ Fin (1+(k i+k i))) (fun _ j ↦ .idx j.val)
    (fun _ ↦ 0) (fun i j ↦ if j ∈ (P i).inner then 0 else start ((P i).group j))
    (fun i j ↦ if j ∈ (P i).inner then 0 else finish ((P i).group j))
    (Run.zero E) ?_ ?_
  · refine plan.fst.fst.len.vec fun F l j ↦ ?_
    have grp := (plan.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have val := startIdx (E := F) (j := fun i ↦ (P i.1).group i.2) grp
    refine (((plan.fst.fst.pull l).mem j).ite (Run.zero F) val).congr fun i ↦ ?_
    split <;> rfl
  · refine plan.fst.fst.len.vec fun F l j ↦ ?_
    have grp := (plan.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have val := finishIdx (E := F) (j := fun i ↦ (P i.1).group i.2) (plan.snd.fst.len.pull l) grp
    refine (((plan.fst.fst.pull l).mem j).ite (Run.zero F) val).congr fun i ↦ ?_
    split <;> rfl

private theorem zeroCode (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ vector (0 : Bits (r i))) := by
  refine mask.len.vec fun F _ _ ↦ ?_
  exact (Run.no F).congr fun _ ↦ by simp

private theorem filterCode (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (R : ∀ i, Fin (n i) → Prop)
    [∀ i j, Decidable (R i j)]
    (test : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (R i j)))) :
    SP E (fun i ↦ matrix (Matrix.of fun j ↦
      if R i j then keep (A i) ((D i).col j) else 0)) := by
  refine test.len.vec fun _ l j ↦ ?_
  have x := kept (j := fun i ↦ i.2) (data.pull l) (mask.pull l) j
  refine (((test.pull l).get (i := fun i ↦ i.2) j).ite x ((zeroCode mask).pull l)).congr
    fun i ↦ ?_
  change _ = vector (if R i.1 i.2 then keep (A i.1) ((D i.1).col i.2) else 0)
  split <;> rfl

theorem insideCode (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ matrix (inside (D i) (P i) (A i))) :=
  transposeCode (filterCode data mask (fun i j ↦ j ∈ (P i).inner) data.snd.fst.fst) mask.len

theorem shiftsCode (b : Bool) (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ matrix (Matrix.of (shifts (D i) (P i) (A i) b))) := by
  let side := fun (s : Bool) i j ↦ if sends (D i) (P i) (A i) b s j
    then keep (A i) ((D i).col j) else 0
  have vals (s) : SP E (fun i ↦ matrix (Matrix.of (side s i))) := by
    refine filterCode data mask (fun i j ↦ sends (D i) (P i) (A i) b s j) ?_
    refine data.fst.snd.fst.vec fun _ l j ↦ ?_
    exact send b s (j := fun i ↦ i.2) (data.pull l) (mask.pull l) j
  exact marksCode (U := fun i ↦ Bits (r i)) (fun _ ↦ vector) (fun _ ↦ 0)
    (side false) (side true) (zeroCode mask) (vals false) (vals true)

end GroupOptimization.GeneralDeltaIP.PathPlacement.Tests
