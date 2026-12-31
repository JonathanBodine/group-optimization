import GeneralDeltaIP.SlotList.Basic

/-! # Listing the designs encoded by every guide -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open GroupSFM GroupSFM.Machine Graphic.Grid RosterData
open scoped Classical

private theorem batchCode (dc : DesignsCode)
    {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {j : Ω → Fin (Fintype.card (Mode k))}
    {x : ∀ i, Row k → Fin (s i)} {y : ∀ i, Mark k → Fin (m i)}
    (src : SP E (fun i ↦ input (g i) (T i))) (idx : SP E (fun i ↦ .idx (j i).val))
    (hx : ∀ u, SP E (fun i ↦ .idx (x i u).val))
    (hy : ∀ u, SP E (fun i ↦ .idx (y i u).val)) :
    SP E (fun i ↦ batch (g i) (T i) (build ((Fintype.equivFin (Mode k)).symm (j i)) (x i) (y i))) := by
  refine Run.finiteBranch (key := j)
    (body := fun a i ↦ batch (g i) (T i)
      (build ((Fintype.equivFin (Mode k)).symm a) (x i) (y i))) ?_ ?_
  · exact fun a ↦ (idx.eq (Run.const E a.val)).iff fun _ ↦ Fin.ext_iff.symm
  intro a
  have code := dc src (available ((Fintype.equivFin (Mode k)).symm a) hx hy)
  exact (code false).both (code true)

theorem listAdvice_of (dc : DesignsCode) : ListAdvice := by
  intro Ω E s r n m k g T src
  obtain ⟨rows,rx⟩ := roster (Row k)
  obtain ⟨marks,ry⟩ := roster (Mark k)
  let d := fun i ↦ s i ^ Fintype.card (Row k) * m i ^ Fintype.card (Mark k) *
    Fintype.card (Mode k)
  let G := fun i (j : Fin (d i)) ↦ build ((Fintype.equivFin (Mode k)).symm (col j))
    (rows (s i) (row (row j))) (marks (m i) (col (row j)))
  refine ⟨d,G,?_,?_⟩
  · intro i guide
    obtain ⟨w,x,y,rfl⟩ := complete guide
    refine ⟨pack (pack ((rows (s i)).symm x) ((marks (m i)).symm y))
      ((Fintype.equivFin (Mode k)) w),?_⟩
    simp only [G,row_pack,col_pack,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have ns : SP E (fun i ↦ .idx (s i)) := src.snd.snd.snd.fst.len
  have nm : SP E (fun i ↦ .idx (m i)) := src.snd.snd.fst.len
  have a := power (Fintype.card (Row k)) ns
  have b := power (Fintype.card (Mark k)) nm
  have pair := a.mul b
  have c := Run.const E (Fintype.card (Mode k))
  have count : SP E (fun i ↦ .idx (d i)) := pair.mul c
  refine count.vec fun D l j ↦ ?_
  have both := (pair.pull l).gridRow (c.pull l) j
  have slot := (a.pull l).gridRow (b.pull l) both
  have mark := (b.pull l).unpackVertex (a.pull l) both
  exact batchCode dc (Ω := Steps d) (E := D) (j := fun i ↦ col i.2)
    (s := fun i ↦ s i.1) (m := fun i ↦ m i.1) (r := fun i ↦ r i.1) (n := fun i ↦ n i.1)
    (g := fun i ↦ g i.1) (T := fun i ↦ T i.1)
    (x := fun i ↦ rows (s i.1) (row (row i.2)))
    (y := fun i ↦ marks (m i.1) (col (row i.2)))
    (src.pull l) ((c.pull l).unpackVertex (pair.pull l) j)
    (rx (Ω := Steps d) (n := fun i ↦ s i.1) (j := fun i ↦ row (row i.2)) (ns.pull l) slot)
    (ry (Ω := Steps d) (n := fun i ↦ m i.1) (j := fun i ↦ col (row i.2)) (nm.pull l) mark)

end GroupOptimization.GeneralDeltaIP.PathSlots
