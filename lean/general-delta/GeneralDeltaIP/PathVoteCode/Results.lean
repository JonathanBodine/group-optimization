import GeneralDeltaChallenges.PathClassCode
import GeneralDeltaIP.BinaryAdvance.Basic

/-! # Computing a majority correction and applying it to the inner columns -/

namespace GroupOptimization.GeneralDeltaIP.PathClass

open GroupSFM GroupSFM.Machine Matrix BinaryCode PathPlacement
open scoped Classical

variable {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {E : ∀ i, Finset (Fin (n i))}

private theorem sameCode {x y : ∀ i, Fin (s i) → ZMod 2}
    (hx : SP D (fun i ↦ vector (x i))) (hy : SP D (fun i ↦ vector (y i))) :
    SP D (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference hx hy
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

private theorem selectionCode {j : ∀ i, Fin (n i)}
    (mat : SP D (fun i ↦ matrix (R i)))
    (e : SP D (fun i ↦ .mask (E i))) (key : SP D (fun i ↦ .idx (j i).val)) :
    SP D (fun i ↦ .mask (E i ∩ family (R i) (j i))) := by
  have cols := transposeCode mat e.len
  have ref := cols.get (i := j) key
  refine e.len.mask fun _ l k ↦ ?_
  have current := (cols.pull l).get (i := fun i ↦ i.2) k
  refine (((e.pull l).mem k).conj (sameCode current (ref.pull l))).iff fun i ↦ ?_
  simp only [family,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

private theorem tally (mat : SP D (fun i ↦ matrix (F i)))
    (e : SP D (fun i ↦ .mask (E i))) :
    SP D (fun i ↦ vector (vote (F i) (E i))) := by
  refine mat.len.vec fun H l j ↦ ?_
  have row := (mat.pull l).get (i := fun i ↦ i.2) j
  have yes : SP H (fun i ↦ .mask ((E i.1).filter fun k ↦ F i.1 i.2 k ≠ 0)) := by
    refine (e.len.pull l).mask fun _ q k ↦ ?_
    have bit := (row.pull q).get (i := fun i ↦ i.2) k
    exact (((e.pull (q.trans l)).mem k).conj bit).iff fun _ ↦ by rw [Finset.mem_filter]
  refine ((e.card.pull l).lt ((Run.const H 2).mul yes.card)).iff fun i ↦ ?_
  simp [vote]

theorem voteCode : VoteCode := by
  intro Ω D r n s F R E src e
  have mat := src.fst.snd.snd
  have cols := transposeCode mat e.len
  have fixed : SP D (fun i ↦ matrix (Matrix.of fun j ↦ fixCol (F i) (R i) (E i) j)) := by
    refine e.len.vec fun _ l j ↦ ?_
    have mask := selectionCode (j := fun i ↦ i.2) (src.snd.pull l) (e.pull l) j
    exact difference ((cols.pull l).get (i := fun i ↦ i.2) j) (tally (mat.pull l) mask)
  exact transposeCode fixed mat.len

theorem dataCode_of («calc» : PlanCode) (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {B : ∀ i, Finset (Fin (r i))} {E : ∀ i, Finset (Fin (n i))} {T : Ω → Table t}
    (src : SP D (fun i ↦ PathShift.input (F i) (R i))) (b : SP D (fun i ↦ .mask (B i)))
    (e : SP D (fun i ↦ .mask (E i))) (tab : SP D (fun i ↦ tableIndex t (T i))) :
    SP D (fun i ↦ PathPlacement.input (data t (F i) (R i) (B i) (E i) (T i))
      (plan t (F i) (R i) (B i) (T i))) := by
  have assignment := «calc» t src b tab
  have fixed := voteCode src e
  refine (src.fst.fst.both (src.fst.snd.fst.both (Q := fun _ _ ↦ True) ?_)).both assignment
  refine b.len.vec fun _ l j ↦ ?_
  have old := (src.fst.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have new := (fixed.pull l).get (i := fun i ↦ i.2) j
  refine (e.len.pull l).vec fun _ q k ↦ ?_
  have inner := (assignment.fst.fst.pull (q.trans l)).mem k
  refine (inner.ite ((new.pull q).get (i := fun i ↦ i.2) k)
    ((old.pull q).get (i := fun i ↦ i.2) k)).congr fun i ↦ ?_
  simp only [plan,Finset.mem_filter,Finset.mem_univ,true_and,data,Matrix.of_apply]
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.PathClass
