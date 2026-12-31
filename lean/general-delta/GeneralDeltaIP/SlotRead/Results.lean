import GeneralDeltaChallenges.SlotRead
import GeneralDeltaIP.BinaryAdvance.Basic
import GroupOptimization.Tape.Tables
import GroupOptimization.Minimization.Selection

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset GroupSFM GroupSFM.Machine PathCube BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r m : Ω → ℕ}

private theorem testEq {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem contactsCode : ContactsCode := by
  intro Ω E r m k g z p labels vals meet left right
  refine labels.len.vec fun _ l j ↦ ?_
  have x := (labels.pull l).get (i := fun i ↦ i.2) j
  have first := (vals.pull l).get (i := fun i ↦ i.2) j
  refine (labels.len.pull l).vec fun F q t ↦ ?_
  have y := (labels.pull (q.trans l)).get (i := fun i ↦ i.2) t
  have last := (vals.pull (q.trans l)).get (i := fun i ↦ i.2) t
  let key (i : Steps (fun j : Steps m ↦ m j.1)) := (g i.1.1 i.1.2, g i.1.1 i.2)
  let pred (e : Pair k) (i : Steps (fun j : Steps m ↦ m j.1)) :=
    e ∈ (p i.1.1).meet ∧ z i.1.1 i.1.2 - z i.1.1 ((p i.1.1).a e) =
      z i.1.1 i.2 - z i.1.1 ((p i.1.1).b e)
  refine (Run.finiteBranch (E := F) (key := key)
    (body := fun e i ↦ .bit (decide (pred e i))) ?_ ?_).iff fun _ ↦ Iff.rfl
  · intro e
    refine (((x.pull q).eq (Run.const F e.1.val)).conj (y.eq (Run.const F e.2.val))).iff
      fun i ↦ ?_
    exact ⟨fun h ↦ Prod.ext (Fin.ext h.1) (Fin.ext h.2),fun h ↦
      ⟨congrArg (fun e : Pair k ↦ e.1.val) h,congrArg (fun e : Pair k ↦ e.2.val) h⟩⟩
  · intro e
    have a := vals.get (i := fun i ↦ (p i).a e) (left e)
    have b := vals.get (i := fun i ↦ (p i).b e) (right e)
    have ok := testEq (difference (first.pull q) (a.pull (q.trans l)))
      (difference last (b.pull (q.trans l)))
    exact (((meet e).pull (q.trans l)).conj ok).iff fun _ ↦ Iff.rfl

private theorem choices {B : ∀ i, Finset (Fin (m i))}
    {R S : ∀ i, Fin (m i) → Fin (m i) → Prop}
    (mask : SP E (fun i ↦ .mask (B i))) (a : SP E (fun i ↦ grid (R i)))
    (b : SP E (fun i ↦ grid (S i))) :
    SP E (fun i ↦ .mask ((B i).filter (pointsTo (B i) (R i) (S i)))) := by
  refine mask.len.mask fun _ l x ↦ ?_
  have test := (mask.len.pull l).any (R := fun (i : Steps m) q ↦ q ∈ B i.1 ∧
    ∀ j ∈ B i.1, R i.1 j i.2 ∨ S i.1 j q) ?_
  · exact (((mask.pull l).mem x).conj test).iff fun _ ↦ by rw [mem_filter]; rfl
  intro _ t q
  have here := mask.pull (t.trans l)
  refine (here.mem q).conj (Q := fun _ _ ↦ True) ?_
  refine here.len.all fun _ u j ↦ ?_
  have rowA := (a.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) j
  have rowB := (b.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) j
  have left := rowA.get (i := fun i ↦ i.1.1.2) (x.pull (u.trans t))
  have right := rowB.get (i := fun i ↦ i.1.2) (q.pull u)
  exact ((here.pull u).mem j).imp (left.disj right)

private theorem firstOr {C : ∀ i, Finset (Fin (m i))} {d : ∀ i, Fin (m i)}
    (mask : SP E (fun i ↦ .mask (C i))) (idx : SP E (fun i ↦ .idx (d i).val)) :
    SP E (fun i ↦ .idx (if h : (C i).Nonempty then (C i).min' h else d i).val) := by
  have live := (mask.len.any (R := fun i j ↦ j ∈ C i) (fun _ l j ↦ (mask.pull l).mem j)).iff
    (B := fun i ↦ (C i).Nonempty) (fun _ ↦ Iff.rfl)
  refine live.branchOn ?_ (fun _ l ↦ (idx.pull l).congr fun i ↦ by simp [i.property])
  intro F l
  have selected := mask.pull l
  let good (i : {i // (C i).Nonempty}) (j : Fin (m i.1)) :=
    j ∈ C i.1 ∧ ∀ k ∈ C i.1, j ≤ k
  have existsMin (i) : ∃ j, good i j :=
    ⟨(C i.1).min' i.2,min'_mem _ _,fun _ hk ↦ min'_le _ _ hk⟩
  refine (selected.len.selectIndex (R := good) existsMin ?_).congr fun i ↦ ?_
  · intro _ t j
    have all := (selected.len.pull t).all
      (R := fun (i : Steps (fun u : {i // (C i).Nonempty} ↦ m u.1)) k ↦ k ∈ C i.1.1 → i.2 ≤ k)
      (fun _ u k ↦ ((selected.pull (u.trans t)).mem k).imp ((j.pull u).le k))
    exact (((selected.pull t).mem j).conj all).iff fun _ ↦ Iff.rfl
  · have picked := pick_spec (existsMin i)
    have eq : Machine.pick (existsMin i) = (C i.1).min' i.2 :=
      le_antisymm (picked.2 _ (min'_mem _ _)) (min'_le _ _ picked.1)
    rw [eq,dite_eq_left i.property]

theorem copiesCode : CopiesCode := by
  intro Ω E m B R S d mask a b idx
  have candidates := choices mask a b
  refine ((candidates.mem idx).ite idx (firstOr candidates idx)).congr fun i ↦ ?_
  simp only [copies]
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.PathSlots
