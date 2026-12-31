import GeneralDeltaIP.FlowPartition.Cover
import GroupOptimization.RAM.Selection

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}


def Side.info (D : Side J) : Value :=
  .pair (.mask D.S) (.pair (.mask D.own) (J.keys D.w))

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}

omit [AddCommGroup G] in
theorem slotCode {n : Ω → ℕ} {P : ∀ i, Path (n i)} {A : ∀ i, Finset (Fin (n i))}
    (path : SP E (fun i ↦ .integerMatrix (pathMatrix (P i)))) (a : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ .mask (slots (P i) (A i))) := by
  refine path.len.mask fun _ l j ↦ ?_
  have row := (path.pull l).get (i := fun i ↦ i.2) j
  refine (row.len.any (R := fun (i : Steps (fun _ : Ω ↦ 3)) k ↦ k ∈ A i.1 ∧ pathMatrix (P i.1) i.2 k ≠ 0) ?_).iff
    fun i ↦ by rw [slots,mem_filter,and_iff_right (mem_univ _)];rfl
  intro H r k
  have mem := (a.pull (r.trans l)).mem (i := fun i ↦ i.2) k
  exact (mem.conj (((row.pull r).entry k).eqQ (Run.zeroQ H)).neg).iff
    fun _ ↦ by simp

omit [AddCommGroup G] in
theorem sideCode (path : SP E (fun i ↦ paths (K i).A))
    (a : SP E (fun i ↦ .mask (S i))) (z : SP E (fun i ↦ (K i).keys (w i))) :
    SP E (fun i ↦ (side (K i) (S i) (w i)).info) := by
  refine a.both ((path.len.mask ?_).both z)
  intro F l j
  have h := slotCode (P := fun i : Steps (fun i ↦ (K i).s) ↦ (K i.1).A i.2)
    ((path.pull l).get (i := fun i ↦ i.2) j) (a.pull l)
  exact ((Run.const F 2).le h.card).iff fun _ ↦ by simp [side]

theorem complCode {n : Ω → ℕ} {A : ∀ i, Finset (Fin (n i))}
    (a : SP E (fun i ↦ .mask (A i))) : SP E (fun i ↦ .mask (A i)ᶜ) :=
  a.len.mask fun _ l j ↦ ((a.pull l).mem (i := fun i ↦ i.2) j).neg.iff fun _ ↦ mem_compl.symm

omit [AddCommGroup G] in
theorem otherCode (a : SP E (fun i ↦ (D i).info)) : SP E (fun i ↦ (D i).other.info) :=
  (complCode a.fst).both ((complCode a.snd.fst).both a.snd.snd)

omit [AddCommGroup G] in
theorem pathCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info)) :
    SP E (fun i ↦ paths (D i).path) := by
  refine data.fst.fst.len.vec fun _ l j ↦ ?_
  have m := (data.fst.fst.pull l).get (i := fun i ↦ i.2) j
  have slot := slotCode (P := fun i : Steps (fun i ↦ (K i).s) ↦ (K i.1).A i.2) m (a.fst.pull l)
  refine m.len.vec fun _ h k ↦ ?_
  have yes := (slot.pull h).mem (i := fun i ↦ i.2) k
  have row := (m.pull h).get (i := fun i ↦ i.2) k
  refine row.len.vector fun F u v ↦ ?_
  refine ((yes.pull u).ite ((row.pull u).entry v) (Run.zeroQ F)).congr fun i ↦ ?_
  simp only [pathMatrix,Side.path,Matrix.of_apply]
  split <;> simp [Terminals.pin]

omit [AddCommGroup G] in
theorem allowCode {j : ∀ i, Fin (K i).s}
    (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info))
    (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask ((D i).allow (j i))) := by
  have sl := slotCode (P := fun i ↦ (K i).A (j i)) (data.fst.fst.get (i := j) key) a.fst
  have own := a.snd.fst.mem (i := j) key
  have menu := data.fst.snd.get (i := j) key
  have anchor := a.snd.snd.get (i := j) key
  have old := (menu.get (i := fun i ↦ (D i).w (j i)) anchor).fst
  refine menu.len.mask fun _ l k ↦ ?_
  have x := ((menu.pull l).get (i := fun i ↦ i.2) k).fst
  have lock := (own.neg.pull l).imp (k.eqFin (anchor.pull l))
  have holds := x.len.all (R := fun i t ↦ t ∉ slots ((K i.1).A (j i.1)) (D i.1).S →
      ((K i.1).T (j i.1)).q i.2 t = ((K i.1).T (j i.1)).q ((D i.1).w (j i.1)) t) ?_
  · exact (lock.conj holds).iff fun _ ↦ by simp [Side.allow]
  intro _ h t
  have off := (sl.pull (h.trans l)).mem (i := fun i ↦ i.2) t
  exact (off.neg.imp (((x.pull h).entry t).eqQ ((old.pull (h.trans l)).entry t))).iff
    fun _ ↦ by simp

end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables
