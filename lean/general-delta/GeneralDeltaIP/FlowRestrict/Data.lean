import GeneralDeltaIP.FlowRestrict.Restore
import GeneralDeltaIP.FlowPartition.Numbers

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

def Rule.data (e : Fin g ≃ G) (C : Rule J) : Value :=
  .pair (.mask C.F) (.pair (.vec J.s fun j ↦ .mask (C.U j))
    (.pair (.labels e C.π) (.pair (.groupIndex e C.σ) (.rat C.T))))

omit [AddCommGroup G] in
theorem moveCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ .idx (j i).val))
    (b : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .integerVector ((K i).move (j i) (x i))) := by
  have row := data.fst.snd.get (i := j) a
  have y := (row.get (i := x) b).fst
  have z := (row.get (i := fun i ↦ (K i).x (j i)) (data.snd.fst.get (i := j) a)).fst
  refine y.len.vector fun _ l v ↦ ?_
  exact (((y.pull l).entry v).subQ ((z.pull l).entry v)).congr fun _ ↦ by simp [Instance.move]

omit [AddCommGroup G] in
theorem contribCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ .idx (j i).val))
    (b : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .integerVector ((K i).contrib (j i) (x i))) := by
  have row := moveCode (x := x) data a b
  have path := data.fst.fst.get (i := j) a
  refine data.snd.snd.fst.fst.snd.len.vector fun _ l v ↦ ?_
  simp only [Instance.contrib,emit,Finset.sum_apply,Int.cast_sum]
  refine (row.pull l).len.sumQ fun _ h k ↦ ?_
  have coeff := (row.pull (h.trans l)).entry k
  have val := ((path.pull (h.trans l)).get (i := fun i ↦ i.2) k).entry (v.pull h)
  exact (coeff.mulQ val).congr fun _ ↦ by simp [pathMatrix]

omit [AddCommGroup G] in
theorem weightCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ .idx (j i).val))
    (b : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .rat ((K i).weight (j i) (x i))) := by
  have row := data.fst.snd.get (i := j) a
  have now := row.get (i := x) b
  have old := row.get (i := fun i ↦ (K i).x (j i)) (data.snd.fst.get (i := j) a)
  have quote := data.snd.snd.fst
  have diff := quote.fst.fst.mulQ (now.snd.snd.subQ old.snd.snd)
  have loss := quote.snd.fst.snd.entry a
  have price := quote.fst.snd.dot (contribCode (x := x) data a b)
  exact ((diff.subQ price).addQ (loss.addQ loss)).congr fun i ↦
    by simp [Instance.weight,dotProduct,two_mul]

omit [AddCommGroup G] in
theorem boxCode (D : ℕ) (data : SP E (fun i ↦ (K i).input e))
    (h : SP E (fun i ↦ (C i).data e)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (box D (C i) (j i))) := by
  have allowed := h.snd.fst.get (i := j) a
  refine (data.fst.snd.get (i := j) a).len.mask fun F l b ↦ ?_
  have row := moveCode (K := fun i : Steps (fun i ↦ ((K i).T (j i)).size) ↦ K i.1)
    (j := fun i ↦ j i.1) (x := fun i ↦ i.2) (data.pull l) (a.pull l) b
  refine (row.len.all (R := fun i t ↦ |(K i.1).move (j i.1) i.2 t| ≤ (D : ℤ) ∧
    (t ∉ (C i.1).U (j i.1) → (K i.1).move (j i.1) i.2 t = 0)) ?_).iff
    fun _ ↦ by simp [box,forall_and]
  intro L u t
  have k := (row.pull u).entry t
  have mem := (allowed.pull (u.trans l)).mem (i := fun i ↦ i.2) t
  exact ((k.absQ.leQ (Run.const L D).castQ).conj (mem.neg.imp (k.eqQ (Run.zeroQ L)))).iff
    fun _ ↦ by simp only [← Int.cast_abs,← Int.cast_natCast (R := ℚ),Int.cast_le,Int.cast_eq_zero]

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
