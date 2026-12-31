import GeneralDeltaChallenges.ShoreProcess
import GeneralDeltaIP.DisplayProduct.Recursion
import GeneralDeltaIP.FiberCode.Branch

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset DisplayTree
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {P Q : Gain.Encoding}

private theorem leafProcess (run : Process P Q) : Process (leaf P) (leaf Q) := by
  intro Ω src z n L units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  have test : Binary src (fun i ↦ .bit (decide (0 < n i))) :=
    Binary.map seed size fun E d ↦ (Run.zero E).lt d
  have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
  apply bitRun_iff.mpr
  refine Procedure.branch test ?_ ?_
  · let π := fun i : {i // 0 < n i} ↦ i.val
    have live (i : {i // 0 < n i}) : ∃ v, P (n (π i)) (L (π i)) v ∧
        z (π i) = .pair (.bit false) v :=
      (ok (π i)).resolve_left fun h ↦ (Nat.ne_of_gt i.property) h.1
    choose v hv eq using live
    have step := run (z := v) (L := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((raw.pull π).congr eq).snd) hv
    obtain ⟨_,res,valid⟩ := Procedure.iff_binary.mp (bitRun_iff.mp step)
    exact ((no.pull π).pair res).result fun i ↦ .inr ⟨_,valid i,rfl⟩
  exact ((no.pair no).pull Subtype.val).result fun i ↦
    .inl ⟨Nat.eq_zero_of_not_pos i.property,rfl⟩

private structure ForkData (P : Gain.Encoding) (h : ℕ) {n : ℕ} (L : Rational n) where
  X : Finset (Fin n)
  V : Rational X.card
  Y : Rational Xᶜ.card
  l : Value
  r : Value
  eq : L = assemble X V Y
  left : products P h _ V l
  right : products P h _ Y r

private theorem liftStep (run : Process P Q) (h : ℕ)
    (ih : Process (products P h) (products Q h)) :
    Process (products P (h+1)) (products Q (h+1)) := by
  intro Ω src z n L units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  let A := fun i ↦ {v : Value // leaf P _ (L i) (.pair (.bit false) v)}
  let B := fun i ↦ ForkData P h (L i)
  apply bitRun_iff.mpr
  refine Gain.tagged (A := A) (B := B) (fun _ v ↦ v.val)
    (fun _ w ↦ .pair (.mask w.X) (.pair w.l w.r)) raw ?_ ?_ ?_
  · intro i
    rcases ok i with leafOK | ⟨X,V,Y,l,r,eq,left,right,ans⟩
    · rcases leafOK with ⟨zero,eq⟩ | ⟨v,hv,eq⟩
      · exact .inl ⟨⟨.bit false,.inl ⟨zero,rfl⟩⟩,eq⟩
      exact .inl ⟨⟨v,.inr ⟨v,hv,rfl⟩⟩,eq⟩
    exact .inr ⟨⟨X,V,Y,l,r,eq,left,right⟩,ans⟩
  · intro Ξ π v code
    have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
    have step := leafProcess run (L := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((no.pull π).pair code)) (fun i ↦ (v i).property)
    exact (bitRun_iff.mp step).mono fun _ _ hx ↦ .inl hx
  intro Ξ π w code
  have leftSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).X.card) :=
    Binary.map (seed.pull π) code.fst fun _ g ↦ g.card
  have rightSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).Xᶜ.card) := by
    have other : Binary (fun i ↦ src (π i)) (fun i ↦ .mask (w i).Xᶜ) := by
      refine Binary.map (seed.pull π) code.fst fun _ g ↦ g.len.mask fun _ l j ↦ ?_
      exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
    exact Binary.map (seed.pull π) other fun _ g ↦ g.card
  have shared := bitData_iff.mpr (seed.pull π)
  have left := ih (L := fun i ↦ (w i).V) shared (bitData_iff.mpr leftSize)
    (bitData_iff.mpr code.snd.fst) fun i ↦ (w i).left
  have right := ih (L := fun i ↦ (w i).Y) shared (bitData_iff.mpr rightSize)
    (bitData_iff.mpr code.snd.snd) fun i ↦ (w i).right
  obtain ⟨l,leftCode,hl⟩ := Procedure.iff_binary.mp (bitRun_iff.mp left)
  obtain ⟨r,rightCode,hr⟩ := Procedure.iff_binary.mp (bitRun_iff.mp right)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool seed.fst true
  exact ((yes.pull π).pair (code.fst.pair (leftCode.pair rightCode))).result fun i ↦
    .inr ⟨(w i).X,(w i).V,(w i).Y,l i,r i,(w i).eq,hl i,hr i,rfl⟩

theorem liftProcess : LiftProcess := by
  intro P Q run h
  induction h with
  | zero => exact leafProcess run
  | succ h ih => exact liftStep run h ih

end GroupOptimization.GeneralDeltaIP.Shore
