import GeneralDeltaIP.RegularFromCap.Saturated
import GeneralDeltaIP.RecoverRegular.Results
import GeneralDeltaIP.Comparison.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Strongly polynomial explicit regular recovery from a capped presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program Saturation BinaryCode
open scoped Classical

theorem binaryBridge : BinaryBridge := by
  intro a
  obtain ⟨q,d,e,run⟩ := explicit_ok a
  exact ⟨q,d,e,fun {_ _} A h ↦ run A (Binary.regularDistance_le_iff.mpr h)⟩

private theorem recoverAt {D a : ℕ} {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Act E (fun i ↦ capSource (H i))) (cap : ∀ i, Cap.AtMost (Cap.rowSpace (H i)) D)
    (near : ∀ i, d₂ (Cap.rowSpace (H i)) ≤ a) :
    Computes E (fun i ↦ comparison (modTwo (Cap.rowSpace (H i))) (budget (2*a))) := by
  have reduced : Computes E (fun i y ↦
      ∃ A : Matrix (Fin (overQ (H i)).rank) (Fin (n i)) (ZMod 2),
        y = matrix A ∧ space A = modTwo (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    obtain ⟨A,code,eq⟩ := saturatedCode D (H := H) data cap
    exact ⟨_,code,fun i ↦ ⟨A i,rfl,eq i⟩⟩
  obtain ⟨_,data,spec⟩ := reduced
  choose A enc span using spec
  have binary := actCongr data enc
  have input : Act E (fun i ↦ SignTable.source (A i)) :=
    arg.fst.pair (arg.snd.fst.pair binary)
  have bound := (indexBound binary.len).add (indexBound arg.snd.fst)
  obtain ⟨q,d,e,run⟩ := explicit_ok a
  refine subroutine (q := q) (d := d) (e := e) input bound fun i ↦ ?_
  rw [← span]
  exact run (A i) (by rw [span]; exact near i)

private structure Task (D a : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.AtMost (Cap.rowSpace H) D
  near : d₂ (Cap.rowSpace H) ≤ a

variable {D a : ℕ}

private def Task.dim (i : Task D a) := i.r + i.n
private def Task.src (i : Task D a) := capSource i.H
private def Task.accept (i : Task D a) :=
  comparison (modTwo (Cap.rowSpace i.H)) (budget (2*a))

private theorem Task.words : Time (@Task.dim D a) (fun i ↦ i.src.words) := by
  have r : Time (@Task.dim D a) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.dim D a) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  simp only [Task.src,capSource,OddPivot.input,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)

theorem ridge : Ridge := by
  intro D a
  let E := make (@Task.dim D a) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := recoverAt (H := @Task.H D a) arg Task.cap Task.near
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim D a) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q,d,e,fun {_ _} H cap near ↦ run ⟨_,_,H,cap,near⟩⟩

theorem fromCap : FromCap := by
  intro D pos
  obtain ⟨a,bound⟩ := boundedDistance D pos
  obtain ⟨q,d,e,run⟩ := ridge D a
  exact ⟨budget (2*a),q,d,e,fun {_ _} H cap ↦ run H cap (bound _ cap)⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
