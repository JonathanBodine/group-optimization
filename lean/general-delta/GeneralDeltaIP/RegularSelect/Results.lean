import GeneralDeltaIP.RegularRequest.Results
import GeneralDeltaIP.RegularPeel.Results
import GeneralDeltaIP.RegularCuts.Results
import GeneralDeltaIP.EnvelopePick.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Selecting a narrow region with a smaller recovery budget -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

private theorem cutCode (mat : SP E (fun i ↦ SignTable.source (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .idx (order (space (A i)) (S i))) := by
  have other : SP E (fun i ↦ .mask (S i)ᶜ) := by
    refine mask.len.mask fun _ l j ↦ ?_
    exact ((mask.pull l).mem j).neg.iff fun _ ↦ mem_compl.symm
  exact (rectCode (boundaryCode mat) mask other).2.congr fun i ↦
    congrArg Value.idx ((display (A i)).1 (S i))

private theorem narrowCode (m : ℕ) (arg : SP E (fun i ↦ query (A i) (Y i)))
    (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (narrow (space (A i)) m (Y i) (S i)))) := by
  have rest : SP E (fun i ↦ .mask (Y i \ S i)) := by
    refine mask.len.mask fun _ l j ↦ ?_
    exact (((arg.snd.pull l).mem j).conj ((mask.pull l).mem j).neg).iff fun _ ↦ mem_sdiff.symm
  have live := mask.len.any (R := fun i j ↦ j ∈ S i) (fun _ l j ↦ (mask.pull l).mem j)
  have small := (cutCode arg.fst mask).le (Run.const E (7*m))
  have left := (cutCode arg.fst rest).le (Run.const E (6*m))
  exact ((mask.subset arg.snd).conj (live.conj (small.conj left))).iff fun _ ↦ Iff.rfl

private def test {n : ℕ} (U : Space n) (b h : ℕ) (Y S : Finset (Fin n)) (v : Value) :=
  (¬ (narrow U (width (b+1)) Y S ∧ cheap U b S) ∧ v = noResult) ∨
    ∃ z, chosen U b h Y (withResult z) ∧ v = withResult z

private theorem unpack {n : ℕ} {U : Space n} {S : Finset (Fin n)} {v : Value}
    (ans : tries U b h S v) :
    ∃ (ok : Bool) (z : Value), v = .pair (.bit ok) z ∧
      (ok = false → ¬ cheap U b S) ∧
      (ok = true → ∃ B : Mat n, piece U S (h + order U S) (space B) ∧ z = matrix B) := by
  rcases ans with ⟨no,rfl⟩|⟨B,good,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ no,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨B,good,rfl⟩⟩

private theorem narrowChild (solve : Smaller b h)
    (arg : Binary src (fun i ↦ query (A i) (S i)))
    (ok : ∀ i, narrow (space (A i)) (width (b+1)) (Y i) (S i)) :
    Procedure src (fun i ↦ test (space (A i)) b h (Y i) (S i)) := by
  obtain ⟨_,_,_,run⟩ := solve
  obtain ⟨v,data,ans⟩ := subroutine arg (indexBound arg.fst.snd.fst)
    fun i ↦ run (A i) (S i) trivial
  choose flag z eq bad good using fun i ↦ unpack (ans i)
  have raw := (show Binary src v from data).congr eq
  refine Procedure.branch (C := fun i ↦ flag i = true) (raw.fst.congr fun _ ↦ by simp) ?_ ?_
  · have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.snd.fst true
    refine ((yes.pair (arg.snd.pair raw.snd)).pull Subtype.val).result fun i ↦ ?_
    obtain ⟨B,part,enc⟩ := good i.val i.property
    exact .inr ⟨_,.inr ⟨S i.val,B,ok i.val,part,rfl⟩,by rw [enc]; rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.snd.fst false
  exact ((no.pair no).pull Subtype.val).result fun i ↦
    .inl ⟨fun good ↦ bad i.val (Bool.eq_false_iff.mpr i.property) good.2,rfl⟩

private theorem child (solve : Smaller b h)
    (arg : Binary src (fun i ↦ query (A i) (Y i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Procedure src (fun i ↦ test (space (A i)) b h (Y i) (S i)) := by
  let C := fun i ↦ narrow (space (A i)) (width (b+1)) (Y i) (S i)
  have check := Binary.map arg.fst.fst (arg.pair mask) fun _ v ↦
    narrowCode (A := A) (Y := Y) (S := S) (width (b+1)) v.fst v.snd
  refine Procedure.branch (C := C) check ?_ ?_
  · exact narrowChild (Ω := {i // C i}) (A := fun i ↦ A i.val)
      (S := fun i ↦ S i.val) (Y := fun i ↦ Y i.val) solve
      ((arg.fst.pair mask).pull Subtype.val) (fun i ↦ i.property)
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.snd.fst false
  exact ((no.pair no).pull Subtype.val).result fun i ↦
    .inl ⟨fun good ↦ i.property good.1,rfl⟩

theorem selectStep : SelectStep := by
  intro b h solve
  apply finishRequest
  intro Ω src n A Y arg pre
  let m := width (b+1)
  have listed : Computes (binaryEnv src) fun i y ↦
      ∃ (d : ℕ) (L : Fin d → Finset (Fin (n i))),
        y = .vec d (fun j ↦ .mask (L j)) ∧ lists (space (A i)) m (6*m) L := by
    refine Gain.Reading.Core.chooseAct arg.fst.fst arg.fst fun _ data ↦ ?_
    obtain ⟨d,L,ok,code⟩ := cutList m (6*m) (A := A) data
    exact ⟨_,code,fun i ↦ ⟨_,_,rfl,ok i⟩⟩
  obtain ⟨_,code,inv⟩ := listed
  choose d L eq list using inv
  have data : Binary src (fun i ↦ .vec (d i) fun j ↦ .mask (L i j)) := actCongr code eq
  have len : Binary src (fun i ↦ .idx (d i)) := Binary.map arg.fst.fst data fun _ v ↦ v.len
  let S := fun i j ↦ Y i ∩ L i j
  let spec := fun i j ↦ test (space (A i)) b h (Y i) (S i j)
  have body : Procedure (fun i : Steps d ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ spec i.1 i.2) := by
    let init := Binary.arg (fun i : Steps d ↦ src i.1) (fun i ↦ .idx i.2.val)
    have orig := init.fst.seq (arg.pull Sigma.fst)
    have entries := init.fst.seq (data.pull Sigma.fst)
    have mask := Binary.map orig.fst.fst (orig.snd.pair (entries.pair init.snd))
      fun _ v ↦ v.fst.inter (v.snd.fst.get (i := fun i ↦ i.2) v.snd.snd)
    exact child (Ω := Steps d) (A := fun i ↦ A i.1) (Y := fun i ↦ Y i.1)
      (S := fun i ↦ S i.1 i.2) solve orig mask
  obtain ⟨v,out,ok⟩ := Procedure.tab (p := spec) len body
  refine Envelope.collect (R := fun i j ↦ narrow (space (A i)) m (Y i) (S i j) ∧
    cheap (space (A i)) b (S i j)) arg.fst.fst out ok ?_
  intro i none
  refine .inl ⟨fun W reg cost diff ↦ ?_,rfl⟩
  obtain ⟨shown,sym⟩ := display (A i)
  obtain ⟨j,small,low⟩ := peel (boundary (A i)) (L i) (by unfold m width; omega)
    sym shown (list i) reg cost diff (Y i) (pre i).1.1 (pre i).2
  exact none j ⟨small,low⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
