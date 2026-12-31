import GeneralDeltaIP.GraphToGuide.Results
import GeneralDeltaIP.CoreFind.Results
import GeneralDeltaIP.ActualProgram.Basic

/-! # A uniform solver supplied with a nearby graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Gain.Reading Actual GroupSFM GroupSFM.Machine
open GroupConstrainedIP Certificates TrimodularIP.Program
open scoped Classical

private structure Task (D k : ℕ) where
  I : Instance
  p : ℕ
  a : Fin I.m → Fin p
  z : Fin I.m → Fin p
  promised : I.Promised D
  nearby : close I a z k

variable {D k : ℕ}

private def Task.size (t : Task D k) := t.I.m + t.I.n + t.p

private def Task.src (t : Task D k) :=
  Value.pair t.I.input (.pair (.idx t.p) (.pair (Path.labels t.a) (Path.labels t.z)))

private def Task.accept (t : Task D k) (y : Value) :=
  ∃ a, y = .ipAnswer a ∧ t.I.Correct a

private theorem Task.words :
    Time (@Task.size D k) (fun i ↦ i.src.words) := by
  have m : Time (@Task.size D k) (fun i ↦ i.I.m) :=
    Small.base.mono fun i ↦ by unfold Task.size; omega
  have n : Time (@Task.size D k) (fun i ↦ i.I.n) :=
    Small.base.mono fun i ↦ by unfold Task.size; omega
  have p : Time (@Task.size D k) Task.p :=
    Small.base.mono fun i ↦ Nat.le_add_left ..
  have graph := ((labelWords Task.a m p).add (labelWords Task.z m p)).add (.const 1)
  have row := (n.add n).add (.const 1)
  have mat := ((m.mul row).add m).add (.const 1)
  have rhs := (m.add m).add (.const 1)
  have orig := (mat.add ((rhs.add row).add (.const 1))).add (.const 1)
  have inp : Time (@Task.size D k) (fun i ↦ i.I.input.words) := by
    simp only [Instance.input,Value.integerMatrix,Value.words,Value.integerVector,
      Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact orig
  exact (inp.add (((p.add (.const 1)).add graph).add (.const 1))).add (.const 1)

private theorem empty_exceptions (I : Instance) (zero : I.n = 0) :
    (Core.exceptions I.A).card ≤ 0 := by
  have simple (e : Fin I.m) : Simple (I.A e) := by
    refine Or.inl (funext fun j ↦ ?_)
    have := j.isLt
    omega
  simp [Core.exceptions,simple]

private theorem positive {Ω : Type} {E : Env Ω} {t : Ω → Task D k}
    (pos : 0 < D) (arg : Act E (fun i ↦ (t i).src)) (active : ∀ i, 0 < (t i).I.n) :
    Computes E (fun i ↦ (t i).accept) := by
  let _ : ∀ i, Nonempty (Fin (t i).p) := fun i ↦ by
    obtain ⟨e,_⟩ := Program.exists_reading (t i).I (t i).promised.1 ⟨0,active i⟩
    exact ⟨(t i).a e⟩
  have seed := Program.seedOfFull (I := fun i ↦ (t i).I) arg.fst
    (fun i ↦ (t i).promised.1) active
  have guide : Computes E (fun i ↦ target D k (t i).I) := by
    refine Core.chooseAct seed arg fun F data ↦ ?_
    exact toGuideCode D k (I := fun i ↦ (t i).I) (a := fun i ↦ (t i).a)
      (z := fun i ↦ (t i).z) data.fst data.snd.fst data.snd.snd.fst data.snd.snd.snd
      (fun i ↦ (t i).promised) (fun i ↦ (t i).nearby)
  obtain ⟨y,code,ok⟩ := guide
  obtain ⟨_,_,_,run⟩ := signedGuide D (2 ^ defectBound D k) (limit D k) pos
  have dim := (indexBound arg.fst.fst.len).add (indexBound arg.fst.snd.snd.len)
  exact subroutine (arg.fst.pair code) dim fun i ↦ run (t i).I (y i) (t i).promised (ok i)

theorem withGraph : WithGraph := by
  intro D k pos
  let E := make (@Task.size D k) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  let C := fun i : Task D k ↦ i.I.n = 0
  have proc : Computes E Task.accept := by
    refine branchAct (C := C) arg.fst.snd.snd.len.empty ?_ ?_
    · obtain ⟨_,_,_,run⟩ := Core.solve D 0 pos
      have inp := actOn arg.fst C
      have dim := (indexBound inp.fst.len).add (indexBound inp.snd.snd.len)
      exact subroutine inp dim fun i ↦ run i.val.I
        ⟨i.val.promised,empty_exceptions i.val.I i.property⟩
    exact positive (t := fun i : {i // ¬ C i} ↦ i.val) pos
      (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.size D k) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q,d,e,fun I {_} a z hi cmp ↦ run ⟨I,_,a,z,hi,cmp⟩⟩

end GroupOptimization.GeneralDeltaIP.GraphGuide
