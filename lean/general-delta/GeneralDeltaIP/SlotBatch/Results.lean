import GeneralDeltaIP.SlotAnswer.Results
import GeneralDeltaIP.SlotList.Results
import GeneralDeltaIP.SlotDesigns.Results
import GeneralDeltaIP.SlotChart.Results
import GeneralDeltaIP.SlotOne.Results
import GeneralDeltaIP.SlotAdvice.Results
import GeneralDeltaIP.EnvelopePick.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Trying all bounded samples and retaining one compatible table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

theorem designsCode : DesignsCode := designsCode_of chartCode

theorem listAdvice : ListAdvice := listAdvice_of designsCode

variable {Ω : Type} {src : Ω → Value} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}

theorem runAll (hs : ∀ i, 0 < s i) (hm : ∀ i, 0 < m i)
    (arg : Binary src (fun i ↦ input (g i) (T i))) :
    Procedure src (fun i ↦ reply (g i) (T i)) := by
  have lists : Computes (binaryEnv src) fun i y ↦
      ∃ (d : ℕ) (G : Fin d → Guide (s i) k (m i)),
        y = .vec d (fun j ↦ batch (g i) (T i) (G j)) ∧ Surjective G := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun _ h ↦ ?_
    obtain ⟨d,G,sur,code⟩ := listAdvice (g := g) (T := T) h
    exact ⟨_,code,fun i ↦ ⟨_,_,rfl,sur i⟩⟩
  obtain ⟨y,code,inv⟩ := lists
  choose d G eq sur using inv
  have data : Binary src (fun i ↦ .vec (d i) fun j ↦ batch (g i) (T i) (G i j)) :=
    actCongr code eq
  have len : Binary src (fun i ↦ .idx (d i)) := Binary.map arg.fst data fun _ h ↦ h.len
  let spec := fun i (j : Fin (d i)) z ↦ ∃ Y, handles (g i) (T i) (G i j) Y ∧ z = result Y
  have body : Procedure (fun i : Steps d ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ spec i.1 i.2) := by
    let init := Binary.arg (fun i : Steps d ↦ src i.1) (fun i ↦ .idx i.2.val)
    have seed := init.fst.seq (arg.fst.pull Sigma.fst)
    have child := Binary.map seed ((init.fst.seq (data.pull Sigma.fst)).pair init.snd)
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    exact oneGuide (Ω := Steps d) (g := fun i ↦ g i.1)
      (T := fun i ↦ T i.1) (G := fun i ↦ G i.1 i.2) seed child
  obtain ⟨v,out,ans⟩ := Procedure.tab (p := spec) len body
  refine Envelope.collect (R := fun i j ↦ planned (g i) (T i) (G i j)) arg.fst out ?_ ?_
  · intro i j
    obtain ⟨Y,h,eq⟩ := ans i j
    rw [eq]
    exact answer h
  intro i none
  refine .inl ⟨fun yes ↦ ?_,rfl⟩
  obtain ⟨H,b,x,acc,all⟩ := adviceExists (hs i) (hm i) yes
  obtain ⟨j,rfl⟩ := sur i H
  exact none j ⟨b,x,acc,all⟩

end GroupOptimization.GeneralDeltaIP.PathSlots
