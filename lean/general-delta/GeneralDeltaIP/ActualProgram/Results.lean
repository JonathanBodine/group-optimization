import GeneralDeltaIP.ActualProgram.Basic
import GeneralDeltaIP.ActualProgram.Finish
import GeneralDeltaIP.ActualSeed.Results
import GeneralDeltaIP.ActualEmpty.Results
import GeneralDeltaIP.ActualList.Results
import GeneralDeltaIP.ActualSearch.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Uniform deterministic signed lift with rational input relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open IP StarRepair Subdivision

private theorem positive {D k d : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Input D k d}
    (arg : Act E (fun i ↦ (I i).src)) (pos : ∀ i, 0 < (I i).r) :
    Computes E (fun i ↦ (I i).accept) := by
  let _ : ∀ i, Nonempty (Fin (I i).m) :=
    fun i ↦ vertexPositive (I i).H (I i).a (I i).full (pos i)
  have seed := eqSeed arg.fst.snd.fst (fun i ↦ (I i).full) pos
  refine Core.chooseAct seed arg fun F data ↦ ?_
  obtain ⟨A,rawA,pre⟩ := findSigned D k data.fst (fun i ↦ (I i).cap) (fun i ↦ (I i).close)
  obtain ⟨p,s,sel,out⟩ := filterList rawA data.snd (fun i ↦ (pre i).simple)
  exact ⟨_,out,fun i ↦ finishList (I i).H (I i).a (I i).z (I i).B (A i)
    (I i).support (pre i) (s i) (sel i)⟩

theorem liftProgram : LiftProgram := by
  intro D k d
  let Ω := Input D k d
  let E := make (@Input.size D k d) Input.src Input.words
  have arg : Act E Input.src := Act.arg _ rfl
  let C := fun i : Ω ↦ i.r = 0
  have proc : Computes E Input.accept := by
    have mat := arg.fst.snd.fst
    refine branchAct (C := C) mat.len.empty ?_ ?_
    · exact ⟨_,actOn (mat.pair mat) C,fun i ↦
        emptyLift i.val.H i.val.a i.val.z i.val.B i.property⟩
    exact positive (I := fun i : {i // ¬ C i} ↦ i.val)
      (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,f,g,run⟩ := Act.finish (N := @Input.size D k d) (src := Input.src)
    (h := Input.words) (accept := Input.accept) data ok
  exact ⟨q,f,g,fun {_ _ _ _} H a z B full cap close good ↦
    run ⟨_,_,_,_,H,a,z,B,full,cap,close,good⟩⟩

end GroupOptimization.GeneralDeltaIP.Actual
