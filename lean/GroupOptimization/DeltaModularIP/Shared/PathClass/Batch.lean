import GroupOptimization.DeltaModularIP.Shared.PathClass.Code
import GroupOptimization.DeltaModularIP.Shared.PathShift.Reduce

/-! # Testing all placement plans for the shifted chart -/

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates PathPlacement
open TrimodularIP.Margin TrimodularIP.Program

theorem listCode :
    open Finset Matrix Module Function in
    open PathCube PathTest BinaryCode in
    open scoped Classical in
    ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
      {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)},
      SP D (fun i ↦ PathShift.input (F i) (R i)) → (∀ i, s i ≤ t) →
      ∃ (l : Ω → ℕ) (P : ∀ i, Fin (l i) → Plan (n i) (groups t) (parts t))
        (Y : ∀ i, Fin (l i) → Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)),
        SP D (fun i ↦ .vec (l i) fun j ↦ PathPlacement.input (Y i j) (P i j)) ∧
        (∀ i j, good (F i) (Y i j) (P i j)) ∧
        ∀ i, PathShift.fits (F i) (R i) → ∃ j, possible (Y i j) (P i j) := listCode_of good_ok placement

theorem runAll {Ω : Type} {src : Ω → Value} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    (t : ℕ) (solve : PathPlacement.Solve (groups t) (parts t))
    (arg : Binary src (fun i ↦ PathShift.input (F i) (R i))) (st : ∀ i, s i ≤ t) :
    Procedure src (fun i ↦ PathShift.reply (F i) (R i) (2 * groups t)) := by
  have trial : Computes (binaryEnv src) fun i y ↦
      ∃ (l : ℕ) (P : Fin l → Plan (n i) (groups t) (parts t))
        (Y : Fin l → Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)),
        y = .vec l (fun j ↦ input (Y j) (P j)) ∧
        (∀ j, good (F i) (Y j) (P j)) ∧
        (PathShift.fits (F i) (R i) → ∃ j, possible (Y j) (P j)) := by
    refine Gain.Reading.Core.chooseAct arg.fst.fst arg fun _ h ↦ ?_
    obtain ⟨l,P,Y,code,ok,cover⟩ := listCode t (F := F) (R := R) h st
    exact ⟨_,code,fun i ↦ ⟨l i,P i,Y i,rfl,ok i,cover i⟩⟩
  obtain ⟨y,code,spec⟩ := trial
  choose l P Y eq ok cover using spec
  have data : Binary src (fun i ↦ .vec (l i) fun j ↦ input (Y i j) (P i j)) :=
    actCongr code eq
  have len : Binary src (fun i ↦ .idx (l i)) := Binary.map arg.fst.fst data fun _ h ↦ h.len
  have body : Procedure (fun i : Steps l ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ accept (F i.1) (Y i.1 i.2) (P i.1 i.2)) := by
    let init := Binary.arg (fun i : Steps l ↦ src i.1) (fun i ↦ .idx i.2.val)
    have seed := init.fst.seq (arg.fst.fst.pull Sigma.fst)
    have child := Binary.map seed ((init.fst.seq (data.pull Sigma.fst)).pair init.snd)
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    exact runChild (Ω := Steps l) (F := fun i ↦ F i.1) (D := fun i ↦ Y i.1 i.2)
      (P := fun i ↦ P i.1 i.2) solve child (fun i ↦ ok i.1 i.2)
  obtain ⟨v,result,ans⟩ := Procedure.tab
    (p := fun i j ↦ accept (F i) (Y i j) (P i j)) len body
  refine Envelope.collect (R := fun i j ↦ possible (Y i j) (P i j)) arg.fst.fst result ?_ ?_
  · intro i j
    rcases ans i j with bad | ⟨z,hz,ret⟩
    · exact Or.inl bad
    exact Or.inr ⟨z,Or.inr ⟨z,hz,rfl⟩,ret⟩
  intro i none
  refine Or.inl ⟨fun fit ↦ ?_,rfl⟩
  obtain ⟨j,hj⟩ := cover i fit
  exact none j hj

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # From a placement algorithm to graphic recovery -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

open TrimodularIP.Margin Certificates

theorem reduction :
    ∀ t, Solve (groups t) (parts t) → PathShift.ShiftAt t (2 * groups t) := by
  intro t solve
  have arg : Binary (@Query.src t) Query.src := Act.arg _ rfl
  exact finish (runAll (F := Query.F) (R := Query.R) t solve arg Query.bound)

theorem budget :
    (∀ k p, Solve k p) → RecoverGraph.Recovery := fun solve ↦ PathShift.budget fun b ↦
  reduction (RecoverGraph.z b) (solve _ _)

end GroupOptimization.DeltaModularIP.Shared.PathClass

end
