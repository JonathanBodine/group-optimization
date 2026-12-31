import GeneralDeltaChallenges.PathClassCode
import GeneralDeltaIP.PathPlanError.Results
import GeneralDeltaIP.PathGraphic.Results

/-! # Extracting a graph from the output of a placement program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {r n s : Ω → ℕ} {t k p : ℕ}
    {F D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) k p}

def accept {r n k p : ℕ} (F D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (z : Value) :=
  (¬ possible D P ∧ z = noResult) ∨
    ∃ y, Envelope.accepted (space F) (2*k) y ∧ z = withResult y

theorem useGraph {r n k p : ℕ} {F D Y : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    (h : good F D P) (ok : solution D P Y) {z} (res : graphicAnswer Y z) :
    accept F D P z := by
  rcases res with ⟨bad,_⟩|⟨a,c,rep,rfl⟩
  · obtain ⟨T,G,tree,eq⟩ := ok.1
    have eq' : space Y = Subdivision.tension (ZMod 2) G.tail G.head := by
      rw [← pathSpace T G tree,Binary.rowSpace,eq]
      rfl
    exact (bad ⟨_,_,_,eq'⟩).elim
  exact Or.inr ⟨_,⟨_,a,c,by rw [← rep]; exact (error_ok F D P h Y ok).2,rfl⟩,rfl⟩

theorem openReply {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {P : Plan n k p} {z} (h : reply D P z) :
    ∃ (b : Bool) (y : Value), z = .pair (.bit b) y ∧
      (b = false → ¬ possible D P) ∧ (b = true → ∃ Y, solution D P Y ∧ y = matrix Y) := by
  rcases h with ⟨bad,rfl⟩|⟨Y,ok,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ bad,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨_,ok,rfl⟩⟩

theorem runChild (solve : Solve k p) (arg : Binary src (fun i ↦ input (D i) (P i)))
    (ok : ∀ i, good (F i) (D i) (P i)) :
    Procedure src (fun i ↦ accept (F i) (D i) (P i)) := by
  obtain ⟨_,_,_,run⟩ := solve
  have ht : Binary src (fun i ↦ .idx (r i)) :=
    Binary.map arg.fst.fst arg.fst.snd.snd fun _ h ↦ h.len
  have dim := (indexBound ht).add (indexBound arg.fst.snd.fst)
  obtain ⟨v,dat,ans⟩ := subroutine arg dim fun i ↦ run (D i) (P i)
  choose b y eq no yes using fun i ↦ openReply (ans i)
  have raw := (show Binary src v from dat).congr eq
  refine Procedure.branch (C := fun i ↦ b i = true) (raw.fst.congr (fun _ ↦ by simp)) ?_ ?_
  · choose Y goodY code using fun i : {i // b i = true} ↦ yes i.val i.property
    have mat := (raw.snd.pull Subtype.val).congr code
    have seed := arg.fst.fst.pull (fun i : {i // b i = true} ↦ i.val)
    have chart := graphicCode (A := Y) (seed.pair ((arg.fst.snd.fst.pull Subtype.val).pair mat))
    exact chart.mono fun i _ v ↦ useGraph (ok i.val) (goodY i) v
  have miss : Binary src (fun _ ↦ noResult) :=
    Binary.map arg.fst.fst arg fun H _ ↦ (Run.no H).both (Run.no H)
  exact (miss.pull Subtype.val).result fun i ↦
    Or.inl ⟨no _ (Bool.eq_false_iff.mpr i.property),rfl⟩

end GroupOptimization.GeneralDeltaIP.PathClass
