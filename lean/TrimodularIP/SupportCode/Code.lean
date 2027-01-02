import TrimodularIP.SupportCode.Minimal

/-! # Costed support tests and the deletion loop -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ i, Mat ℤ (m i) (n i)}
  {r : ∀ i, Vec ℤ (m i)} {x : ∀ i, Vec ℚ (m i)} {S : ∀ i, Finset (Fin (m i))}
  {b : Ω → ℚ} {j : ∀ i, Fin (m i)}

theorem keepCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (hs : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .integerMatrix (keep (S i) (A i))) := by
  refine ha.len.vec fun D t hj ↦ (hn.pull t).vector fun F l hk ↦ ?_
  have row := ((ha.pull t).line hj).pull l
  exact ((((hs.pull t).mem hj).pull l).iteQ (row.entry hk) (Run.zeroQ F)).congr
    fun _ ↦ by simp [keep]

theorem targetCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (hr : SP E (fun i ↦ .integerVector (r i))) :
    SP E (fun i ↦ .rats (target (A i) (r i))) := by
  have hq : SP E (fun i ↦ .mat (overQ (A i))) := ha
  refine hn.vector fun D t hj ↦ ?_
  exact ((hr.pull t).dot ((hq.pull t).matrixColumn hj)).congr fun i ↦ by
    simp [target,intVec,overQ,vecMul,dotProduct]

theorem runCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (hr : SP E (fun i ↦ .integerVector (r i)))
    (hx : SP E (fun i ↦ .rats (x i))) (hs : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ (run (A i) (r i) (x i) (S i)).encode) := by
  have h := keepCode ha hn hs
  exact call_program (M := fun i ↦ overQ (system (S i) (A i))) Toolkit.certified.2
    (stackProgram h (minus h)) (Margin.Code.appendQ hx hx) (targetCode ha hn hr)

theorem trimCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (hr : SP E (fun i ↦ .integerVector (r i)))
    (hx : SP E (fun i ↦ .rats (x i))) (hb : SP E (fun i ↦ .rat (b i)))
    (hs : SP E (fun i ↦ .mask (S i))) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (trim (A i) (r i) (x i) (b i) (S i) (j i))) := by
  have del := hs.erase hj
  have out := runCode ha hn hr hx del
  have acc : SP E (fun i ↦ .bit (decide (Accept (A i) (r i) (x i) (b i) ((S i).erase (j i))))) :=
    ((out.fst.eq (Run.one E)).conj (out.snd.snd.snd.fst.leQ hb)).iff fun _ ↦ Iff.rfl
  exact (acc.ite del hs).congr fun i ↦ by unfold trim; split <;> rfl

theorem chosenCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (hr : SP E (fun i ↦ .integerVector (r i)))
    (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .mask (chosen (A i) (r i) (x i))) := by
  have hb := (runCode ha hn hr hx ha.len.univ).snd.snd.snd.fst
  let s := fun i ↦ scan (A i) (r i) (x i) (optimum (A i) (r i) (x i))
  refine ha.len.fold (s := fun i j ↦ .mask (s i j)) ha.len.univ (Storage.masks ha.len.idx_time) ?_
  intro D t hj hs
  have h := trimCode (ha.pull t) (hn.pull t) (hr.pull t) (hx.pull t) (hb.pull t) hs hj
  exact h.congr fun i ↦ congrArg Value.mask (scan_step i.2).symm

end GroupOptimization.TrimodularIP.UnitBox.SupportCode
