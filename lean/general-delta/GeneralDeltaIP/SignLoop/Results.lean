import GeneralDeltaIP.SignChoose.Results
import GeneralDeltaIP.SignSize.Results
import GeneralDeltaIP.SignStages.Results
import GeneralDeltaIP.SignExtend.Results

/-! # Adding one signed row at each iteration -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem stages : Stages := stages_of canExtend

theorem signing : Signing := signing_of stages

private theorem fillCode {D : Env Ω}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {x : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (r i)}
    (data : SP D (fun i ↦ .integerMatrix (B i))) (key : SP D (fun i ↦ .idx (j i).val))
    (value : SP D (fun i ↦ .integerVector (x i))) :
    SP D (fun i ↦ .integerMatrix (fill (B i) (j i) (x i))) := by
  refine data.len.vec fun _ l t ↦ ?_
  have old := (data.pull l).get (i := fun i ↦ i.2) t
  refine ((t.eqFin (key.pull l)).ite (value.pull l) old).congr fun i ↦ ?_
  change _ = Value.integerVector (if i.2 = j i.1 then x i.1 else B i.1 i.2)
  split <;> rfl

theorem signedCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (width : Binary src (fun i ↦ .idx (n i)))
    (data : Binary src (fun i ↦ BinaryCode.matrix (A i))) :
    Binary src (fun i ↦ .integerMatrix (signed (A i))) := by
  let v := fun i t ↦ Value.integerMatrix (stage (A i) t)
  have count : Binary src (fun i ↦ .idx (r i)) := Binary.map seed data fun _ h ↦ h.len
  have init : Binary src (fun i ↦ v i 0) := by
    refine Binary.map seed (count.pair width) fun _ h ↦ ?_
    refine h.fst.vec fun _ l _ ↦ ?_
    refine (h.snd.pull l).vector fun F _ _ ↦ ?_
    exact (Run.zeroQ F).congr fun _ ↦ by simp [stage]
  refine Binary.loop (v := v) count init ?_ ?_
  · exact ternaryTime ((indexBound count).pull Sigma.fst) ((indexBound width).pull Sigma.fst)
      (fun i ↦ stage_bound stages _ _)
  let arg := Binary.arg (fun i : Steps r ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) (v i.1 i.2.val))
  have unit := arg.fst.seq (seed.pull Sigma.fst)
  have mat := arg.fst.seq (data.pull Sigma.fst)
  let S := fun i : Steps r ↦ BinaryCode.nz (A i.1 i.2)
  let B := fun i : Steps r ↦ stage (A i.1) i.2.val
  have live : Binary _ (fun i ↦ marks (S i)) :=
    Binary.map unit (mat.pair arg.snd.fst) fun _ h ↦
      BinaryCode.supportCode ((h.fst).get (i := fun i ↦ i.2) h.snd)
  have chosen := chooseCode (B := B) unit arg.snd.snd live
  refine (Binary.map unit (arg.snd.pair chosen) fun _ h ↦
    fillCode (B := B) (j := fun i ↦ i.2) h.fst.snd h.fst.fst h.snd).congr fun i ↦ ?_
  simp only [v,stage,dite_eq_left i.2.isLt]
  rfl

end GroupOptimization.GeneralDeltaIP.SignTable
