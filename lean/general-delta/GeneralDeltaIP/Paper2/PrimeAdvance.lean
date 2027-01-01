import GeneralDeltaIP.Paper2.PrimeCode

/-! # Uniform computation of the next basis from the integral input -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

open Finset Matrix Module Cap Saturation GroupConstrainedIP GroupSFM GroupSFM.Machine
open OddPivot Function
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n p : Ω → ℕ}
    {H : ∀ u, Matrix (Fin (r u)) (Fin (n u)) ℤ}
    {I : ∀ u, Fin (r u) → Fin (n u)}

theorem count_code (arg : SP E (fun u ↦ input (H u) (p u))) :
    SP E (fun u ↦ .idx (fuel (H u) + 1)) := by
  have rows := arg.snd.snd.snd.fst.len
  exact (((rows.add arg.snd.snd.fst).mul rows).add arg.fst.fst)

theorem flag_code {i : ∀ u, Fin (r u)} {j : ∀ u, Fin (n u)}
    (hs : ∀ u, E.oracle u = silent)
    (arg : SP E (fun u ↦ input (H u) (p u))) (keys : SP E (fun u ↦ indices (I u)))
    (a : SP E (fun u ↦ .idx (i u).val)) (b : SP E (fun u ↦ .idx (j u).val))
    (hp : ∀ u, (p u).Prime) (v : ∀ u, valid (H u) (I u)) :
    ISP E (fun u ↦ .rat (flags (p u) (H u) (I u) (i u) (j u))) := by
  have data := arg.snd.snd.snd.fst
  have cmp := powers hs arg.snd.snd.snd.snd (count_code arg)
    (det_code data keys) (det_code data (update_code keys a b))
  refine cmp.share hs fun F l h ↦ Run.integer ?_ (l.silent hs)
  have bad : SP F (fun u ↦ .bit (decide (p u ∣ (chart (H u) (I u) (i u) (j u)).den))) :=
    h.iff fun u ↦ (test (hp u) (v u) (i u) (j u)).symm
  refine (bad.ite (Run.literal F (1/2)) (Run.literal F 0)).congr fun u ↦ ?_
  simp only [flags, Matrix.map_apply, flag]
  split <;> rfl

theorem advance_code (hs : ∀ u, E.oracle u = silent)
    (arg : SP E (fun u ↦ input (H u) (p u))) (keys : SP E (fun u ↦ indices (I u)))
    (hp : ∀ u, (p u).Prime) (v : ∀ u, valid (H u) (I u)) :
    ISP E (fun u ↦ indices (advance (flags (p u) (H u) (I u)) (I u))) := by
  have mask : ISP E (fun u ↦ matrix (flags (p u) (H u) (I u))) := by
    refine (keys.len.integer hs).vec fun _ l i ↦ ?_
    refine ((arg.snd.fst.pull l).integer (l.silent hs)).vec fun G g j ↦ ?_
    exact flag_code (E := G) (r := fun u ↦ r u.1.1) (n := fun u ↦ n u.1.1)
      (p := fun u ↦ p u.1.1) (H := fun u ↦ H u.1.1) (I := fun u ↦ I u.1.1)
      (i := fun u ↦ u.1.2) (j := fun u ↦ u.2) ((g.trans l).silent hs)
      ((arg.pull l).pull g) ((keys.pull l).pull g) (i.pull g) j (fun u ↦ hp u.1.1) (fun u ↦ v u.1.1)
  refine mask.share hs fun _ l m ↦ Run.integer ?_ (l.silent hs)
  refine advanceCode 2 (keys.pull l) m fun u i j ↦ ?_
  simp only [flags, Matrix.map_apply, flag,values]
  split
  · exact Finset.mem_image.mpr ⟨(1,2),by simp, by norm_num⟩
  · exact Finset.mem_image.mpr ⟨(0,1),by simp, by norm_num⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart
