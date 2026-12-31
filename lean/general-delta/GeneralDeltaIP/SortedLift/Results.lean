import GeneralDeltaIP.SortedLift.Peel
import GeneralDeltaIP.SortedLift.Layers

/-! # Decomposition of a scaled private potential word -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Sorted

theorem sortedLift : SortedLift := by
  intro n k t N T a b c x u v h I pos g bounds fiber
  induction N generalizing h x with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      refine ⟨fun _ ↦ x, by simp, layer_sum h pos, fun j ↦ ?_⟩
      have eq : layer 1 h j = h := by ext; simp [layer,Fin.eq_zero j]
      rw [eq]
      exact ⟨fun i ↦ by simpa using bounds i,fiber⟩
    | succ N =>
      obtain ⟨y,box,word,rest,mem⟩ := sortedPeel g bounds fiber
      obtain ⟨w,sum,_,ok⟩ := ih (Nat.succ_pos _) rest mem
      refine ⟨Fin.cons y w, ?_, layer_sum h pos, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,sum,add_sub_cancel]
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨box,word⟩
      | succ i =>
        rw [Fin.cons_succ,← layer_tail]
        exact ok i

end GroupOptimization.GeneralDeltaIP.Terrain
