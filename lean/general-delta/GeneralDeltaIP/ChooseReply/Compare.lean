import GeneralDeltaChallenges.LabelledStable
import GeneralDeltaIP.StableBranch.Masks
import TrimodularIP.SearchCode.Binary
import GroupOptimization.Minimization.Selection

/-! # Comparing replies by validity and then by weight -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    {x y : ∀ i, Reply (Fin (n i))}

theorem failCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (n i))) :
    Binary src (fun i ↦ (failure (Fin (n i))).encode (Numbering.fin (n i))) := by
  refine Binary.map seed size fun E len ↦ ?_
  refine ((Run.no E).both len.empty).congr fun i ↦ ?_
  simp [Reply.encode, failure, bits_mask]
  exact @decide_eq_false (failure (Fin (n i))).ok (Classical.propDecidable _) (fun h ↦ h)

theorem aboveCode {E : Env Ω} (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (left : SP E (fun i ↦ (x i).encode (Numbering.fin (n i))))
    (right : SP E (fun i ↦ (y i).encode (Numbering.fin (n i)))) :
    SP E (fun i ↦ .bit (decide (Above (w i) (x i) (y i)))) := by
  have le := (profitCode weights right.snd).leQ (profitCode weights left.snd)
  exact (right.fst.imp (left.fst.conj le)).iff fun _ ↦ by simp only [Above, Int.cast_le]

end GroupOptimization.GeneralDeltaIP.Stable
