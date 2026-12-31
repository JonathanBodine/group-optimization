import GeneralDeltaChallenges.StableBranch
import GeneralDeltaChallenges.Numbering
import GroupOptimization.Minimization.Masks

/-! # Set operations and weights on numbered vertices -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {A B : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

theorem bits_mask {m : ℕ} (S : Finset (Fin m)) : (Numbering.fin m).bits S = Value.mask S := by
  refine congrArg (Value.vec m) ?_
  funext j
  apply congrArg Value.bit
  apply congrArg (@decide (j ∈ S))
  exact Subsingleton.elim _ _

theorem subsetCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ .bit (decide (A i ⊆ B i))) := by
  simp_rw [bits_mask] at left right
  exact left.subset right

theorem unionCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (A i ∪ B i)) := by
  simp_rw [bits_mask] at left right ⊢
  exact left.union right

theorem interCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (A i ∩ B i)) := by
  simp_rw [bits_mask] at left right ⊢
  exact left.inter right

theorem eraseCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (A i \ B i)) := by
  simp_rw [bits_mask] at left right ⊢
  refine left.len.mask fun _ l j ↦ ?_
  exact (((left.pull l).mem j).conj ((right.pull l).mem j).neg).iff fun _ ↦ mem_sdiff.symm

theorem maskCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (Relax.mask (w i) (A i))) := by
  simp_rw [bits_mask] at bits
  change SP E (fun i ↦ Value.integerVector (w i)) at weights
  change SP E (fun i ↦ Value.integerVector (Relax.mask (w i) (A i)))
  unfold Value.integerVector Value.rats
  refine bits.len.vec fun D l j ↦ ?_
  refine (((bits.pull l).mem j).ite ((weights.pull l).get (i := fun i ↦ i.2) j)
    (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ A i.1 <;> simp [Relax.mask, h]

theorem profitCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ .rat (∑ j ∈ A i, w i j : ℤ)) := by
  have masked : SP E (fun i ↦ Value.integerVector (Relax.mask (w i) (A i))) :=
    maskCode weights bits
  unfold Value.integerVector Value.rats at masked
  exact masked.sumQArray.congr fun i ↦ by simp [Relax.mask]

end GroupOptimization.GeneralDeltaIP.Stable
