import GeneralDeltaIP.PruneCorrect.Restore
import GeneralDeltaIP.PruneHalf.Results
import GeneralDeltaIP.PruneThin.Results
import GeneralDeltaIP.PruneShorten.Results
import GeneralDeltaIP.PruneRetain.Results

/-! # A second thinning kills every half cost on the retained part -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

variable [Fintype E] [Fintype M] [Fintype I]
    {X : Space I} {T : Set E}

theorem Pivot.forget (hl : Lifts A (Binary.rowSpace A)) (h : Pivot A W D x t)
    (dis : Disjoint W S) (off : Set.EqOn (cocycle A t) 0 (D ∪ S))
    (large : HasMinor (project (center (Binary.rowSpace A) W) S) V) (trim : Thin V X) :
    ∃ R : Set E, HasMinor (project (Binary.rowSpace A) R) X ∧
      tau (project (Binary.rowSpace A) R) < maxLength A := by
  obtain ⟨q,cost⟩ := halfCosts A t _ off
  obtain ⟨v,hv,eq⟩ := h.2.2.2.2.2.1 q
  obtain ⟨T,sub,⟨y,hy,same⟩,minor⟩ :=
    thinInside _ _ _ _ large trim (q-v)
  have dt : Disjoint D T := dis.mono h.2.2.2.2.1 sub
  have bounded : D ∪ T ⊆ D ∪ S := Set.union_subset_union_right _ sub
  have dead : Set.EqOn (cocycle A t) 0 T := (off.mono bounded).mono Set.subset_union_right
  rw [← h.restore dead] at minor
  refine ⟨D ∪ T,returnPins _ _ _ _ dt minor,
    shorten _ _ hl x t h.1 h.2.2.1 h.2.2.2.1 _ (off.mono bounded) ?_⟩
  obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hy
  have matchWord : Set.EqOn q (v+y) (D ∪ T) := by
    rintro i (hi|hi)
    · rw [Pi.add_apply,pin i (h.2.2.2.2.1 hi),add_zero,eq hi]
    rw [Pi.add_apply,same hi,Pi.sub_apply,add_sub_cancel]
  intro z hz small
  rw [cost _ hz (small.trans bounded)]
  have pair := mem_dual.mp hz _ ((Binary.rowSpace A).add_mem hv mem)
  rw [dotProduct_comm] at pair
  refine Eq.trans ?_ pair
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases zero : z i = 0
  · rw [zero,zero_mul,zero_mul]
  rw [matchWord (small zero)]

end GroupOptimization.GeneralDeltaIP.Prune
