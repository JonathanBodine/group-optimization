import GeneralDeltaChallenges.PolynomialHits
import GeneralDeltaIP.BlockSupply.Results
import GeneralDeltaIP.GroupLift.Results
import GeneralDeltaIP.BlockContradiction.Results
import GeneralDeltaIP.PrimeBit.Results

/-! # Simultaneous returns for finite abelian labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

private theorem degree_zero {V K : Type} [AddCommGroup K] {f : Finset V → K}
    (hf : Degree 0 f) (X : Finset V) : f X = f ∅ := by
  obtain ⟨w, hw, he⟩ := hf
  rw [he, he, evaluate, evaluate, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  exact fun S _ h => hw S (card_pos.mpr (nonempty_iff_ne_empty.mpr h))

theorem coprimeEscape : CoprimeEscape := by
  intro K G _ _ _ _ p q d e hc hp hq ret
  induction d with
  | zero =>
    obtain ⟨n,hn⟩ := ret
    refine ⟨n, ?_⟩
    intro V _ _ L F f g a hr hf hg ha hl
    obtain ⟨X,hx,hp,he⟩ := hn hr hg hl
    exact ha.diff ((degree_zero hf X).symm.trans (ha.rule _ hx hp he))
  | succ d ih =>
    apply blockContradiction (Nat.succ_pos d) hc hp hq ret
    intro m hm
    induction m with
    | zero => exact (Nat.lt_irrefl _ hm).elim
    | succ m ih' =>
      by_cases h : m = 0
      · subst m
        exact firstBlock ih
      exact moreBlocks (firstBlock ih) (ih' (Nat.pos_of_ne_zero h))

theorem returnAll : ReturnAll := groupLift primeBit coprimeEscape

end GroupOptimization.GeneralDeltaIP.PolyHit
