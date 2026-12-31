import GeneralDeltaChallenges.BlockOne
import GeneralDeltaIP.BlockMerge.Results
import GeneralDeltaIP.BlockLift.Results

/-! # Maximizing private rank in a tangle partition

The singleton partition is feasible. Maximizing the number of private
slots rules out a cut of whole blocks on which both shores gain private
rank, since one shore is small and can be merged.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {P : Set ι → Prop} {h : ℕ}

theorem max_pivots (t : Flag.Tangle U h P) (pos : 1 ≤ h) :
    ∃ (p : ι → ι) (I : Set ι), Partition U P h p ∧ Pivots U p I ∧
      ∀ X, Whole p X → cutOrder U X ≤ h → PrivateGain U I X → ¬ PrivateGain U I Xᶜ := by
  have start : Partition U P h (id : ι → ι) := by
    intro i
    change cutOrder U {i} ≤ h ∧ P {i}
    exact ⟨(cutOrder_le_card U {i}).trans (by simpa using pos),t.single i⟩
  obtain ⟨J,hJ⟩ := pivots_exists U (id : ι → ι)
  let feasible := univ.filter fun K : Set ι ↦ ∃ p : ι → ι, Partition U P h p ∧ Pivots U p K
  have ne : feasible.Nonempty := ⟨J,mem_filter.mpr ⟨mem_univ _,id,start,hJ⟩⟩
  obtain ⟨I,hi,best⟩ := feasible.exists_max_image (fun K ↦ Nat.card K) ne
  obtain ⟨p,hb,hp⟩ := (mem_filter.mp hi).2
  have stop {X : Set ι} (hs : Whole p X) (hc : cutOrder U X ≤ h)
      (hg : PrivateGain U I X) (hx : P X) : False := by
    obtain ⟨q,K,hq,hk,lt⟩ := merge_one hp hb hs hg hc hx t.empty
    exact lt.not_ge (best K (mem_filter.mpr ⟨mem_univ _,q,hq,hk⟩))
  refine ⟨p,I,hb,hp,?_⟩
  intro X hs hc hg hg'
  apply stop hs hc hg
  exact (t.orient X hc).mpr (stop hs.compl (by rw [cutOrder_compl]; exact hc) hg')

end GroupOptimization.GeneralDeltaIP.Block
