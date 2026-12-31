import GeneralDeltaChallenges.MatesLift
import GeneralDeltaIP.MatesBase.Results
import GeneralDeltaIP.MatesHeads.Basic

/-! # Extending an embedding of representative labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem startCount : StartCount := startCount_of_index coordinates

theorem extend_of_order (liftPairs : Lifting) (order : FullOrder) : Extend := by
  intro n m b M N B D e size mono colors
  obtain ⟨g,hg,matchFirst⟩ := liftPairs M N B D e mono colors
  have strict := order M N B D g hg
  have inj : Injective g := by
    intro i j eq
    apply (coordinates (n := n)).1
    rcases lt_trichotomy (index i) (index j) with lt | same | gt
    · exact ((strict _ _ lt).ne (congrArg index eq)).elim
    · exact same
    · exact ((strict _ _ gt).ne (congrArg index eq.symm)).elim
  refine ⟨g,⟨strict,fun i ↦ (congrArg (fun t ↦ t.2.1) (hg.color i)).symm,
    hg.respect,?_⟩,matchFirst⟩
  have sub : g '' heads M ⊆ heads N := by
    rintro _ ⟨i,hi,rfl⟩
    exact hg.head _ hi
  have size' : (heads N).ncard ≤ (g '' heads M).ncard := by
    rw [Set.ncard_image_of_injective _ inj,size]
  have eq := Set.eq_of_subset_of_ncard_le sub size'
  rw [← eq]
  exact Set.image_subset_range _ _

end GroupOptimization.GeneralDeltaIP.Mates
