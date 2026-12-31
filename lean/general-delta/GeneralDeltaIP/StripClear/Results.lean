import GeneralDeltaIP.StripClear.Basic
import GeneralDeltaIP.StripRestrict.Results
import GeneralDeltaIP.StripEnlarge.Results

/-! # Width of a minimum strip after clearing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

theorem interiorWidth : InteriorWidth := interiorWidth_of_small smallBorder

theorem clearWidth : ClearWidth := by
  intro unique h
  obtain ⟨w,bound⟩ := interiorWidth unique h
  refine ⟨w,?_⟩
  intro I _ U S H V P small apart dis sub
  obtain ⟨C,same,opt⟩ := choosePins U S H V P sub
  have le : leftOver H V C ⊆ H ∪ V :=
    Set.union_subset_union Set.sdiff_subset Set.inter_subset_left
  exact ⟨C,same,opt,bound _ _ _ _ small (apart.mono_right le)
    (uniqueRemainder U S H V C dis opt)⟩

end GroupOptimization.GeneralDeltaIP.Strip
