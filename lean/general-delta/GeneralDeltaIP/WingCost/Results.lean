import GeneralDeltaIP.WingCost.Operations
import GeneralDeltaIP.FlagTangle.Split

/-! # The distance cost of deletion and pinning

First split the projections along Y, then split the remaining sections
along Z. Regularity removes one summand at each step. The surviving
shore of the second split is the chopped space up to zero padding.
This is the cost estimate of 98c6ed174daf279d.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Block
open scoped Classical

theorem chopSmall : ChopSmall := by
  intro ι _ U Y Z D yz dis proj sect
  have dy : Disjoint D Y := dis.mono_right Set.subset_union_left
  have dz : Disjoint D Z := dis.mono_right Set.subset_union_right
  have sub : Z ⊆ Yᶜ := fun _ hz hy ↦ Set.disjoint_left.mp yz hy hz
  constructor
  · have reg : Regular (keep U (D ∪ Z)) := proj.cutSum regular_bot
    have pin : Regular (center (keep U (D ∪ Z)) Z) :=
      regularDistance_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero ((center_distance _ _).trans_eq reg.zero))
    rw [← Cost.commute U (show Z ⊆ D ∪ Z from Set.subset_union_right)] at pin
    have right := pin.project D
    rw [Cost.keep_project _ (show D ⊆ D ∪ Z from Set.subset_union_left)] at right
    rw [chop,Cost.keep_project _ (show D ⊆ Yᶜ from fun _ hd ↦ Set.disjoint_left.mp dy hd)]
    exact right
  rw [chop,Cost.commute U sub,Cost.section_center _ dz]
  exact Cost.section_regular U dy sect

theorem chopCost : ChopCost := by
  intro ι _ U Y Z dis proj sect
  let V := keep U Yᶜ
  have sub : Z ⊆ Yᶜ := fun _ hz hy ↦ Set.disjoint_left.mp dis hy hz
  have first := (Flag.split U Y).1
  rw [proj.zero,zero_add] at first
  have left : regularDistance (project U Yᶜ) ≤ regularDistance V := by
    have h := regularDistance_project_le V Yᶜ
    rw [Cost.keep_project U (show Yᶜ ⊆ Yᶜ from le_rfl)] at h
    exact h
  have reg : Regular (sectionSpace V Z) :=
    Cost.section_regular U dis.symm (by rw [Set.union_comm]; exact sect)
  have second := (Flag.split V Z).2
  rw [reg.zero,zero_add] at second
  have right : regularDistance (sectionSpace V Zᶜ) ≤ regularDistance (chop U Y Z) := by
    rw [chop,Cost.commute U sub]
    have h := regularDistance_project_le (center V Z) Zᶜ
    rw [sectionSpace,compl_compl]
    exact h
  have order : cutOrder V Z ≤ cutOrder U Z := Cost.order_keep U dis.symm
  omega

end GroupOptimization.GeneralDeltaIP.Wing
