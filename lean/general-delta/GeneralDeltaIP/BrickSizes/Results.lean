import GeneralDeltaChallenges.BrickModel
import GeneralDeltaIP.BrickPlace.Results
import GeneralDeltaIP.BrickMeet.Results
import GeneralDeltaIP.PartialDeviceSize.Results

/-! # Size bounds for free blocks of a wall model -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Block Wall
open scoped Classical

theorem complement : Complement := by
  intro E _ r d j S b inj small large
  obtain ⟨v,e,pos,draw⟩ := place r
  have count := many r v e pos draw
  -- Every missed strand contributes a distinct first step to the complement.
  let first := fun l : Link r ↦ j ⟨l,0⟩
  have distinct : Function.Injective first := fun _ _ eq ↦ congrArg Sigma.fst (inj eq)
  have outside : Set.MapsTo first (hit (strands j) S)ᶜ Sᶜ := by
    intro l miss inside
    exact miss ⟨first l,⟨⟨l,0⟩,rfl,rfl⟩,inside⟩
  have bound := Set.ncard_le_ncard_of_injOn first outside distinct.injOn
  have total := Set.ncard_add_ncard_compl (hit (strands j) S)
  unfold Small at small
  omega

theorem sizes : Sizes := by
  intro I E M _ _ _ U R L i B h r d j t s f g covered model inj mono control large c free
  obtain ⟨W,Z,pol,near,keep⟩ := covered.inside (fiber t c) free
  obtain ⟨order,small⟩ := model.small c
  have low : cutOrder R (fiber t c) ≤ 2 := by
    rcases model.polarity with rfl | rfl
    · exact order
    rwa [cutOrder_dual] at order
  exact PartialDevice.size R U W Z i (fiber t c) g h 2 covered.embedding keep pol near
    mono control _ Set.Subset.rfl low (complement r d j _ _ inj small large)

end GroupOptimization.GeneralDeltaIP.Brick
