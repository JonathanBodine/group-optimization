import GeneralDeltaIP.BagPacking.Local
import GeneralDeltaIP.TreeCut.Results
import GeneralDeltaIP.Visible.Results
import GeneralDeltaIP.SignedModel.Assembly
import GeneralDeltaIP.RegionPacking.Results

/-! # Reducing the construction of the displays to one node of a signed tree -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix GroupConstrainedIP Gain

theorem bagReduction : BagReduction := by
  intro bags N h K T F tu full lim
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · exact no_columns T F tu full
  obtain ⟨b,k,S,tree⟩ := signedModels T hn tu
  obtain ⟨n,e,E,ρ,J,extn⟩ := signedExtension T S tree
  obtain ⟨home,own⟩ := exists_home tree.valid
  refine ⟨n,e,E,ρ ∘ Sum.inl,regions S home,extn.coupled,regions_root S home,?_⟩
  intro B hb
  obtain ⟨u,rfl,visible⟩ := visible_center S home hb
  refine ⟨separated_below tree extn own u,?_⟩
  have display := bags S T E ρ J home F tu full lim tree extn own u
  apply LocalDisplay.mono display
  rintro y ⟨ker,central,x,hx,proj⟩
  refine ⟨ker,visible _ ?_ central,x,hx,proj⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.1.2.2.2
  rw [active_eq proj]
  exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩

theorem positive_of_bags (bags : BagDisplays) : PositivePacking :=
  positiveReduction (bagReduction bags)

theorem splitting_of_bags (bags : BagDisplays) (marked : CenteredPacking) :
    GeneralSplitting ∧ GeneralLift :=
  splitting_of_displays (bagReduction bags) marked

end GroupOptimization.GeneralDeltaIP.Packing
