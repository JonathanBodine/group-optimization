import GeneralDeltaChallenges.InterpolationCyclic
import GeneralDeltaIP.InterpolationExtend.Results
import GeneralDeltaIP.InterpolationProduct.Results
import GeneralDeltaIP.InterpolationUniform.Results
import GeneralDeltaIP.InterpolationChart.Results
import GeneralDeltaIP.InterpolationTranspose.Results
import GeneralDeltaIP.InterpolationCoordinates.Results
import GeneralDeltaIP.InterpolationGap.Results
import GeneralDeltaIP.RepairUniform.Results

/-! # Interpolation followed by repair on the chosen boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem forestPins : ForestPins := forestPins_of_laminar laminarPairs

theorem eitherLimit : EitherLimit := by
  intro E M _ _ Q W H d δ k coord alt
  rcases uniform W H δ k (transposeRank d δ coord.1 coord.2.1) alt with sparse | lam
  · left
    rw [coord.2.2]
    have test := (chartTable W (δ.comp H) k).mpr sparse
    have small := tableBound _ _ (displaySpec W (δ.comp H)).1 test
    intro V sec three
    refine (small V sec three).trans (Nat.mul_le_mul_left 3 ?_)
    unfold uniformBound
    omega
  right
  apply boundPinned _ (uniformBound k)
  intro S
  rw [gapPins Q W H d δ coord S]
  exact forestPins W H _ lam Sᶜ

theorem eitherRepair : EitherRepair := by
  intro E M _ _ Q W H d δ k inv coord alt
  rcases eitherLimit Q W H d δ k coord alt with h|h
  · left
    apply evenRepair _ _ _ h
    intro x hx
    unfold translation at inv
    simpa [dotProduct, Fintype.sum_sum_type] using mem_dual.mp hx _ inv
  right
  apply evenRepair _ _ _ h
  rintro _ ⟨x,_,rfl⟩
  exact (coord.1 _).mp ⟨marks E _ x,rfl⟩

theorem cyclicCoordinates : CyclicCoordinates := by
  intro E _ n Q inv free
  obtain ⟨even,δ,adj⟩ := cyclicTranspose n
  obtain ⟨H,coord⟩ := putCoordinates Q (cyclic n) δ even adj (cycleLaws n).1 inv free
  exact ⟨H,δ,coord⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
