import GeneralDeltaChallenges.ReadoutSeven
import GeneralDeltaIP.DeviceGrade.Results
import GeneralDeltaIP.CliqueFano.Results
import GeneralDeltaIP.FlagLaws.Results

/-! # Passing to readings after pins, including repeated labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

theorem inheritOf (bound : CopyFlags) : Inherit := by
  rintro X Y E M _ _ f g ⟨P,i,fwd,rev⟩ k ⟨U,present,small⟩
  refine ⟨copies (center U P) i,?_,(bound U P i).trans small⟩
  intro z
  rw [mem_copies]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hv,zero⟩ := Wing.mem_center_iff.mp hv
    obtain ⟨x,rfl⟩ := (present v).mp hv
    obtain ⟨y,eq⟩ := fwd x zero
    exact ⟨y,eq.symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,zero,eq⟩ := rev y
    exact ⟨f x,Wing.mem_center_iff.mpr ⟨(present _).mpr ⟨x,rfl⟩,zero⟩,eq⟩

theorem sevenBad : Seven := by
  rintro ⟨U,hU,small⟩
  refine Clique.fano U 0 1 2 3 4 5 6 ?_ ?_ ((vanishing U).mp (Nat.eq_zero_of_le_zero small))
  · intro a b c
    exact ⟨_,(hU _).mpr ⟨![a,b,c],rfl⟩,rfl,rfl,rfl⟩
  intro z hz
  obtain ⟨x,rfl⟩ := (hU z).mp hz
  exact ⟨rfl,rfl,rfl,rfl⟩

end GroupOptimization.GeneralDeltaIP.Readout
