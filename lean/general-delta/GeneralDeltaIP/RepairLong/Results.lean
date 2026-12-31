import GeneralDeltaIP.RepairFlat.Results
import GeneralDeltaIP.RepairLift.Results
import GeneralDeltaIP.RepairLine.Results
import GeneralDeltaIP.RepairRecover.Results
import GeneralDeltaIP.RepairActive.Results
import GeneralDeltaIP.RepairRank.Results

/-! # Removing a long elementary word costs at most the rank drop -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem longStep : LongStep := by
  intro I _ U O n lim x elem lng
  have low : 2 ≤ longBound n := le_trans (by omega) (cut_min n n)
  obtain ⟨m,t,s,lo,triple,high,pos,bnd,base,top⟩ :=
    flatInterval U O n lim (elementaryLine U O _ low x elem lng)
  obtain ⟨_,⟨K,rfl⟩,_,wide,dim⟩ := top.1
  have short := shortOnFlat U O K m s (by omega) base dim (wide.lower (by omega))
  obtain ⟨V,lift,small⟩ := shortLift U O K m short (wide.lower triple)
  refine ⟨V,lift.1,s,pos,bnd,?_,?_⟩
  · have eq := (liftSplit U V K ∅ lift (Set.empty_subset K)).2
    rw [cut_empty,cut_empty,dim,add_comm] at eq
    exact eq
  intro Z sect three
  by_contra! large
  let u := n-s+1
  have le : u ≤ n := by unfold u; omega
  have witness := exactRank V O u ⟨Z,sect,three,large⟩
  obtain ⟨H,D,pins⟩ := reducePins V O K u witness
  have bound := (markRankBound _ _ _ _ _ _ pins lift.2.1).trans (markRank_mono le)
  have support_le := smallActive _ O _ _ bound (smallOnPins V O K H m lift.2.1 pins.valid.1 small)
  have tooBig := (recoverWitness U V O K H D u lift pins (wide.lower
    ((Nat.add_le_add support_le (Nat.mul_le_mul_left 2 (dim.le.trans bnd))).trans high))).bound lim
  rw [dim] at tooBig
  unfold u at tooBig
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
