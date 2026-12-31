import GeneralDeltaChallenges.TableCut
import GeneralDeltaIP.GridMaximum.Results

/-! # Terminal witnesses and the kernel of the physical pins -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Module Relations Mark Block

/-- Extend the same physical pins to a basis from each list of demands.
Both extensions have size equal to the rank left after pinning. -/
theorem witnesses : Witnesses := by
  rintro E _ U P S T H m ⟨sub,ind,rank,left,right⟩
  have choose (D : Set E) (span : Spans U (D ∪ H)) :
      ∃ A ⊆ D, A.ncard = m ∧ Spans U (A ∪ H) := by
    obtain ⟨A,hA,same,count⟩ := Grid.Maximum.basis U H D
    unfold Spans at span ⊢
    rw [Set.union_comm D H] at span
    refine ⟨A,hA,Nat.add_left_cancel (count.symm.trans ((same.trans span).trans rank.symm)),?_⟩
    rw [Set.union_comm A H,same,span]
  obtain ⟨A,ha,num,sa⟩ := choose S left
  obtain ⟨B,hb,count,sb⟩ := choose T right
  exact ⟨A,ha,B,hb,num,count,sub,ind,rank,sa,sb⟩

/-- Each demand list still spans after the physical pins are set to zero. -/
theorem kernel : Kernel := by
  rintro E _ U P S T H m ⟨_,_,rank,left,right⟩
  have dim : rk U H + finrank (ZMod 2) (center U H) = finrank (ZMod 2) U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) H)
  have spans (D : Set E) (h : Spans U (D ∪ H)) : Spans (center U H) D := by
    unfold Spans at h ⊢
    apply Nat.add_right_cancel (m := rk U H)
    rw [Outside.pin_rank,h,add_comm,dim]
  exact ⟨Nat.add_left_cancel (dim.trans rank.symm),spans S left,spans T right⟩

end GroupOptimization.GeneralDeltaIP.TableCut
