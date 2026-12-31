import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.GroupAppend.Results
import GeneralDeltaIP.GroupNew.Results
import GeneralDeltaIP.GroupShort.Results

/-! # New marks lift in pairs with zeros on the old support -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem fresh : Fresh := by
  rintro E M I _ _ _ T L s r g C y even mx grp maximal step ⟨b,new,nz⟩
  obtain ⟨u,hu,wt'⟩ := shortLift T L s r g C y even mx grp step
  have ext := step.shift grp.le hu
  have zn : u (.inr b) = 0 := by_contra fun ne ↦ new ⟨u,hu,ne⟩
  have hit : marks E M (y+u) b ≠ 0 := by
    change y (.inr b) + u (.inr b) ≠ 0
    rwa [zn,add_zero]
  obtain ⟨a,ne,eq⟩ := light_pair (z := marks E M (y+u)) (even _ ext.1) wt' hit
  have off : a ∉ active L := by
    intro old
    obtain ⟨g',gr,larger⟩ := append T L s r g C _ a b grp ext old new eq
    have le := maximal _ g' C gr
    rw [larger,Set.ncard_insert_of_notMem new] at le
    omega
  have zero := twoNew T L s r g C _ a b mx grp ext off new ne eq
  have back : (live L)ᶜ.indicator y = y+u := by
    funext j
    by_cases h : j ∈ live L
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),zero j h]
    have uj : u j = 0 := by_contra fun n ↦ h ⟨u,hu,n⟩
    rw [Set.indicator_of_mem (Set.mem_compl h),Pi.add_apply,uj,add_zero]
  rw [back,eq]
  exact ⟨Set.ncard_eq_two.mpr ⟨a,b,ne,support_pair ne⟩,ext.1⟩

end GroupOptimization.GeneralDeltaIP.Relations
