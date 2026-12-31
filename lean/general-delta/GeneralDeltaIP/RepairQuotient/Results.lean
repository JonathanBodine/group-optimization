import GeneralDeltaChallenges.RepairMatch
import GeneralDeltaIP.RepairBasics.Results

/-! # Matching modulo the two spaces of marks with zero physical reading -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations

theorem matchSpec : MatchSpec := by
  intro E M T R z
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,eq⟩,rfl⟩
    exact ⟨x,hx,y,hy,sub_eq_zero.mp (LinearMap.mem_ker.mp eq),rfl⟩
  rintro ⟨x,hx,y,hy,eq,rfl⟩
  exact ⟨(x,y),⟨⟨hx,hy⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr eq)⟩,rfl⟩

private theorem lift_null {E M : Type} {T : Relations.Rel E M} {m : Bits M}
    (hm : m ∈ nullMarks T) : ∃ a ∈ T, phys E M a = 0 ∧ marks E M a = m := by
  obtain ⟨a,ha,rfl⟩ := hm
  obtain ⟨mem,zero⟩ := mem_cut.mp ha
  exact ⟨a,mem,funext fun i ↦ zero _ ⟨i,trivial,rfl⟩,rfl⟩

theorem matchQuotient : MatchQuotient := by
  intro E M _ _ T R h ker z
  rw [matchSpec T R z]
  constructor
  · rintro ⟨x,hx,y,hy,eq,out⟩
    exact ⟨x,hx,y,hy,congrArg h eq,out⟩
  rintro ⟨x,hx,y,hy,eq,out⟩
  have diff : marks E M x - marks E M y ∈ nullMarks T ⊔ nullMarks R := by
    rw [← ker,LinearMap.mem_ker,map_sub,eq,sub_self]
  obtain ⟨u,hu,v,hv,sum⟩ := Submodule.mem_sup.mp diff
  obtain ⟨a,ha,pa,rfl⟩ := lift_null hu
  obtain ⟨b,hb,pb,rfl⟩ := lift_null hv
  refine ⟨x-a,T.sub_mem hx ha,y+b,R.add_mem hy hb,?_,?_⟩
  · rw [map_sub,map_add,sub_eq_iff_eq_add,add_assoc,add_comm (marks E M b),sum]
    exact (add_sub_cancel _ _).symm
  rw [map_sub,map_add,pa,pb,sub_zero,add_zero,out]

end GroupOptimization.GeneralDeltaIP.PairRepair
