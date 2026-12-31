import GeneralDeltaIP.TerminalFan.Basic
import GeneralDeltaIP.TerminalStar.Results
import GeneralDeltaIP.TerminalBranch.Vertices

/-! # The projected spokes form a star or include two disjoint edges -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

private theorem four_of_not_simple {V : Type} [Fintype V] {x y : Bits V}
    (sx : Simple x) (sy : Simple y) (bad : ¬ Simple (x+y)) : wt (x+y) = 4 := by
  have dis : Disjoint (support x) (support y) := by
    apply Set.disjoint_left.mpr
    intro i hx hy
    obtain ⟨a,xa⟩ := Star.end_at sx hx
    obtain ⟨b,yb⟩ := Star.end_at sy hy
    exact bad (.inr ⟨a,b,by rw [xa,yb,show pair b i = pair i b from add_comm ..,pair_chain]⟩)
  have eq : support (x+y) = support x ∪ support y := by
    ext v
    by_cases hit : x v = 0
    · simp [mem_support,hit]
    have zero : y v = 0 := not_ne_iff.mp (Set.disjoint_left.mp dis
      (show v ∈ support x from hit))
    simp [mem_support,zero]
  have two {z : Bits V} (s : Simple z) (nz : z ≠ 0) : (support z).ncard = 2 := by
    obtain ⟨a,b,rfl⟩ := s.resolve_left nz
    have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
    rw [support_pair ne,Set.ncard_pair ne]
  have nx : x ≠ 0 := by rintro rfl; exact bad (by rwa [zero_add])
  have ny : y ≠ 0 := by rintro rfl; exact bad (by rwa [add_zero])
  rw [wt,eq,Set.ncard_union_eq dis,two sx nx,two sy ny]

theorem fanOrCross : FanOrCross := by
  intro K _ _ _ M V _ _ S Q H e p t h f sk
  let D := (h.comp p) '' outside S H
  have one : ∀ z ∈ D, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases eq : x = e
    · exact .inl (by rw [eq,LinearMap.comp_apply,f.pivot.zero,map_zero])
    exact sk.edges _ ⟨x,⟨hx.1,eq⟩,rfl⟩
  by_cases two : ∀ z ∈ D, ∀ w ∈ D, Simple (z+w)
  · obtain ⟨c,center⟩ := star D one two (f.projected_rank sk)
    refine .inl ⟨c,fun x hx ↦ ?_⟩
    rw [← f.pivot.shifts _ hx]
    exact center _ ⟨x,hx,rfl⟩
  push Not at two
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,bad⟩ := two
  have sa := one _ ⟨a,ha,rfl⟩
  have sb := one _ ⟨b,hb,rfl⟩
  have ae : a ≠ e := by
    intro eq
    exact bad (by rw [eq,LinearMap.comp_apply,f.pivot.zero,map_zero,zero_add]; exact sb)
  have be : b ≠ e := by
    intro eq
    exact bad (by rw [eq,LinearMap.comp_apply _ _ e,f.pivot.zero,map_zero,add_zero]; exact sa)
  have ab : a ≠ b := by
    rintro rfl
    exact bad (.inl (twice _))
  obtain ⟨c,shape,ac,bc⟩ := f.third ⟨ha,ae⟩ ⟨hb,be⟩ ab
  refine .inr ⟨a,b,c,shape,ab,ac,bc,?_⟩
  have four := four_of_not_simple sa sb bad
  rw [← map_add,LinearMap.comp_apply,f.pivot.fixes _ (f.pivot.cross hb ha)] at four
  exact four

end GroupOptimization.GeneralDeltaIP.Terminal
