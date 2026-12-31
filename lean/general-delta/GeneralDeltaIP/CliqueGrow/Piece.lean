import GeneralDeltaIP.CliqueGrow.Basic
import GeneralDeltaIP.CliqueComponents.Split
import GeneralDeltaIP.Pair.Restrict

/-! # Finding a component with a nontrivial lift -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Grow

open Relations Function Block

variable {E : Type} {A Y : Space E} {S R : Set E} {w : Relations.Bits E}

theorem piece [Fintype E] {f : Relations.Bits E →ₗ[ZMod 2] ZMod 2}
    (hit : ∃ x ∈ Y, f x ≠ 0) :
    ∃ R, Component Y R ∧ ∃ x ∈ Pair.onSet Y R, f x ≠ 0 := by
  obtain ⟨tag,ind,comp⟩ := splitComponents Y
  obtain ⟨x,hx,nz⟩ := hit
  by_contra fail
  apply nz
  have all : (region tag Finset.univ).indicator x ∈ LinearMap.ker f := by
    apply Table.on_union
    intro c
    by_cases mem : c.val ∈ Set.range tag
    · obtain ⟨i,hi⟩ := mem
      rw [← hi]
      have sub : (fiber tag (tag i)).indicator x ∈ Pair.onSet Y (fiber tag (tag i)) :=
        Pair.mem_onSet.mpr ⟨ind {tag i} x hx,Set.support_indicator_subset ..⟩
      exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ fail ⟨_,comp i,_,sub,ne⟩)
    have empty : fiber tag c.val = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i h ↦ mem ⟨i,h⟩
    rw [empty,Set.indicator_empty]
    exact Submodule.zero_mem _
  simpa [region] using LinearMap.mem_ker.mp all

/-- If a whole nonzero piece of the projection lifted unchanged, the
corresponding coordinates outside the erased support would split off. -/
theorem missing (comp : Component A S) (hw : Pair.Elementary (Pair.onSet A S) w)
    (closed : ClosedOn ((Pair.onSet A S).map (eraseWord w)) R)
    {x : Relations.Bits E} (hx : x ∈ Pair.onSet ((Pair.onSet A S).map (eraseWord w)) R)
    (nx : x ≠ 0) :
    ∃ y ∈ Pair.onSet ((Pair.onSet A S).map (eraseWord w)) R, y ∉ Pair.onSet A S := by
  let D := R ∩ (S \ support w)
  have ne : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    have hr := (Pair.mem_onSet.mp hx).2 (show i ∈ support x from hi)
    obtain ⟨z,hz,rfl⟩ := (Pair.mem_onSet.mp hx).1
    have out : i ∈ (support w)ᶜ := by
      by_contra miss
      exact hi (Set.indicator_of_notMem miss z)
    have zi : i ∈ support z :=
      fun h ↦ hi ((Set.indicator_of_mem out z).trans h)
    exact ⟨i,hr,(Pair.mem_onSet.mp hz).2 zi,out⟩
  by_contra! lift
  have split : ClosedOn A D := by
    intro y hy
    have ys : S.indicator y ∈ Pair.onSet A S :=
      Pair.mem_onSet.mpr ⟨comp.2.1 _ hy,Set.support_indicator_subset ..⟩
    have localmem := closed _ ⟨_,ys,rfl⟩
    have mem := lift _ (Pair.mem_onSet.mpr ⟨localmem,Set.support_indicator_subset ..⟩)
    have eq : D.indicator y = R.indicator (eraseWord w (S.indicator y)) := by
      funext i
      change D.indicator y i = R.indicator ((support w)ᶜ.indicator (S.indicator y)) i
      by_cases r : i ∈ R <;> by_cases s : i ∈ S <;> by_cases a : i ∈ support w <;>
        simp [D,r,s,a]
    exact eq.symm ▸ (Pair.mem_onSet.mp mem).1
  have eq := comp.2.2 D (fun _ h ↦ h.2.1) ne split
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw.2.1
  have hit : i ∈ support w := hi
  exact (eq.symm.subset ((Pair.mem_onSet.mp hw.1).2 hit)).2.2 hit

end GroupOptimization.GeneralDeltaIP.Clique.Grow
