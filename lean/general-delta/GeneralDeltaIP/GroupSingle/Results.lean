import GeneralDeltaIP.GroupSingle.Choice

/-! # A physical evaluation detects swaps in at most one group

If two groups are detected, pinning the evaluation leaves a clean
section surjecting onto the code. The sum of the two swaps belongs to
its kernel, contradicting maximality of the clean dimension.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Module Function Wing Block
open scoped Classical

namespace Single

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {a b : M}

theorem prepare (grp : Grouped T L s r g C) (ab : g a = g b) (det : Detects L d a b) :
    ∃ x ∈ L, x (.inl d) = 1 ∧ codeMap E g x = 0 ∧
      support (marks E M x) = {a,b} := by
  obtain ⟨x,⟨hx,eq⟩,nz⟩ := det
  have twice (z : Bits M) : z + z = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
  have ne : a ≠ b := by
    rintro rfl
    rw [pair,twice] at eq
    have zero : x = 0 := grp.inj hx L.zero_mem (eq.trans (map_zero _).symm)
    exact nz (congrFun zero _)
  refine ⟨x,hx,(by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz,?_,eq ▸ support_pair ne⟩
  change collapse g (marks E M x) = 0
  rw [eq,collapse_pair,ab,pair]
  exact funext fun _ ↦ CharTwo.add_self_eq_zero _

end Single

theorem oneGroup : OneGroup := by
  intro E M I _ _ _ T L s r g C d a b u v even mx grp ab uv da du
  by_contra ne
  obtain ⟨x,hx,xd,cx,sx⟩ := Single.prepare grp ab da
  obtain ⟨y,hy,yd,cy,sy⟩ := Single.prepare grp uv du
  have xa : a ∈ support (marks E M x) := sx.symm ▸ Set.mem_insert ..
  have yu : u ∈ support (marks E M y) := sy.symm ▸ Set.mem_insert ..
  obtain ⟨D,f,rep,sub,left,right,test⟩ :=
    Single.select grp ab uv ne da du (grp.mark hx xa) (grp.mark hy yu)
  have rx : x ∈ restricted L D := mem_restricted.mpr ⟨hx,sx.symm ▸ left⟩
  have ry : y ∈ restricted L D := mem_restricted.mpr ⟨hy,sy.symm ▸ right⟩
  let H := center (restricted L D) {Sum.inl d}
  have sec : Section T H := (grp.sectioned.pin _).pin _
  have upper := (mx.2 H sec (Single.clean grp even test)).1
  have mem : x - y ∈ H := by
    refine mem_center_iff.mpr ⟨(restricted L D).sub_mem rx ry,?_⟩
    rintro i (rfl : i = Sum.inl d)
    simp [xd,yd]
  have nz : x - y ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,sy,Set.mem_insert_iff,Set.mem_singleton_iff] at xa
    exact ne (xa.elim (fun e ↦ congrArg g e) (fun e ↦ (congrArg g e).trans uv.symm))
  have onto := Single.onto grp rep sub rx xd cx
  have lower := Single.strict H (codeMap E g) onto mem nz (by rw [map_sub,cx,cy,sub_zero])
  exact lower.not_ge (upper.trans_eq grp.rank.symm)

end GroupOptimization.GeneralDeltaIP.Relations
