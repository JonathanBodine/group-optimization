import GeneralDeltaIP.BlockGood.Bit

/-! # A surviving label for the boundary bit

A private word clears a block without changing the outside entries
or the bit. If the cleared word also has zero bit, its block reading
comes from a private word with zero slots, so the entire reading vanishes.
-/

namespace GroupOptimization.GeneralDeltaIP.Block.GoodExpansion

open Binary Function

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2}

theorem clear (hp : Private B D I) (x : ι → ZMod 2) (hx : x ∈ B) :
    ∃ y ∈ B, (∀ i ∈ D ∩ I, y i = 0) ∧ (∀ i ∉ D, y i = x i) ∧
      restrictCoords (ZMod 2) D (x - y) ∈ sectionSpace B D := by
  obtain ⟨z,⟨hz,sub,agree⟩,_⟩ := hp x
  have outside (i) (hi : i ∉ D) : z i = 0 := by_contra fun ne ↦ hi (sub ne)
  refine ⟨x - z,B.sub_mem hx hz,fun i hi ↦ sub_eq_zero.mpr (agree i hi).symm,?_,?_⟩
  · exact fun i hi ↦ by simp [outside i hi]
  rw [sub_sub_cancel]
  exact mem_sectionSpace.mpr ⟨z,hz,funext fun i ↦ outside i i.property,rfl⟩

private theorem vanishes (hp : Private B D I) (bit : Bit B D f)
    {x : ι → ZMod 2} (hx : x ∈ B) (pins : ∀ i ∈ D ∩ I, x i = 0) (zero : f x = 0) :
    ∀ j ∈ D, x j = 0 := by
  obtain ⟨z,hz,out,eq⟩ := mem_sectionSpace.mp ((bit x hx).mp zero)
  have sub : support z ⊆ D :=
    fun i hi ↦ by_contra fun hn ↦ hi (congrFun out ⟨i,hn⟩)
  have he (i) (hi : i ∈ D) : z i = x i := congrFun eq ⟨i,hi⟩
  have trivial : z = 0 := (hp 0).unique
    ⟨hz,sub,fun i hi ↦ (he i hi.1).trans (pins i hi)⟩
    ⟨B.zero_mem,by simp,fun _ _ ↦ rfl⟩
  exact fun j hj ↦ (he j hj).symm.trans (congrFun trivial j)

theorem marker [Fintype ι] (hp : Private B D I) (one : cutOrder B D = 1) (bit : Bit B D f) :
    ∃ j : ι, j ∈ D ∧ ∀ x ∈ B, (∀ i ∈ D ∩ I, x i = 0) → f x = x j := by
  obtain ⟨_,⟨x,hx,rfl⟩,val⟩ := nonloop one bit 1
  change f x = 1 at val
  obtain ⟨y,hy,slots,_,diff⟩ := clear hp x hx
  have fy : f y = 1 := by
    have e := (bit _ (B.sub_mem hx hy)).mpr diff
    rw [map_sub,sub_eq_zero,val] at e
    exact e.symm
  have ex : ∃ j ∈ D, y j ≠ 0 := by
    by_contra! zero
    have yz : restrictCoords (ZMod 2) D y = 0 := funext fun i ↦ zero i i.property
    exact one_ne_zero (fy.symm.trans ((bit y hy).mpr (by rw [yz]; exact Submodule.zero_mem _)))
  obtain ⟨j,hj,ne⟩ := ex
  have yj : y j = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ ne
  refine ⟨j,hj,?_⟩
  intro w hw pins
  have atj := vanishes hp bit (B.sub_mem hw (B.smul_mem (f w) hy))
    (fun i hi ↦ by simp [pins i hi,slots i hi]) (by simp [fy]) j hj
  exact Eq.symm (by simpa [yj,sub_eq_zero] using atj)

end GroupOptimization.GeneralDeltaIP.Block.GoodExpansion
