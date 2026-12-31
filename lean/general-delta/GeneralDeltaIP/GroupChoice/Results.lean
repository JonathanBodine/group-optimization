import GeneralDeltaChallenges.RelationGroups

/-! # Starting with singleton groups and maximizing active support -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Finset Module
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {T H : Rel E M} {s r : ℕ}

private theorem mark_inj (clean : Clean H) :
    Set.InjOn (marks E M) (H : Set (Bits (E ⊕ M))) := by
  intro x hx y hy eq
  by_contra ne
  have h := clean (x-y) (H.sub_mem hx hy) (sub_ne_zero.mpr ne)
  rw [map_sub,eq,sub_self] at h
  simp [wt] at h

private theorem inhabited_active (clean : Clean H) (pos : 0 < finrank (ZMod 2) H) :
    Nonempty ↥(active H) := by
  have ne : H ≠ ⊥ := by
    intro h
    subst H
    exact pos.ne (by simp)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have live : marks E M x ≠ marks E M 0 := fun h ↦ nz (mark_inj clean hx H.zero_mem h)
  rw [map_zero] at live
  obtain ⟨a,ha⟩ := Function.ne_iff.mp live
  exact ⟨⟨a,x,hx,ha⟩⟩

omit [Fintype E] in
private theorem read_active {g : M → ↥(active H)} (inv : LeftInverse g Subtype.val)
    {z : Bits M} (hz : support z ⊆ active H) (i : active H) :
    collapse g z i = z i.val := by
  change ∑ a ∈ (Block.fiber g i).toFinset, z a = z i.val
  rw [sum_eq_single_of_mem i.val (Set.mem_toFinset.mpr (inv i))]
  intro a ha ne
  by_contra nz
  let j : active H := ⟨a,hz nz⟩
  have h : g j.val = i := Set.mem_toFinset.mp ha
  exact ne (congrArg Subtype.val ((inv j).symm.trans h))

private theorem initial (sec : Section T H) (clean : Clean H)
    (rank : finrank (ZMod 2) H = s) (size : (active H).ncard = r) (pos : 0 < s) :
    ∃ (g : M → active H) (C : Space (active H)), Grouped T H s r g C := by
  have := inhabited_active clean (rank.symm ▸ pos)
  let g := invFun (Subtype.val : active H → M)
  have inv : LeftInverse g Subtype.val := leftInverse_invFun Subtype.val_injective
  have supp (x) (hx : x ∈ H) : support (marks E M x) ⊆ active H :=
    fun _ h ↦ ⟨x,hx,h⟩
  have recover {z w : Bits M} (hz : support z ⊆ active H) (hw : support w ⊆ active H)
      (eq : collapse g z = collapse g w) : z = w := by
    funext a
    by_cases ha : a ∈ active H
    · let i : active H := ⟨a,ha⟩
      exact (read_active inv hz i).symm.trans ((congrFun eq i).trans (read_active inv hw i))
    exact (not_ne_iff.mp fun h ↦ ha (hz h)).trans (not_ne_iff.mp fun h ↦ ha (hw h)).symm
  refine ⟨g,H.map (codeMap E g),sec,?_,fun i ↦ ⟨i.val,i.property,inv i⟩,?_,?_,?_,
    mark_inj clean,?_⟩
  · rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  · have inj : Injective ((codeMap E g).comp H.subtype) := by
      intro x y eq
      exact Subtype.ext (mark_inj clean x.property y.property
        (recover (supp _ x.property) (supp _ y.property) eq))
    have h := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_comp,Submodule.range_subtype,rank] at h
  · intro i
    obtain ⟨x,hx,nz⟩ := i.property
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    exact (read_active inv (supp _ hx) i).symm ▸ nz
  · rintro _ ⟨x,hx,rfl⟩ nz
    have nx : x ≠ 0 := by
      rintro rfl
      exact nz (map_zero _)
    have eq : Subtype.val '' support (codeMap E g x) = support (marks E M x) := by
      ext a
      constructor
      · rintro ⟨i,hi,rfl⟩
        change marks E M x i.val ≠ 0
        rw [← read_active inv (supp _ hx) i]
        exact hi
      intro h
      let i : active H := ⟨a,supp x hx h⟩
      refine ⟨i,?_,rfl⟩
      change collapse g (marks E M x) i ≠ 0
      rw [read_active inv (supp _ hx)]
      exact h
    have h := clean x hx nx
    rwa [wt,← eq,Set.ncard_image_of_injective _ Subtype.val_injective] at h
  · intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨supp x hx,x,hx,rfl⟩
    rintro ⟨hz,x,hx,eq⟩
    exact ⟨x,hx,recover (supp _ hx) hz eq⟩

theorem chooseGroups : ChooseGroups := by
  intro E M _ _ T s r mx pos
  obtain ⟨H,sec,clean,rank,size⟩ := mx.1
  obtain ⟨g,C,start⟩ := initial sec clean rank size pos
  let feasible := univ.filter fun S : Set M ↦
    ∃ (I : Type) (_ : Fintype I) (L : Rel E M) (f : M → I) (V : Space I),
      Grouped T L s r f V ∧ active L = S
  have ne : feasible.Nonempty :=
    ⟨active H,mem_filter.mpr ⟨mem_univ _,active H,inferInstance,H,g,C,start,rfl⟩⟩
  obtain ⟨S,hs,best⟩ := feasible.exists_max_image Set.ncard ne
  obtain ⟨I,inst,L,f,V,groups,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨I,inst,L,f,V,groups,?_⟩
  intro J _ L' f' V' groups'
  exact best _ (mem_filter.mpr ⟨mem_univ _,J,inferInstance,L',f',V',groups',rfl⟩)

end GroupOptimization.GeneralDeltaIP.Relations
