import GeneralDeltaChallenges.RelationLiteral
import GeneralDeltaIP.GroupReps.Basic

/-! # A physical coordinate detecting one swap

Keep the representatives and the extra mark, and pin the detecting
coordinate. Clearing the extra mark gives the original representative
space. Clearing the physical coordinate gives the inverse operation.
Thus the new clean section has the same rank, so it cannot use both
marks of the swap in addition to every other representative.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Module Function Block Wing
open scoped Classical

variable {E M I : Type} [Fintype E] [Fintype M] [Fintype I] {T L : Rel E M}
    {s r : ℕ} {g : M → I} {C : Space I} {f : I → M} {d : E} {a : M}

private theorem bound_section (grp : Grouped T L s r g C) (mx : Maximum T s r)
    (rep : Reps L g f) {w : Bits (E ⊕ M)} (hw : w ∈ L)
    (ha : w (.inr a) = 1) (hd : w (.inl d) = 1) (code : codeMap E g w = 0)
    (supp : support (marks E M w) ⊆ insert a (Set.range f)) :
    let K := center (restricted L (insert a (Set.range f))) {Sum.inl d}
    (active K).ncard ≤ r ∧
    ∀ x ∈ restricted L (Set.range f), x - x (.inl d) • w ∈ K := by
  intro K
  let J := restricted L (insert a (Set.range f))
  have wj : w ∈ J := mem_restricted.mpr ⟨hw,supp⟩
  have sec : Section T K := (grp.sectioned.pin _).pin _
  have into (x) (hx : x ∈ restricted L (Set.range f)) : x - x (.inl d) • w ∈ K := by
    obtain ⟨hl,hs⟩ := mem_restricted.mp hx
    have xj : x ∈ J := mem_restricted.mpr ⟨hl,hs.trans (Set.subset_insert _ _)⟩
    refine mem_center_iff.mpr ⟨J.sub_mem xj (J.smul_mem _ wj),?_⟩
    rintro _ rfl
    simp [hd]
  have clean : Clean K := by
    intro x hx nx
    obtain ⟨xj,pin⟩ := mem_center_iff.mp hx
    have nz : codeMap E g x ≠ 0 := by
      intro zero
      let t := x (.inr a)
      have small : x - t • w ∈ restricted L (Set.range f) := by
        obtain ⟨hl,hs⟩ := mem_restricted.mp (J.sub_mem xj (J.smul_mem t wj))
        refine mem_restricted.mpr ⟨hl,fun m hm ↦ ?_⟩
        rcases hs hm with rfl|old
        · apply False.elim
          apply hm
          change (x - t • w) (.inr m) = 0
          simp [ha,t]
        exact old
      have eq : x - t • w = 0 := by
        apply congrArg Subtype.val (Representatives.unique grp rep
          (a₁ := ⟨_,small⟩) (a₂ := 0) ?_)
        change codeMap E g (x - t • w) = codeMap E g 0
        rw [map_sub,map_smul,zero,code,smul_zero,sub_zero,map_zero]
      have hxw := sub_eq_zero.mp eq
      have ht : t = 0 := by
        have h := congrFun hxw (.inl d)
        rw [pin _ rfl,Pi.smul_apply,hd,smul_eq_mul,mul_one] at h
        exact h.symm
      exact nx (hxw.trans (by rw [ht,zero_smul]))
    exact (grp.weight _ (grp.code (mem_restricted.mp xj).1) nz).trans (collapse_wt g _)
  have le : C ≤ K.map (codeMap E g) := by
    rw [← Representatives.onto grp rep]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,into x hx,by rw [map_sub,map_smul,code,smul_zero,sub_zero]⟩
  have low : s ≤ finrank (ZMod 2) K := by
    rw [← grp.rank]
    exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  obtain ⟨upper,limit⟩ := mx.2 K sec clean
  exact ⟨limit (le_antisymm upper low),into⟩

theorem testRep : TestRep := by
  intro E M I _ _ _ T L s r g C d f a _ mx grp rep det
  obtain ⟨w,⟨hw,hwmark⟩,hit⟩ := det
  have hd : w (.inl d) = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hit
  have fresh : a ∉ Set.range f := by
    rintro ⟨i,rfl⟩
    have eq : w = 0 := by
      apply grp.inj hw L.zero_mem
      rw [hwmark,rep.2 i,pair,map_zero]
      funext m
      exact CharTwo.add_self_eq_zero _
    exact hit (eq ▸ rfl)
  have ne : a ≠ f (g a) := fun h ↦ fresh ⟨_,h.symm⟩
  have val (m) : w (.inr m) = pair a (f (g a)) m := congrFun hwmark _
  have ha : w (.inr a) = 1 := by simp [val,pair,ne]
  have hb : w (.inr (f (g a))) = 1 := by simp [val,pair,ne.symm]
  have cw : codeMap E g w = 0 := by
    change collapse g (marks E M w) = 0
    rw [hwmark,collapse_pair,rep.2,pair]
    funext i
    exact CharTwo.add_self_eq_zero _
  have supp : support (marks E M w) ⊆ insert a (Set.range f) := by
    rw [hwmark]
    intro m hm
    by_cases h : m = a
    · exact Or.inl h
    by_cases h' : m = f (g a)
    · exact Or.inr ⟨_,h'.symm⟩
    exact (hm (by simp [pair,h,h'])).elim
  obtain ⟨limit,into⟩ := bound_section grp mx rep hw ha hd cw supp
  by_contra! failure
  obtain ⟨⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩ := failure
  let K := center (restricted L (insert a (Set.range f))) {Sum.inl d}
  have all : insert a (Set.range f) ⊆ active K := by
    rintro m (rfl|⟨i,rfl⟩)
    · have zero : x (.inr m) = 0 :=
        not_ne_iff.mp fun h ↦ fresh ((mem_restricted.mp hx).2 h)
      refine ⟨_,into x hx,?_⟩
      simp [ha,zero,nx]
    by_cases h : i = g a
    · subst i
      refine ⟨_,into y hy,?_⟩
      have read : codeMap E g y (g a) = y (.inr (f (g a))) :=
        Representatives.at_rep rep (mem_restricted.mp hy).2 _
      rw [Pi.sub_apply,Pi.smul_apply,hb,smul_eq_mul,mul_one,← read]
      exact sub_ne_zero.mpr ny.symm
    have off : w (.inr (f i)) = 0 := by
      have h₁ : f i ≠ a := fun e ↦ fresh ⟨_,e⟩
      have h₂ := rep.inj.ne h
      simp [val,pair,h₁,h₂]
    obtain ⟨z,hz,nz⟩ := grp.full i
    rw [← Representatives.onto grp rep] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    refine ⟨_,into u hu,?_⟩
    rw [Pi.sub_apply,Pi.smul_apply,off,smul_zero,sub_zero]
    exact (Representatives.at_rep rep (mem_restricted.mp hu).2 i).symm.trans_ne nz
  have contra := (Set.ncard_le_ncard all).trans limit
  rw [Set.ncard_insert_of_notMem fresh,Set.ncard_range_of_injective rep.inj,
    Nat.card_eq_fintype_card,grp.count] at contra
  omega

end GroupOptimization.GeneralDeltaIP.Relations
