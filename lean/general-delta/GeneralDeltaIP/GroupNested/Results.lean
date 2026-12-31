import GeneralDeltaIP.GroupNested.Triple

/-! # Two physical parity tests in one group cannot cross

Pin the two tests and discard all marks except the three witnesses
and one representative in each other group. This gives a clean section
realizing the entire code with more active marks than a maximum allows.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Module Function Block Wing
open scoped Classical

namespace Nesting

variable {E M I : Type} [Fintype M] [Fintype I]
    {T L : Rel E M} {s r : ℕ} {g : M → I} {C : Space I}
    {i : I} {F G : Set M} {d e : E}

theorem impossible [Fintype E] (p : Triple g i F G)
    (grp : Grouped T L s r g C) (maximum : Maximum T s r)
    (all : active L = Set.univ) (readF : Reads L d F) (readG : Reads L e G) :
    False := by
  let H := center (restricted L p.kept) {Sum.inl d,Sum.inl e}
  have sec : Section T H := (grp.sectioned.pin _).pin _
  have clean : Clean H := by
    intro x hx ne
    obtain ⟨old,pinned⟩ := mem_center_iff.mp hx
    obtain ⟨mem,sub⟩ := mem_restricted.mp old
    have eq := (p.pin sub).mp ⟨(readF x mem).symm.trans (pinned _ (.inl rfl)),
      (readG x mem).symm.trans (pinned _ (.inr rfl))⟩
    have nz : codeMap E g x ≠ 0 := by
      intro zero
      have vanish (j) : marks E M x (p.f j) = 0 :=
        (p.at_rep sub (eq.1.trans eq.2.symm) j).symm.trans (congrFun zero j)
      apply ne
      refine grp.inj mem L.zero_mem ?_
      rw [map_zero]
      funext a
      by_contra hit
      rcases sub hit with rfl|rfl|⟨j,rfl⟩
      · exact hit (eq.1.trans (vanish i))
      · exact hit (eq.2.trans (vanish i))
      exact hit (vanish j)
    exact (grp.weight _ (grp.code mem) nz).trans (collapse_wt _ _)
  have lift (c : Bits I) (hc : c ∈ C) : ∃ x ∈ H, codeMap E g x = c ∧
      ∀ a ∈ p.kept, x (.inr a) = c (g a) := by
    let z := p.kept.indicator (c ∘ g)
    have sub : support z ⊆ p.kept := Set.support_indicator_subset ..
    have read (a) (ha : a ∈ p.kept) : z a = c (g a) := Set.indicator_of_mem ha _
    have rep (j) : z (p.f j) = c j := (read _ (.inr (.inr ⟨j,rfl⟩))).trans
      (congrArg c (p.left j))
    have ha : z p.a = z (p.f i) := by rw [read _ (.inl rfl),p.ga,rep]
    have hb : z p.b = z (p.f i) := by rw [read _ (.inr (.inl rfl)),p.gb,rep]
    have eq : collapse g z = c :=
      funext fun j ↦ (p.at_rep sub (ha.trans hb.symm) j).trans (rep j)
    obtain ⟨x,hx,hz⟩ := grp.lift (sub.trans (all.symm ▸ Set.subset_univ _)) (eq.symm ▸ hc)
    refine ⟨x,mem_center_iff.mpr ⟨mem_restricted.mpr ⟨hx,by rwa [hz]⟩,?_⟩,
      (congrArg (collapse g) hz).trans eq,fun a h ↦ (congrFun hz a).trans (read a h)⟩
    obtain ⟨zeroF,zeroG⟩ := (p.pin sub).mpr ⟨ha,hb⟩
    rintro _ (rfl|rfl)
    · rw [readF _ hx,hz,zeroF]
    rw [readG _ hx,hz,zeroG]
  have onto : C ≤ H.map (codeMap E g) := by
    intro c hc
    obtain ⟨x,hx,eq,_⟩ := lift c hc
    exact ⟨x,hx,eq⟩
  have lower : s ≤ finrank (ZMod 2) H := grp.rank.symm.trans_le
    ((Submodule.finrank_mono onto).trans (Submodule.finrank_map_le _ _))
  have sub : p.kept ⊆ active H := by
    intro a ha
    obtain ⟨c,hc,nz⟩ := grp.full (g a)
    obtain ⟨x,hx,_,read⟩ := lift c hc
    exact ⟨x,hx,(read a ha).trans_ne nz⟩
  obtain ⟨upper,limit⟩ := maximum.2 H sec clean
  exact p.size.not_ge ((Set.ncard_le_ncard sub).trans
    ((limit (le_antisymm upper lower)).trans_eq grp.count.symm))

end Nesting

theorem nested : Nested := by
  intro E M I _ _ _ T L s r g C d e i F G _ maximum grp all litF litG
  by_cases sub : F ⊆ G
  · exact .inl sub
  by_cases rev : G ⊆ F
  · exact .inr (.inl rev)
  refine .inr (.inr (Set.disjoint_left.mpr ?_))
  intro c hc hc'
  obtain ⟨a,ha,outA⟩ := Set.not_subset.mp sub
  obtain ⟨b,hb,outB⟩ := Set.not_subset.mp rev
  choose f _ inv using grp.cover
  let t := update f i c
  have left : LeftInverse g t := by
    intro j
    by_cases eq : j = i
    · subst j
      rw [show t i = c from update_self ..]
      exact litF.1.2.1 hc
    rw [show t j = f j from update_of_ne eq ..]
    exact inv j
  have both : t i ∈ F ∩ G := by rw [show t i = c from update_self ..]; exact ⟨hc,hc'⟩
  let p : Nesting.Triple g i F G :=
    ⟨a,b,t,left,both,⟨ha,outA⟩,⟨hb,outB⟩,litF.1.2.1,litG.1.2.1⟩
  exact Nesting.impossible p grp maximum all litF.2 litG.2

end GroupOptimization.GeneralDeltaIP.Relations
