import GeneralDeltaChallenges.RuralInduct
import GeneralDeltaIP.WallGraphSector.Results

/-! # Dropping redundant edges and isolated rim vertices -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Torso

theorem remove : Remove := by
  intro E V n a b H A p fit bad
  obtain ⟨e,he,extra⟩ : ∃ e ∈ H, a e = b e ∨ Adj a b (H \ {e}) (a e) (b e) := by
    by_contra no
    apply bad
    refine ⟨fun e he eq ↦ no ⟨e,he,Or.inl eq⟩,?_⟩
    intro e he d hd join
    by_contra ne
    exact no ⟨e,he,Or.inr ⟨d,⟨hd,Ne.symm ne⟩,join⟩⟩
  have same (u v : V) (ne : u ≠ v) : Adj a b H u v → Adj a b (H \ {e}) u v := by
    rintro ⟨d,hd,join⟩
    by_cases eq : d = e
    · subst d
      rcases join with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact extra.resolve_left ne
      exact (extra.resolve_left (Ne.symm ne)).flip
    exact ⟨d,⟨hd,eq⟩,join⟩
  refine ⟨e,he,extra,?_,fit.inj,fit.rim,?_,?_⟩
  · rintro _ (⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩)
    · exact fit.inside (Or.inl ⟨d,hd.1,rfl⟩)
    exact fit.inside (Or.inr ⟨d,hd.1,rfl⟩)
  · intro U sub live
    have eq : fringe a b (H \ {e}) (A \ U) U = fringe a b H (A \ U) U := by
      ext x
      constructor
      · rintro ⟨hx,y,hy,d,hd,join⟩
        exact ⟨hx,y,hy,d,hd.1,join⟩
      rintro ⟨hx,y,hy,edge⟩
      exact ⟨hx,y,hy,same y x (fun eq ↦ hx.2 (eq ▸ hy)) edge⟩
    rw [eq]
    exact fit.four U sub live
  intro S hs T ht ts tt
  exact fit.flat S hs T ht (ts.more Set.sdiff_subset) (tt.more Set.sdiff_subset)

theorem drop : Drop := by
  intro E V n a b H A p s fit iso
  have fresh : s ∉ Set.range p := by
    rintro ⟨i,eq⟩
    exact Fin.succ_ne_zero i (fit.inj (by simpa using eq))
  have old : Set.range p ⊆ Set.range (Fin.cons s p) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,Fin.cons_succ ..⟩
  refine ⟨fresh,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ ⟨fit.inside hx,fun eq ↦ iso ((Set.mem_singleton_iff.mp eq) ▸ hx)⟩
  · intro i j eq
    exact Fin.succ_injective _ (fit.inj (by simpa using eq))
  · exact fun x hx ↦ ⟨fit.rim (old hx),fun eq ↦ fresh ((Set.mem_singleton_iff.mp eq) ▸ hx)⟩
  · intro U sub live
    have inc : U ⊆ A \ Set.range (Fin.cons s p) := by
      intro x hx
      refine ⟨(sub hx).1.1,?_⟩
      rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact (sub hx).1.2 (Set.mem_singleton s)
      | succ i => exact (sub hx).2 ⟨i,by simp⟩
    have eq : fringe a b H ((A \ {s}) \ U) U = fringe a b H (A \ U) U := by
      ext x
      constructor
      · exact fun h ↦ ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩
      rintro ⟨hx,y,hy,e,he,join⟩
      refine ⟨⟨⟨hx.1,?_⟩,hx.2⟩,y,hy,e,he,join⟩
      rintro rfl
      apply iso
      rcases join with ⟨_,h⟩ | ⟨h,_⟩
      · exact Or.inr ⟨e,he,h⟩
      exact Or.inl ⟨e,he,h⟩
    rw [eq]
    exact fit.four _ inc live
  intro S hs T ht ts tt dis i j k l ij jk kl
  simpa only [Fin.cons_succ] using fit.flat S (hs.trans Set.sdiff_subset) T
    (ht.trans Set.sdiff_subset) ts tt dis i.succ j.succ k.succ l.succ
    (Fin.succ_lt_succ_iff.mpr ij) (Fin.succ_lt_succ_iff.mpr jk) (Fin.succ_lt_succ_iff.mpr kl)

theorem twoEnds : TwoEnds := by
  rintro E V _ n a b H A p fit simple ⟨e,he⟩
  have size := Set.ncard_range_of_injective fit.inj
  rw [Nat.card_fin] at size
  rw [← size]
  by_cases sub : A ⊆ Set.range p
  · have pair : ({a e,b e} : Set V) ⊆ Set.range p :=
      Set.insert_subset (sub (fit.inside (Or.inl ⟨e,he,rfl⟩)))
        (Set.singleton_subset_iff.mpr (sub (fit.inside (Or.inr ⟨e,he,rfl⟩))))
    exact (Set.ncard_pair (simple.1 e he)).symm.trans_le (Set.ncard_le_ncard pair)
  have live := Set.sdiff_nonempty.mpr sub
  have bound := fit.four _ Set.Subset.rfl live
  have rim : fringe a b H (A \ (A \ Set.range p)) (A \ Set.range p) ⊆ Set.range p := by
    intro x hx
    by_contra out
    exact hx.1.2 ⟨hx.1.1,out⟩
  exact (by decide : 2 ≤ (4 : ℕ)).trans (bound.trans (Set.ncard_le_ncard rim))

end GroupOptimization.GeneralDeltaIP.Rural
