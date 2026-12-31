import GeneralDeltaChallenges.SwitchTemplates

/-! # Rows of a largest split family are templates away from its witnesses -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations
open scoped Classical

variable {I V : Type} {A : I → Bits V} {D : Set I} {X Z : Set V} {i : I}

/-- At most one old row can agree with the new one on the current coordinates.
One extra coordinate therefore suffices to preserve injectivity. -/
private theorem enlarge (inj : Set.InjOn (restrictions A X) D)
    (sep : ∀ j ∈ D, ∃ v ∈ Z, A i v ≠ A j v) :
    ∃ P ⊆ Z, P.Subsingleton ∧ Set.InjOn (restrictions A (X ∪ P)) (insert i D) := by
  have extra : ∃ P ⊆ Z, P.Subsingleton ∧ ∀ j ∈ D, restrictions A X i = restrictions A X j →
      ∃ v ∈ P, A i v ≠ A j v := by
    by_cases hit : ∃ j ∈ D, restrictions A X i = restrictions A X j
    · obtain ⟨j,hj,eq⟩ := hit
      obtain ⟨v,hv,diff⟩ := sep j hj
      refine ⟨{v},Set.singleton_subset_iff.mpr hv,Set.subsingleton_singleton,?_⟩
      intro k hk same
      obtain rfl := inj hj hk (eq.symm.trans same)
      exact ⟨v,rfl,diff⟩
    · exact ⟨∅,Set.empty_subset _,Set.subsingleton_empty,fun j hj eq ↦
        (hit ⟨j,hj,eq⟩).elim⟩
  obtain ⟨P,sub,small,dist⟩ := extra
  have shrink {j k : I} (eq : restrictions A (X ∪ P) j = restrictions A (X ∪ P) k) :
      restrictions A X j = restrictions A X k := by
    funext v
    exact congrFun eq ⟨v.val,.inl v.property⟩
  have off {j : I} (hj : j ∈ D) (eq : restrictions A (X ∪ P) i = restrictions A (X ∪ P) j) :
      False := by
    obtain ⟨v,hv,diff⟩ := dist j hj (shrink eq)
    exact diff (congrFun eq ⟨v,.inr hv⟩)
  refine ⟨P,sub,small,?_⟩
  rintro j (rfl | hj) k (rfl | hk) eq
  · rfl
  · exact (off hk eq).elim
  · exact (off hj eq.symm).elim
  · exact inj hj hk (shrink eq)

/-- Two discrepancies with every old row would let both witnesses grow disjointly. -/
theorem templates : Templates := by
  intro I V _ _ A D S X Y best i
  obtain ⟨⟨xs,ys,dis,ix,iy⟩,_,_,maximal⟩ := best
  by_contra! far
  let Z := S \ (X ∪ Y)
  have sep (P : Set V) (small : P.Subsingleton) (j : I) (hj : j ∈ D) :
      ∃ v ∈ Z \ P, A i v ≠ A j v := by
    by_contra! agree
    have sub : {v ∈ Z | A i v ≠ A j v} ⊆ P := by
      intro v hv
      by_contra out
      exact hv.2 (agree v ⟨hv.1,out⟩)
    exact (far j hj).not_ge (Set.ncard_le_one_iff_subsingleton.mpr
      (fun _ hx _ hy ↦ small (sub hx) (sub hy)))
  have first (j : I) (hj : j ∈ D) : ∃ v ∈ Z, A i v ≠ A j v := by
    obtain ⟨v,hv,diff⟩ := sep ∅ Set.subsingleton_empty j hj
    exact ⟨v,hv.1,diff⟩
  have out : i ∉ D := by
    intro hi
    obtain ⟨_,_,diff⟩ := first i hi
    exact diff rfl
  obtain ⟨P,hp,small,left⟩ := enlarge ix first
  obtain ⟨Q,hq,_,right⟩ := enlarge iy (sep P small)
  have le := maximal (insert i D) (X ∪ P) (Y ∪ Q) ⟨
    Set.union_subset xs (fun _ hv ↦ (hp hv).1),
    Set.union_subset ys (fun _ hv ↦ (hq hv).1.1),?_,left,right⟩
  · rw [Set.ncard_insert_of_notMem out] at le
    omega
  · apply Set.disjoint_left.mpr
    rintro v (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp dis hx hy
    · exact (hq hy).1.2 (.inl hx)
    · exact (hp hx).2 (.inr hy)
    · exact (hq hy).2 hx

end GroupOptimization.GeneralDeltaIP.Switch
