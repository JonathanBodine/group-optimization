import GeneralDeltaChallenges.SwitchTemplates

/-! # Trimming each list of distinguishing coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Function

variable {I V : Type} {A : I → Bits V} {X : Set V} {D : Set I}

private theorem add_row {i : I} (inj : Set.InjOn (restrictions A X) D)
    (new : ∀ j ∈ D, restrictions A X i ≠ restrictions A X j) :
    Set.InjOn (restrictions A X) (insert i D) := by
  rintro j (rfl|hj) l (rfl|hl) eq
  · rfl
  · exact (new _ hl eq).elim
  · exact (new _ hj eq.symm).elim
  exact inj hj hl eq

private theorem trim [Fintype I] [Fintype V] (inj : Set.InjOn (restrictions A X) D) :
    ∃ Y ⊆ X, Y.ncard ≤ D.ncard ∧ Set.InjOn (restrictions A Y) D := by
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.empty_subset _,by simp,Set.injOn_empty _⟩
  | @insert i D fresh _ ih =>
    obtain ⟨Y,sub,size,old⟩ := ih (inj.mono (Set.subset_insert _ _))
    rw [Set.ncard_insert_of_notMem fresh]
    by_cases hit : ∃ j ∈ D, restrictions A Y i = restrictions A Y j
    · obtain ⟨j,hj,eq⟩ := hit
      have ne : restrictions A X i ≠ restrictions A X j := by
        intro h
        exact fresh ((inj (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hj) h).symm ▸ hj)
      obtain ⟨v,diff⟩ := Function.ne_iff.mp ne
      have back {k l} (h : restrictions A (insert v.val Y) k = restrictions A (insert v.val Y) l) :
          restrictions A Y k = restrictions A Y l :=
        funext fun u ↦ congrFun h ⟨u.val,Set.mem_insert_of_mem _ u.property⟩
      refine ⟨insert v.val Y,Set.insert_subset v.property sub,
        (Set.ncard_insert_le ..).trans (Nat.add_le_add_right size _),
        add_row (fun _ hk _ hl h ↦ old hk hl (back h)) ?_⟩
      intro l hl h
      have same := old hj hl (eq.symm.trans (back h))
      subst l
      exact diff (congrFun h ⟨v.val,Set.mem_insert _ _⟩)
    exact ⟨Y,sub,Nat.le_succ_of_le size,add_row old (fun j hj h ↦ hit ⟨j,hj,h⟩)⟩

theorem choose : Choose := by
  intro I V _ _ A S
  let candidates := {D : Set I | ∃ X Y, Split A D S X Y}
  have empty : ∅ ∈ candidates :=
    ⟨∅,∅,Set.empty_subset _,Set.empty_subset _,by simp,Set.injOn_empty _,Set.injOn_empty _⟩
  obtain ⟨D,⟨X,Y,xs,ys,off,ix,iy⟩,best⟩ :=
    Set.exists_max_image candidates Set.ncard candidates.toFinite ⟨_,empty⟩
  obtain ⟨X',sx,nx,hx⟩ := trim ix
  obtain ⟨Y',sy,ny,hy⟩ := trim iy
  exact ⟨D,X',Y',⟨sx.trans xs,sy.trans ys,off.mono sx sy,hx,hy⟩,nx,ny,
    fun D' U V h ↦ best D' ⟨U,V,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Switch
