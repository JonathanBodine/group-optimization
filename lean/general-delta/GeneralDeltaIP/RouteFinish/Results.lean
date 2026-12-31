import GeneralDeltaIP.RouteFinish.Branches

/-! # Routing when no further contraction is eligible -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed

theorem finish : Finish := by
  intro V I _ _ G C Z t ready size stop
  obtain ⟨f,inj,clean,edge⟩ := Finish.assign ready size stop
  let T : (Z ⊕ Fin t) → Set V := Sum.elim (fun z ↦ {z.val}) (fun _ ↦ ∅)
  let L (j) := C (f j) ∪ T j
  have term (j) : T j ⊆ Z := by
    cases j with
    | inl z => exact Set.singleton_subset_iff.mpr z.property
    | inr => exact Set.empty_subset _
  have apart : Pairwise fun i j ↦ Disjoint (T i) (T j) := by
    rintro (x|x) (y|y) ne
    · exact Set.disjoint_singleton.mpr (fun eq ↦ ne (congrArg Sum.inl (Subtype.ext eq)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    exact disjoint_bot_left
  have conn (j) : Connected G (C (f j)) := by
    rcases ready.branch (f j) with h|h
    · exact h
    obtain ⟨x,hx⟩ := ready.active (f j)
    obtain ⟨z,hz,p⟩ := h x hx
    exact (Set.disjoint_left.mp (clean j) p.right hz).elim
  refine ⟨L,⟨fun j ↦ (ready.active _).mono Set.subset_union_left,?_,?_,?_⟩,
    fun _ ↦ .inr rfl⟩
  · intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (ready.apart (inj.ne ne)) ((clean i).mono_right (term j)))
      (Disjoint.sup_right ((clean j).mono_right (term i)).symm (apart ne))
  · rintro (z|j)
    · obtain ⟨v,hv,_,e⟩ := edge z
      have reach (x) (hx : x ∈ L (.inl z)) : Joined G (L (.inl z)) x v := by
        rcases hx with old|new
        · exact (conn _ x old v hv).mono Set.subset_union_left
        have eq : x = z.val := new
        subst x
        exact Joined.single e (.inr rfl) (.inl hv)
      exact fun x hx y hy ↦ (reach x hx).trans (reach y hy).symm
    · change Connected G (C (f (.inr j)) ∪ ∅)
      rw [Set.union_empty]
      exact conn _
  · intro i j ne
    obtain ⟨b,x,hx,y,hy,e⟩ := ready.link _ (clean i) _ (inj.ne ne)
    exact ⟨b,x,.inl hx,y,.inl hy,e⟩

end GroupOptimization.GeneralDeltaIP.Routing
