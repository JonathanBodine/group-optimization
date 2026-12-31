import GeneralDeltaChallenges.RuralStrip

/-! # The labels removed along an induced path -/

namespace GroupOptimization.GeneralDeltaIP.Rural

theorem labels : Labels := by
  intro E V m a b H p simple path
  choose e edges across using path.1.2
  have inj : Function.Injective e := by
    intro i j eq
    have first := across i
    rw [eq] at first
    rcases first with ⟨h,k⟩ | ⟨h,k⟩ <;>
      rcases across j with ⟨s,t⟩ | ⟨s,t⟩ <;>
      have one := congrArg Fin.val (path.1.1 (h.symm.trans s)) <;>
      have two := congrArg Fin.val (path.1.1 (k.symm.trans t)) <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at one two <;>
      omega
  refine ⟨e,path.1.1,inj,edges,across,Set.Subset.antisymm ?_
    (Set.union_subset (fun _ h ↦ h.1) (Set.range_subset_iff.mpr edges))⟩
  intro d hd
  have removed (i j : Fin (m+2)) (lt : i < j) (join : Interior.join a b d (p i) (p j)) :
      d ∈ Set.range e := by
    have next := path.2 i j lt ⟨d,hd,join⟩
    let r : Fin (m+1) := ⟨i.val,by omega⟩
    have step := across r
    rw [show r.castSucc = i from Fin.ext rfl,show r.succ = j from Fin.ext next] at step
    refine ⟨r,(simple.2 d hd (e r) (edges r) ?_).symm⟩
    rcases join with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]
      exact step
    rw [u,v]
    exact Or.symm step
  by_cases out : a d ∉ Set.range p ∨ b d ∉ Set.range p
  · exact Or.inl ⟨hd,out⟩
  push Not at out
  obtain ⟨⟨i,hi⟩,j,hj⟩ := out
  have ne : i ≠ j := fun eq ↦ simple.1 d hd (hi.symm.trans ((congrArg p eq).trans hj))
  right
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact removed i j lt (Or.inl ⟨hi.symm,hj.symm⟩)
  exact removed j i lt (Or.inr ⟨hi.symm,hj.symm⟩)

theorem smaller : Smaller := by
  intro E V _ m n a b H p e strip
  have dis : Disjoint (shed a b H p) (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,out⟩ ⟨i,rfl⟩
    rcases strip.across i with ⟨h,k⟩ | ⟨h,k⟩ <;>
      exact out.elim (fun miss ↦ miss ⟨_,h.symm⟩) (fun miss ↦ miss ⟨_,k.symm⟩)
  have count := congrArg Set.ncard strip.cover
  rw [Set.ncard_union_eq dis,Set.ncard_range_of_injective strip.inj,Nat.card_fin] at count
  omega

end GroupOptimization.GeneralDeltaIP.Rural
