import GeneralDeltaIP.SignedClear.Replace

/-! # An odd packing with few branches touched -/

namespace GroupOptimization.GeneralDeltaIP.Signed

open ClearBranches

/-- Minimize the total cost of moves between branches. Any contact with an
unused branch would allow one member of the packing to be shortened. -/
theorem clearBranches : ClearBranches := by
  classical
  intro V I _ _ G B r k model root pack
  let feasible (n : ℕ) := ∃ P : Fin k → Member G B r, Separate P ∧ (∑ i, (P i).cost) = n
  have someCost : ∃ n, feasible n := by
    obtain ⟨S,odd,sep⟩ := pack
    have each (i : Fin k) : ∃ m : Member G B r, m.vertices = S i := by
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,p⟩ := odd i
      obtain ⟨_,q⟩ := p.cost (toll B)
      exact ⟨⟨a,b,_,_,q⟩,rfl⟩
    choose P eq using each
    refine ⟨_,P,?_,rfl⟩
    intro i j ne
    rw [eq i,eq j]
    exact sep ne
  obtain ⟨P,h,least⟩ := Nat.find_spec someCost
  let D := Set.range (fun i ↦ (P i).a) ∪ Set.range (fun i ↦ (P i).b)
  refine ⟨fun i ↦ (P i).vertices,Dᶜ,fun i ↦ ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,(P i).path.path⟩,h,?_,?_⟩
  · have small (f : Fin k → I) : (Set.range f).ncard ≤ k := by
      rw [← Set.image_univ]
      simpa using Set.ncard_image_le (s := Set.univ) (f := f)
    have le : D.ncard ≤ k + k := (Set.ncard_union_le _ _).trans (Nat.add_le_add (small _) (small _))
    have card := Set.ncard_add_ncard_compl D
    rw [Nat.card_eq_fintype_card] at card
    omega
  · intro i j free
    apply Set.disjoint_left.mpr
    intro x hx hj
    obtain ⟨Q,hq,lt⟩ := improve model root h
      (fun u eq ↦ free (.inl ⟨u,eq⟩)) (fun u eq ↦ free (.inr ⟨u,eq⟩))
      hj (Set.mem_iUnion.mpr ⟨i,hx⟩)
    rw [least] at lt
    exact Nat.find_min someCost lt ⟨Q,hq,rfl⟩

end GroupOptimization.GeneralDeltaIP.Signed
