import GeneralDeltaIP.SignedMatched.Branch

/-! # Switching a disjoint family of odd paths simultaneously -/

namespace GroupOptimization.GeneralDeltaIP.Signed

theorem matched : Matched := by
  classical
  intro V _ G T k clique pack
  obtain ⟨S,odd,apart⟩ := pack
  choose p B sub dis ends branch using fun i ↦ Matching.branches (odd i)
  let q (v : V) := ∑ i, if v ∈ S i then p i v else 0
  have same (i) : Set.EqOn q (p i) (S i) := by
    intro v hv
    unfold q
    rw [Finset.sum_eq_single i,ite_eq_left hv]
    · intro j _ diff
      exact ite_eq_right (Set.disjoint_right.mp (apart diff) hv)
    · simp
  let A : Fin k × Bool → Set V := fun j ↦ B j.1 j.2
  have sep : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne
    by_cases h : i = j
    · subst j
      cases a <;> cases b
      · exact (ne rfl).elim
      · exact dis i
      · exact (dis i).symm
      exact (ne rfl).elim
    exact (apart h).mono (sub i a) (sub j b)
  have terminal (i : Fin k × Bool) : ∃ x ∈ A i, x ∈ T ∧ q x = 0 := by
    obtain ⟨x,hx,ht,z⟩ := ends i.1 i.2
    exact ⟨x,hx,ht,(same i.1 (sub i.1 i.2 hx)).trans z⟩
  refine ⟨q,A,⟨?_,sep,fun i ↦ (branch i.1 q (same i.1)).1 i.2,?_⟩,
    fun i ↦ (branch i q (same i)).2⟩
  · intro i
    obtain ⟨x,hx,_⟩ := terminal i
    exact ⟨x,hx⟩
  · intro i j ne
    obtain ⟨x,hx,tx,zx⟩ := terminal i
    obtain ⟨y,hy,ty,zy⟩ := terminal j
    have diff : x ≠ y := fun e ↦ Set.disjoint_left.mp (sep ne) hx (e.symm ▸ hy)
    refine ⟨x,hx,y,hy,?_⟩
    change G.adj x y (q x + 0 + q y)
    rw [zx,zy,add_zero,add_zero]
    exact clique x tx y ty diff

end GroupOptimization.GeneralDeltaIP.Signed
