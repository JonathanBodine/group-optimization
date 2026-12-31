import GeneralDeltaChallenges.TrackNetLeast

/-! # Nested least separations in the track graph -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open scoped Classical

theorem minimum : Minimum := by
  intro V _ G X Y
  have existsOrder : ∃ n : ℕ, ∃ A B, Split G X Y A B ∧ (A ∩ B).ncard = n :=
    ⟨_,Set.univ,Set.univ,⟨by simp,Set.subset_univ _,Set.subset_univ _,
      fun u _ hu ↦ (hu (Set.mem_univ u)).elim⟩,rfl⟩
  have existsSize : ∃ m : ℕ, ∃ A B, Split G X Y A B ∧
      (A ∩ B).ncard = Nat.find existsOrder ∧ A.ncard = m := by
    obtain ⟨A,B,h,eq⟩ := Nat.find_spec existsOrder
    exact ⟨_,A,B,h,eq,rfl⟩
  obtain ⟨A,B,h,eq,size⟩ := Nat.find_spec existsSize
  have least (C D : Set V) (ok : Split G X Y C D) : (A ∩ B).ncard ≤ (C ∩ D).ncard :=
    eq.trans_le (Nat.find_min' existsOrder ⟨C,D,ok,rfl⟩)
  refine ⟨A,B,h,least,?_⟩
  intro C D ok le
  exact size.trans_le (Nat.find_min' existsSize
    ⟨C,D,ok,(le_antisymm le (least C D ok)).trans eq,rfl⟩)

private theorem counts {V : Type} [Fintype V] {A B : Set V} (h : A ∪ B = Set.univ) :
    (Set.univ : Set V).ncard + (A ∩ B).ncard = A.ncard + B.ncard := by
  simpa only [h] using Set.ncard_union_add_ncard_inter A B

theorem uncross : Uncross := by
  intro V _ G X Y U W A B C D xu wy ab cd
  have both (i : V) : (i ∈ A ∨ i ∈ B) ∧ (i ∈ C ∨ i ∈ D) :=
    ⟨show i ∈ A ∪ B by rw [ab.cover]; trivial,
      show i ∈ C ∪ D by rw [cd.cover]; trivial⟩
  have low : Split G X Y (A ∩ C) (B ∪ D) := by
    refine ⟨?_,Set.subset_inter ab.first (xu.trans cd.first),
      ab.last.trans Set.subset_union_left,?_⟩
    · ext i
      specialize both i
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_univ]
      tauto
    intro u v hu hv edge
    exact hv ⟨Classical.byContradiction fun va ↦ ab.forbid u v (fun h ↦ hu (.inl h)) va edge,
      Classical.byContradiction fun vc ↦ cd.forbid u v (fun h ↦ hu (.inr h)) vc edge⟩
  have high : Split G U W (A ∪ C) (B ∩ D) := by
    refine ⟨?_,cd.first.trans Set.subset_union_right,
      Set.subset_inter (wy.trans ab.last) cd.last,?_⟩
    · ext i
      specialize both i
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_univ]
      tauto
    intro u v hu hv edge
    exact hu ⟨Classical.byContradiction fun ub ↦ ab.forbid u v ub (fun h ↦ hv (.inl h)) edge,
      Classical.byContradiction fun ud ↦ cd.forbid u v ud (fun h ↦ hv (.inr h)) edge⟩
  refine ⟨low,high,?_⟩
  have h₁ := counts ab.cover
  have h₂ := counts cd.cover
  have h₃ := counts low.cover
  have h₄ := counts high.cover
  have h₅ := Set.ncard_union_add_ncard_inter A C
  have h₆ := Set.ncard_union_add_ncard_inter B D
  omega

theorem nested : Nested := by
  intro V _ G X Y U W A B C D xu wy ab cd
  obtain ⟨low,high,eq⟩ := uncross G X Y U W A B C D xu wy ab.toSplit cd.toSplit
  have le := cd.best _ _ high
  have cost : ((A ∩ C) ∩ (B ∪ D)).ncard ≤ (A ∩ B).ncard := by omega
  have first : A ∩ C = A :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left (ab.small _ _ low cost)
  have h₁ := counts ab.cover
  have h₂ := counts low.cover
  rw [first] at h₂ cost
  have last : B ∪ D = B :=
    (Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega)).symm
  exact ⟨fun i hi ↦ (show i ∈ A ∩ C by rwa [first]).2,
    fun i hi ↦ last ▸ (show i ∈ B ∪ D from .inr hi)⟩

end GroupOptimization.GeneralDeltaIP.TrackNet
