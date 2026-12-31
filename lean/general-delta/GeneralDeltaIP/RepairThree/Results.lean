import GeneralDeltaChallenges.RepairThree

/-! # Disjoint detecting lists and lower bounds on support -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Function Module Relations

theorem threeCharts_of_basis (pick : ChartOn) : ThreeCharts := by
  rintro I _ U O ⟨B, apart, good⟩
  choose C sub basis card using fun i ↦ pick U (B i) (good i).2
  refine ⟨C, ⟨fun i j ne ↦ (apart ne).mono (sub i) (sub j),
    fun i ↦ ⟨(sub i).trans (good i).1, (basis i).1⟩⟩, basis, ?_⟩
  have cover : (⋃ i, C i) ⊆ (C 0 ∪ C 1) ∪ C 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    fin_cases i
    · exact .inl (.inl hi)
    · exact .inl (.inr hi)
    · exact .inr hi
  have h := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have h' := Set.ncard_union_le (C 0) (C 1)
  rw [card] at h
  rw [card, card] at h'
  omega

theorem wideThree_of_basis (pick : ChartOn) : WideThree := by
  intro I _ U O A large
  let r := finrank (ZMod 2) U
  have detect (B : Set I) (small : B.ncard ≤ A.ncard + 2*r) : sees U (O \ B) := by
    intro x hx zero
    by_contra live
    have sub : support x ∩ O ⊆ B := by
      rintro i ⟨hi, ho⟩
      by_contra out
      exact hi (zero i ⟨ho, out⟩)
    exact (large x hx live).not_ge ((Set.ncard_le_ncard sub).trans small)
  obtain ⟨B, b, hb, cb⟩ := pick U _ (detect A (by omega))
  obtain ⟨C, c, hc, cc⟩ := pick U _ (detect (A ∪ B) (by
    have := Set.ncard_union_le A B
    unfold r
    omega))
  have hd := detect (A ∪ B ∪ C) (by
    have := Set.ncard_union_le A B
    have := Set.ncard_union_le (A ∪ B) C
    unfold r
    omega)
  have bc : Disjoint B C := Set.disjoint_left.mpr fun _ x y ↦ (c y).2 (.inr x)
  have bd : Disjoint B (O \ (A ∪ B ∪ C)) :=
    Set.disjoint_left.mpr fun _ x y ↦ y.2 (.inl (.inr x))
  have cd : Disjoint C (O \ (A ∪ B ∪ C)) := Set.disjoint_left.mpr fun _ x y ↦ y.2 (.inr x)
  refine ⟨![B,C,O \ (A ∪ B ∪ C)], ?_, ?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact bc
      | exact bc.symm
      | exact bd
      | exact bd.symm
      | exact cd
      | exact cd.symm
  intro i
  fin_cases i
  · exact ⟨b, hb.1⟩
  · exact ⟨fun _ h ↦ ⟨(c h).1, fun a ↦ (c h).2 (.inl a)⟩, hc.1⟩
  exact ⟨fun _ h ↦ ⟨h.1, fun a ↦ h.2 (.inl (.inl a))⟩, hd⟩

theorem threeLarge : ThreeLarge := by
  rintro I _ U O ⟨B, apart, good⟩ x hx live
  have hit (i : Fin 3) : ∃ j ∈ B i, x j ≠ 0 := by
    by_contra! zero
    exact live ((good i).2 x hx zero)
  choose f mem nz using hit
  have inj : Injective f := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
  have sub : Set.range f ⊆ support x ∩ O := by
    rintro _ ⟨i, rfl⟩
    exact ⟨nz i, (good i).1 (mem i)⟩
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj, Nat.card_fin] at le
  exact le

end GroupOptimization.GeneralDeltaIP.PairRepair
