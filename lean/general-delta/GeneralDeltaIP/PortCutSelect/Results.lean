import GeneralDeltaChallenges.PortCutTest
import GeneralDeltaIP.TableBest.Results

/-! # Selecting a cut from a rank test on representative marks -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Binary Mark Relations TableCut PotentialTable

variable {F V W : Type} {own : V → W} {X B : Set W} {Y : Set V}
    {S C L R D : Set (F ⊕ V)}

private theorem addSample [Fintype F] [Fintype V] (old : Sample F own X S)
    (used : ∀ v, Sum.inr v ∈ S → own v ∈ B)
    (fresh : L ⊆ Sum.inr '' (own ⁻¹' (X \ B))) (one : L.ncard ≤ 1) :
    Sample F own X (S ∪ L) := by
  have new (v : V) (hv : Sum.inr v ∈ L) : own v ∈ X \ B := by
    obtain ⟨w,hw,eq⟩ := fresh hv
    exact Sum.inr.inj eq ▸ hw
  refine ⟨Set.union_subset old.1 (fresh.trans (Set.image_mono (fun _ h ↦ h.1))),?_⟩
  rintro u v (hu|hu) (hv|hv) eq
  · exact old.2 u v hu hv eq
  · exact ((new v hv).2 (eq ▸ used u hu)).elim
  · exact ((new u hu).2 (eq.symm ▸ used v hv)).elim
  exact Sum.inr.inj (Set.ncard_le_one_iff_subsingleton.mp one hu hv)

private theorem separate (dis : Disjoint (own ⁻¹' X) Y)
    (left : L ⊆ Sum.inr '' (own ⁻¹' X)) (right : R ⊆ Sum.inr '' Y)
    (sub : D ⊆ physical F V) :
    Disjoint (L ∪ D) (R ∪ (physical F V \ D)) := by
  apply Set.disjoint_left.mpr
  rintro x (l|l) (r|r)
  · obtain ⟨u,hu,rfl⟩ := left l
    obtain ⟨v,hv,eq⟩ := right r
    exact Set.disjoint_left.mp dis hu (Sum.inr.inj eq ▸ hv)
  · obtain ⟨v,_,rfl⟩ := left l
    obtain ⟨_,eq⟩ := r.1
    cases eq
  · obtain ⟨v,_,rfl⟩ := right r
    obtain ⟨_,eq⟩ := sub l
    cases eq
  exact r.2 l

theorem findCut : FindCut := by
  intro F V W _ _ T own X Y k spans dis test
  let P := physical F V
  let allow := Allowed F own X Y
  have empty : allow ∅ ∅ := by simp [allow,Allowed,Sample]
  have closed : ∀ A C, allow A C → ∀ S ⊆ A, ∀ R ⊆ C, allow S R := by
    intro A C old S sa R rc
    exact ⟨⟨sa.trans old.1.1, fun u v hu hv ↦ old.1.2 u v (sa hu) (sa hv)⟩,
      rc.trans old.2⟩
  obtain ⟨S,C,m,record⟩ := best T P allow spans empty closed
  have more (A : Set (F ⊕ V)) : Spans T (P ∪ A) :=
    le_antisymm (finrank_project_le T _) (spans.ge.trans (Linking.mono T Set.subset_union_left))
  obtain ⟨H,showing⟩ := expose T P S C m (more S) (more C) record.2.2.2.1
  have bound := test S C H m record.1 record.2.1 record.2.2.1 showing
  let B := own '' (Sum.inr ⁻¹' S)
  have sub : B ⊆ X := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,eq⟩ := record.1.1.1 hv
    exact Sum.inr.inj eq ▸ hw
  have few : B.ncard ≤ k := by
    have card : (Sum.inr ⁻¹' S).ncard ≤ S.ncard := by
      rw [← Set.ncard_image_of_injective _ (Sum.inr_injective (α := F))]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)
    exact le_trans Set.ncard_image_le (card.trans (record.2.1.trans_le bound))
  let L := (Sum.inr '' (own ⁻¹' (X \ B)) : Set (F ⊕ V))
  let R := (Sum.inr '' Y : Set (F ⊕ V))
  have accept : Accept T P S C m L R := by
    apply fullAssignment T P S C L R allow m spans record
    intro l hl one r hr _
    exact ⟨addSample (B := B) record.1.1 (fun v hv ↦ ⟨v,hv,rfl⟩) hl one,
      Set.union_subset record.1.2 hr⟩
  obtain ⟨D,dsub,costEq⟩ := accept
  have left : S ∪ L ⊆ Sum.inr '' (own ⁻¹' X) :=
    Set.union_subset record.1.1.1 (Set.image_mono (fun _ h ↦ h.1))
  have right : C ∪ R ⊆ Sum.inr '' Y := Set.union_subset record.1.2 Set.Subset.rfl
  refine ⟨B,(S ∪ L) ∪ D,(C ∪ R) ∪ (P \ D),sub,few,separate dis left right dsub,?_,
    fun _ h ↦ .inl (.inr h),fun _ h ↦ .inl (.inr h),costEq.trans_le (Nat.add_le_add_left bound _)⟩
  intro e he
  by_cases hd : e ∈ D
  · exact .inl (.inr hd)
  exact .inr (.inr ⟨he,hd⟩)

end GroupOptimization.GeneralDeltaIP.PortCut
