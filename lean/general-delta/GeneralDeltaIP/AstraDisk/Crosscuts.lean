import GeneralDeltaIP.AstraDisk.Side

/-! # The two sides of a crosscut (8.11(2)) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {x y : Sphere} {A B P U V W : Set Sphere}

private lemma loop_inter (hP : Arc x y P) (hA : Arc x y A) (hu : Region (A ∪ B)ᶜ U)
    (hp : P \ {x,y} ⊆ U) : P ∩ A = {x,y} := by
  refine Subset.antisymm ?_ (subset_inter hP.ends hA.ends)
  rintro z ⟨hz,ha⟩
  exact by_contra fun h ↦ hu.2.1 (hp ⟨hz,h⟩) (Or.inl ha)

private lemma loop_avoid (hA : Arc x y A) (hp : P \ {x,y} ⊆ U)
    (hs : Splits (A ∪ B)ᶜ U W) : W ⊆ (P ∪ A)ᶜ := by
  intro z hz h
  have hn : z ∉ A := fun he ↦ hs.symm.region.2.1 hz (Or.inl he)
  exact disjoint_left.mp hs.apart (hp ⟨h.resolve_right hn, fun hxy ↦ hn (hA.ends hxy)⟩) hz

private lemma disks_cover (hA : Jordan (P ∪ A)) (hB : Jordan (P ∪ B))
    (h : Region (A ∪ B)ᶜ U) (ha : Region (P ∪ A)ᶜ V) (hb : Region (P ∪ B)ᶜ W)
    (hv : V ⊆ U) (hd : Disjoint V W) (hcl : IsClosed B) :
    U ⊆ closure V ∪ closure W := by
  let K := closure V ∪ closure W
  have hc : IsClosed K := isClosed_closure.union isClosed_closure
  have hopen : U ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases hk : z ∈ K
    · left
      change z ∈ closure V ∪ closure W at hk
      rw [hA.closure ha, hB.closure hb] at hk
      have hna : z ∉ A := fun he ↦ h.2.1 hz (Or.inl he)
      have hnb : z ∉ B := fun he ↦ h.2.1 hz (Or.inr he)
      by_cases hp : z ∈ P
      · exact localCover hA hB ha hb hd (Or.inl hp) (Or.inl hp) hcl.isOpen_compl hnb
          (fun _ hw ↦ Or.inl (hw.2.resolve_right hw.1))
      · rcases hk with h' | h'
        · exact interior_maximal (subset_closure.trans subset_union_left) (hA.isOpen ha)
            (h'.resolve_right (not_or.mpr ⟨hp,hna⟩))
        · exact interior_maximal (subset_closure.trans subset_union_right) (hB.isOpen hb)
            (h'.resolve_right (not_or.mpr ⟨hp,hnb⟩))
    · exact Or.inr hk
  rcases h.1.isPreconnected.subset_or_subset isOpen_interior hc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hopen with hs | hs
  · exact hs.trans interior_subset
  · obtain ⟨z,hz⟩ := ha.1.nonempty
    exact (hs (hv hz) (Or.inl (subset_closure hz))).elim

theorem crosscuts : Crosscuts := by
  intro x y P A B U _ hP hA hB hab hu hp
  have hu' : Region (B ∪ A)ᶜ U := by rw [union_comm]; exact hu
  obtain ⟨u,hU⟩ := hu.1.nonempty
  have hC := hA.join hB hab ⟨u, hu.2.1 hU⟩
  obtain ⟨D,hD⟩ := hC.other hu
  have hD' : Splits (B ∪ A)ᶜ U D := by rw [union_comm]; exact hD
  obtain ⟨d,hd⟩ := hD.symm.region.1.nonempty
  have da := loop_avoid hA hp hD
  have db := loop_avoid hB hp hD'
  have ja := hP.join hA (loop_inter hP hA hu hp) ⟨d, da hd⟩
  have jb := hP.join hB (loop_inter hP hB hu' hp) ⟨d, db hd⟩
  obtain ⟨V,ha,hv⟩ := hC.away ja hD da
  obtain ⟨W,hb,hw⟩ := hC.away jb hD db
  have hvp : V ⊆ U \ P := fun _ hz ↦ ⟨hv hz, fun e ↦ ha.2.1 hz (Or.inl e)⟩
  have hwp : W ⊆ U \ P := fun _ hz ↦ ⟨hw hz, fun e ↦ hb.2.1 hz (Or.inl e)⟩
  have hdis : Disjoint V W := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hsub : W ⊆ V := ha.include hb.1 (fun w hw' e ↦
      hu.2.1 (hw hw') (Or.inl (e.resolve_left (hwp hw').2))) ⟨z,hz,hz'⟩
    obtain ⟨w,hwB,hne⟩ := hB.middle
    have hcl : w ∈ closure V := closure_mono hsub (by
      rw [jb.closure hb]; exact Or.inr (Or.inr hwB))
    rw [ja.closure ha] at hcl
    have hwa : w ∉ A := fun h ↦ hne (hab ▸ show w ∈ A ∩ B from ⟨h,hwB⟩)
    have hwu : w ∉ U := fun h ↦ hu.2.1 h (Or.inr hwB)
    exact hwu (hp ⟨(hcl.resolve_left (fun h ↦ hwu (hv h))).resolve_right hwa, hne⟩)
  have cov := disks_cover ja jb hu ha hb hv hdis hB.closed
  have hs : V ∪ W = U \ P := by
    refine Subset.antisymm (union_subset hvp hwp) ?_
    rintro z ⟨hz,hzP⟩
    have h := cov hz
    rw [ja.closure ha, jb.closure hb] at h
    exact h.imp (fun ha' ↦ ha'.resolve_right (fun e ↦
      hu.2.1 hz (Or.inl (e.resolve_left hzP)))) (fun hb' ↦ hb'.resolve_right
        (fun e ↦ hu.2.1 hz (Or.inr (e.resolve_left hzP))))
  refine ⟨V,W, partition_splits (ja.isOpen ha) (jb.isOpen hb) hdis hs ha.1 hb.1,
    ja,jb,ja.disk ha,jb.disk hb,?_,?_⟩
  · exact Subset.antisymm (union_subset (closure_mono hv) (closure_mono hw))
      (closure_minimal cov (isClosed_closure.union isClosed_closure))
  · rw [ja.closure ha, jb.closure hb]
    apply Subset.antisymm
    · rintro z ⟨hv',hw'⟩
      by_contra h
      rcases hv' with h₁ | h₁ <;> rcases hw' with h₂ | h₂
      · exact disjoint_left.mp hdis h₁ h₂
      · exact hu.2.1 (hv h₁) (Or.inr (h₂.resolve_left h))
      · exact hu.2.1 (hw h₂) (Or.inl (h₁.resolve_left h))
      · exact h (hP.ends (hab ▸ show z ∈ A ∩ B from ⟨h₁.resolve_left h,h₂.resolve_left h⟩))
    · exact fun _ hz ↦ ⟨Or.inr (Or.inl hz), Or.inr (Or.inl hz)⟩

theorem jordanCrosscuts : JordanCrosscuts := ⟨jordanSides, crosscuts⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
