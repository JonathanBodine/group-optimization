import GeneralDeltaIP.AstraDisk.ArcTools

/-! # The complementary arc on an embedded circle -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {x y : Sphere} {A B C D : Set Sphere}

lemma Arc.connected (h : Arc x y A) : IsConnected A := by
  obtain ⟨f,hf,_,_,_,rfl⟩ := h
  exact isConnected_range hf

lemma Arc.remove (h : Arc x y A) : IsConnected (A \ {x,y}) ∧ closure (A \ {x,y}) = A := by
  have hn := h.middle
  have hc := h.closed
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := h
  have he : range f \ {f 0,f 1} = f '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨u,rfl⟩,h⟩
      have h₀ : u ≠ 0 := fun e ↦ h (Or.inl (congrArg f e))
      have h₁ : u ≠ 1 := fun e ↦ h (Or.inr (congrArg f e))
      exact ⟨u,⟨lt_of_le_of_ne (show 0 ≤ u from u.property.1) h₀.symm,
        lt_of_le_of_ne (show u ≤ 1 from u.property.2) h₁⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨mem_range_self _,not_or.mpr ⟨hi.ne hu.1.ne',hi.ne hu.2.ne⟩⟩
  refine ⟨⟨hn,he.symm ▸ isPreconnected_Ioo.image f hf.continuousOn⟩,
    Subset.antisymm (closure_minimal sdiff_subset hc) ?_⟩
  rw [he]
  rintro _ ⟨u,rfl⟩
  apply image_closure_subset_closure_image hf
  rw [closure_Ioo zero_ne_one]
  exact ⟨u,⟨u.property.1,u.property.2⟩,rfl⟩

lemma Arc.eq_of_subset (ha : Arc x y A) (hb : Arc x y B) (hs : A ⊆ B) : A = B := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := hb
  have hclosed : IsClosedMap f := fun _ h ↦ (h.isCompact.image hf).isClosed
  have hp := (ha.connected.preimage_of_isClosedMap hi hclosed hs).isPreconnected.ordConnected
  refine Subset.antisymm hs ?_
  rintro _ ⟨u,rfl⟩
  exact hp.out (show 0 ∈ f ⁻¹' A from ha.left) (show 1 ∈ f ⁻¹' A from ha.right)
    (show u ∈ Icc 0 1 from ⟨u.property.1,u.property.2⟩)

lemma Arc.complement (hb : Arc x y B) (he : A ∪ B = C) (hi : A ∩ B = {x,y}) :
    closure (C \ A) = B := by
  rw [← he,show (A ∪ B) \ A = B \ (A ∩ B) from by
    ext z
    simp only [mem_union,Set.mem_sdiff,mem_inter_iff]
    tauto]
  rw [hi]
  exact hb.remove.2

lemma Jordan.arcComplement (hc : Jordan C) (ha : Arc x y A) (hs : A ⊆ C) :
    Arc x y (closure (C \ A)) ∧ A ∪ closure (C \ A) = C ∧ A ∩ closure (C \ A) = {x,y} := by
  obtain ⟨B,D,hb,hd,he,hi⟩ := hc.twoArcs (hs ha.left) (hs ha.right) ha.ne
  have hsub := hs.trans he.ge
  by_cases hab : A ⊆ B
  · have h := ha.eq_of_subset hb hab
    subst B
    rw [hd.complement he hi]
    exact ⟨hd,he,hi⟩
  have had : A ⊆ D := by
    by_contra had
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hab
    obtain ⟨w,hw,hw'⟩ := Set.not_subset.mp had
    have ht := isPreconnected_closed_iff.mp ha.remove.1.isPreconnected B D hb.closed hd.closed
      (sdiff_subset.trans hsub)
      ⟨w,⟨hw,fun e ↦ hw' (hd.ends e)⟩,(hsub hw).resolve_right hw'⟩
      ⟨z,⟨hz,fun e ↦ hz' (hb.ends e)⟩,(hsub hz).resolve_left hz'⟩
    obtain ⟨u,hu,hu'⟩ := ht
    exact hu.2 (hi.le hu')
  have h := ha.eq_of_subset hd had
  subst D
  have he' := (union_comm _ _).trans he
  have hi' := (inter_comm _ _).trans hi
  rw [hb.complement he' hi']
  exact ⟨hb,he',hi'⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
