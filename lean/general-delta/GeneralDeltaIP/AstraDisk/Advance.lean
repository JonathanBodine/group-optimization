import GeneralDeltaIP.AstraDisk.Lines

/-! # An extra bend for general position inside an open convex patch -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

open Schoenflies.Plane

lemma tips_finite (hs : S.Finite) : (tips S).Finite := (hs.image _).union (hs.image _)

lemma tips_sub : tips S ⊆ carrier S := by
  rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
  · exact mem_biUnion he (left_mem_segment ..)
  exact mem_biUnion he (right_mem_segment ..)

lemma GeneralPosition.step (h : GeneralPosition A B S) (hz : z ∉ carrier S)
    (finite : (seg y z ∩ carrier S).Finite)
    (skip : Disjoint (seg y z) (tips S ∪ A ∩ carrier S)) :
    GeneralPosition (A ∪ seg y z) (insert z (B ∪ A ∩ seg y z)) S := by
  refine ⟨?_,disjoint_union_left.mpr ⟨h.2.1,skip.mono_right subset_union_left⟩,?_⟩
  · rw [union_inter_distrib_right]
    exact h.1.union finite
  apply disjoint_left.mpr
  rintro u (rfl|hu|hu) hc
  · exact hz hc
  · exact disjoint_left.mp h.2.2 hu hc
  exact disjoint_left.mp skip hu.2 (Or.inr ⟨hu.1,hc⟩)

def Reach (S : Set (Plane × Plane)) (D : Set Plane) (x y : Plane) :=
  ∃ A ⊆ D, ∃ B, Chain false x y A B ∧ GeneralPosition A B S

lemma Reach.start (hx : x ∈ D) (hm : x ∉ carrier S) : Reach S D x x := by
  have off : Disjoint ({x} : Set Plane) (carrier S) := disjoint_singleton_left.mpr hm
  exact ⟨{x},singleton_subset_iff.mpr hx,{x},.start,
    (finite_singleton x).inter_of_left _,off.mono_right tips_sub,off⟩

lemma Reach.advance (h : Reach S D x y) (hs : S.Finite)
    (ho : IsOpen C) (cv : Convex ℝ C) (sub : C ⊆ D)
    (hy : y ∈ C) (hz : z ∈ C) (out : z ∉ carrier S) : Reach S D x z := by
  by_cases eq : y = z
  · exact eq ▸ h
  obtain ⟨A,hA,B,path,clean⟩ := h
  let F := tips S ∪ A ∩ carrier S
  have finite : F.Finite := (tips_finite hs).union clean.1
  have fsub : F ⊆ carrier S := union_subset tips_sub inter_subset_right
  have out' : y ∉ carrier S := disjoint_left.mp clean.2.2 path.endpoints.2.2.2.1
  let L := insert (y,z) (S ∪ Prod.mk y '' F ∪ Prod.mk z '' F)
  have fin : L.Finite := ((hs.union (finite.image _)).union (finite.image _)).insert _
  obtain ⟨w,hw,avoid⟩ := skipLines fin ho ⟨y,hy⟩
  have off (e) (he : e ∈ S) : w ∉ line e.1 e.2 := avoid e (.inr (.inl (.inl he)))
  have skip : w ∉ carrier S := by
    intro hit
    obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hit
    exact off e he (seg_line hp)
  have first : Disjoint (seg y w) F := by
    apply disjoint_left.mpr
    intro p hm hp
    exact excluded (avoid (y,p) (.inr (.inl (.inr ⟨p,hp,rfl⟩))))
      (fun e ↦ out' ((show p = y from e.symm) ▸ fsub hp)) hm
  have last : Disjoint (seg w z) (tips S ∪ (A ∪ seg y w) ∩ carrier S) := by
    rw [seg,segment_symm]
    apply disjoint_left.mpr
    intro p hm hp
    have no : p ∉ F := fun hf ↦ excluded (avoid (z,p) (.inr (.inr ⟨p,hf,rfl⟩)))
      (fun e ↦ out ((show p = z from e.symm) ▸ fsub hf)) hm
    obtain ⟨h',hc⟩ := hp.resolve_left (fun ht ↦ no (.inl ht))
    have second := h'.resolve_left (fun ha ↦ no (.inr ⟨ha,hc⟩))
    have ne : p ≠ w := fun e ↦ skip (e ▸ hc)
    have same := line_unique (seg_line hm) (rightLine z w) ne
    have same' := line_unique (seg_line second) (rightLine y w) ne
    have hzy : z ∈ line y w := by
      rw [← same',same]
      exact leftLine _ _
    apply avoid (y,z) (.inl rfl)
    change w ∈ line y z
    rw [line_unique (leftLine y w) hzy eq]
    exact rightLine _ _
  have firstClean := clean.step skip (carrierHits hs off) first
  have lastClean := firstClean.step out (by rw [seg,segment_symm]; exact carrierHits hs off) last
  exact ⟨_,union_subset (union_subset hA ((cv.segment_subset hy hw).trans sub))
    ((cv.segment_subset hw hz).trans sub),_,
    (path.step (by simp)).step (by simp),lastClean⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
