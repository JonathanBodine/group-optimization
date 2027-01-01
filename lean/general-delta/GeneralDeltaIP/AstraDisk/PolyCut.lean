import GeneralDeltaIP.AstraDisk.PTrace

/-! # Subdividing a polygonal trace at finitely many cut points -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma PTrace.clipPiece (p q : Plane) (ha : IsClosed A) (hb : IsClosed B)
    (sub : OnePoint.some '' seg p q ⊆ A ∪ B)
    (off : Disjoint (OnePoint.some '' openSegment ℝ p q) (A ∩ B)) :
    PTrace ((OnePoint.some '' seg p q) ∩ A) := by
  let I := OnePoint.some '' openSegment ℝ p q
  have inc : I ⊆ OnePoint.some '' seg p q := image_mono (openSegment_subset_segment ..)
  by_cases hit : (I ∩ A).Nonempty
  · have con : IsPreconnected I := (convex_openSegment p q).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
    have miss : I ⊆ A := by
      intro z hz
      by_contra no
      obtain ⟨u,hu,h'⟩ := isPreconnected_closed_iff.mp con A B ha hb (inc.trans sub) hit
        ⟨z,hz,(sub (inc hz)).resolve_left no⟩
      exact Set.disjoint_left.mp off hu h'
    have all : OnePoint.some '' seg p q ⊆ A :=
      (image_mono segment_subset_closure_openSegment).trans
        ((image_closure_subset_closure_image OnePoint.continuous_coe).trans
          (closure_minimal miss ha))
    rw [inter_eq_left.mpr all]
    exact PTrace.segment p q
  apply PTrace.finite
  · apply ((finite_singleton (q : Sphere)).insert (p : Sphere)).subset
    rintro _ ⟨⟨w,hw,rfl⟩,hw'⟩
    rw [seg,segment_eq_image_lineMap] at hw
    obtain ⟨t,ht,rfl⟩ := hw
    rcases ht.1.eq_or_lt with e|lt
    · simp [← e]
    rcases ht.2.eq_or_lt with e|lt'
    · simp [e]
    exact (hit ⟨_,⟨_,by rw [openSegment_eq_image_lineMap]; exact ⟨t,⟨lt,lt'⟩,rfl⟩,rfl⟩,hw'⟩).elim
  rintro _ ⟨⟨w,_,rfl⟩,_⟩
  exact ⟨w,rfl⟩

lemma PTrace.clipSegment (p q : Plane) (ha : IsClosed A) (hb : IsClosed B)
    (sub : OnePoint.some '' seg p q ⊆ A ∪ B) (points : List Plane)
    (overlap : A ∩ B ⊆ OnePoint.some '' {z | z ∈ points}) :
    PTrace ((OnePoint.some '' seg p q) ∩ A) := by
  by_cases e : p = q
  · subst q
    apply PTrace.finite
    · simp only [seg,segment_same,image_singleton]
      exact (finite_singleton _).inter_of_left _
    rintro _ ⟨⟨w,_,rfl⟩,_⟩
    exact ⟨w,rfl⟩
  let L := Schoenflies.subdivide [(p,q)] points
  have eq : carrier {e | e ∈ L} = seg p q := by
    change Schoenflies.cover L = _
    unfold L
    rw [Schoenflies.subdivide_cover]
    simp [Schoenflies.cover,Schoenflies.Piece.seg,seg]
  rw [← eq] at sub ⊢
  apply PTrace.of_pieces (List.finite_toSet L)
  intro e he
  have inc : seg e.1 e.2 ⊆ carrier {e | e ∈ L} :=
    subset_iUnion₂_of_subset e he Subset.rfl
  apply PTrace.clipPiece _ _ ha hb ((image_mono inc).trans sub)
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ h
  have m := OnePoint.coe_injective.mem_set_image.mp (overlap h)
  have nd : ∀ e ∈ [(p,q)], Schoenflies.Piece.Nondeg e := by
    simpa [Schoenflies.Piece.Nondeg]
  exact Schoenflies.subdivide_avoids points nd z m e he hz

lemma PTrace.clip (h : PTrace (A ∪ B)) (ha : IsClosed A) (hb : IsClosed B)
    (hit : (A ∩ B).Finite) : PTrace A := by
  let Z : Set Plane := OnePoint.some ⁻¹' (A ∩ B)
  have fz : Z.Finite := hit.preimage OnePoint.coe_injective.injOn
  have pts : A ∩ B ⊆ OnePoint.some '' {z | z ∈ fz.toFinset.toList} := by
    intro z hz
    obtain ⟨p,rfl⟩ := h.plane (.inl hz.1)
    exact ⟨p,by simpa [Z] using hz,rfl⟩
  obtain ⟨S,hs,eq⟩ := h
  have sub : OnePoint.some '' carrier S ∩ A = A := by rw [eq,union_inter_cancel_left]
  rw [← sub]
  apply PTrace.of_pieces hs
  intro e he
  exact PTrace.clipSegment _ _ ha hb ((image_mono
    (subset_iUnion₂_of_subset e he Subset.rfl)).trans eq.le) _ pts

end GroupOptimization.GeneralDeltaIP.Astra.Disk
