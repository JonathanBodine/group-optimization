import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.CrossingParity
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PolygonalPaths

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {C : PolygonalPath} {x y z : ℂ} {A B T : Set ℂ} {D : Set Sphere}

theorem Disk.DrawingFacts.append (A B : PolygonalPath) (eq : A.w A.n = B.w 0) :
    ∃ D : PolygonalPath, D.n = A.n + B.n ∧ (∀ i ≤ A.n, D.w i = A.w i) ∧
      (∀ j, D.w (A.n+j) = B.w j) ∧ (∀ i < A.n, D.step i = A.step i) ∧
      (∀ j, D.step (A.n+j) = B.step j) ∧ locus D.parts = locus A.parts ∪ locus B.parts := by
  let D : PolygonalPath := ⟨A.n+B.n,fun i ↦ if i ≤ A.n then A.w i else B.w (i-A.n)⟩
  have l (i) (hi : i ≤ A.n) : D.w i = A.w i := ite_eq_left hi
  have r (j) : D.w (A.n+j) = B.w j := by
    cases j with
    | zero => exact (l _ le_rfl).trans eq
    | succ j => simp [D]
  have sl (i) (hi : i < A.n) : D.step i = A.step i := by
    rw [PolygonalPath.step,l i hi.le,l (i+1) hi]; rfl
  have sr (j) : D.step (A.n+j) = B.step j := by
    rw [PolygonalPath.step,r,add_assoc,r]; rfl
  refine ⟨D,rfl,l,r,sl,sr,?_⟩
  apply Set.Subset.antisymm
  swap
  · rintro z (ha|hb)
    · obtain ⟨i,hi,hz⟩ := polygonalPaths_aux_locus.mp ha
      exact Disk.DrawingFacts.piece (C := D) (i := i) (by change i < A.n+B.n; omega)
        (by rw [sl _ hi]; exact hz)
    obtain ⟨j,hj,hz⟩ := polygonalPaths_aux_locus.mp hb
    exact Disk.DrawingFacts.piece (C := D) (i := A.n+j) (by change A.n+j < A.n+B.n; omega)
      (by rw [sr]; exact hz)
  intro z hz
  obtain ⟨s,hs,hz⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  have size : i < A.n+B.n := Finset.mem_range.mp hi
  by_cases lt : i < A.n
  · rw [sl i lt] at hz
    exact .inl (Disk.DrawingFacts.piece lt hz)
  · rw [← Nat.add_sub_of_le (le_of_not_gt lt), sr] at hz
    exact .inr (Disk.DrawingFacts.piece (by omega) hz)

theorem Disk.DrawingFacts.ends {x y : ℂ} (h : C.Arc x y)
    {i : ℕ} (hi : i < C.n) :
    (x ∈ linePart (C.step i) → i = 0) ∧ (y ∈ linePart (C.step i) → i+1 = C.n) := by
  obtain ⟨_,rfl,rfl,_,ne,simple⟩ := h
  constructor
  · intro hx
    by_contra bad
    rcases simple 0 i (by omega) hi ⟨left_mem_segment ℝ _ _,hx⟩ with ⟨eq, he⟩ | ⟨hc,_⟩
    · exact ne 0 (by omega) (he.trans (congrArg C.w eq))
    · exact hc
  · intro hy
    by_contra bad
    have last : C.w C.n ∈ linePart (C.step (C.n-1)) := by
      simpa [linePart, PolygonalPath.step, Nat.sub_add_cancel (show 1 ≤ C.n by omega)]
        using right_mem_segment ℝ (C.w (C.n-1)) (C.w C.n)
    rcases simple i (C.n-1) (by omega) (by omega) ⟨hy,last⟩ with ⟨_,he⟩ | ⟨hc,_⟩
    · exact ne (C.n-1) (by omega) (he.symm.trans (congrArg C.w (by omega)))
    · exact hc

theorem Disk.DrawingFacts.close {A B : PolygonalPath} {x y : ℂ}
    (ha : A.Arc x y) (hb : B.Arc y x)
    (meet : locus A.parts ∩ locus B.parts ⊆ ({x,y} : Set ℂ)) :
    ∃ D : PolygonalPath, D.Curve ∧ A.step 0 ∈ D.parts ∧
      locus D.parts = locus A.parts ∪ locus B.parts := by
  obtain ⟨D,len,l,r,sl,sr,sub⟩ := Disk.DrawingFacts.append A B (ha.2.2.1.trans hb.2.1.symm)
  have na := ha.1
  have nb := hb.1
  have fst : D.w 0 = x := (l _ (Nat.zero_le _)).trans ha.2.1
  have size : 3 ≤ D.n := by
    by_contra bad
    have a : A.w 1 = y := (congrArg A.w (show 1 = A.n by omega)).trans ha.2.2.1
    have b : B.w 1 = x := (congrArg B.w (show 1 = B.n by omega)).trans hb.2.2.1
    have z := meet (a := midpoint ℝ x y) ⟨Disk.DrawingFacts.piece na
      (by simp [linePart, PolygonalPath.step, ha.2.1, a, midpoint_mem_segment]),
      Disk.DrawingFacts.piece nb (by
        simp only [linePart, PolygonalPath.step, hb.2.1, zero_add, b]
        rw [segment_symm]
        exact midpoint_mem_segment _ _)⟩
    simp [ha.2.2.2.1] at z
  refine ⟨D,⟨size,by rw [len,r,hb.2.2.1,fst],?_,?_⟩,
    Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),(sl 0 na)⟩,sub⟩
  · intro i hi
    by_cases lt : i < A.n
    · rw [l _ lt.le, l _ lt]
      exact ha.2.2.2.2.1 i lt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [r,add_assoc,r]
    exact hb.2.2.2.2.1 k (by omega)
  · intro i j lt hj z hz
    by_cases lj : j < A.n
    · rw [sl j lj, sl i (lt.trans lj)] at hz
      rw [l j lj.le]
      exact (ha.2.2.2.2.2 i j lt lj hz).imp_right fun h ↦ h.1.elim
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lj)
    have hk : k < B.n := by omega
    rw [sr] at hz
    by_cases li : i < A.n
    · rw [sl _ li] at hz
      rcases meet ⟨Disk.DrawingFacts.piece li hz.1, Disk.DrawingFacts.piece hk hz.2⟩
        with ex | ey
      · subst z
        exact .inr ⟨trivial,(Disk.DrawingFacts.ends ha li).1 hz.1,
          by have := (Disk.DrawingFacts.ends hb hk).2 hz.2; omega,fst.symm⟩
      · change z = y at ey
        subst z
        have k0 := (Disk.DrawingFacts.ends hb hk).1 hz.2
        have last := (Disk.DrawingFacts.ends ha li).2 hz.1
        exact .inl ⟨by omega,by rw [r,k0,hb.2.1]⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt li)
    rw [sr] at hz
    rcases hb.2.2.2.2.2 m k (by omega) hk hz with ⟨ek,ez⟩ | ⟨hc,_⟩
    · exact .inl ⟨by omega,by rw [r,ez]⟩
    · exact hc.elim

def polygonalFans_aux_arc (A : Set ℂ) (x y : ℂ) :=
  ∃ P : PolygonalPath, P.Arc x y ∧ locus P.parts = A

theorem polygonalFans_aux_points (h : polygonalFans_aux_arc A x y) :
    x ∈ A ∧ y ∈ A ∧ x ≠ y := by
  obtain ⟨P,⟨hn,rfl,rfl,ne,_⟩,rfl⟩ := h
  refine ⟨Disk.DrawingFacts.piece (i := 0) hn (left_mem_segment _ _ _),?_,ne⟩
  apply Disk.DrawingFacts.piece (i := P.n-1) (by omega)
  simpa [linePart,PolygonalPath.step,Nat.sub_add_cancel hn] using
    right_mem_segment ℝ (P.w (P.n-1)) (P.w P.n)

theorem polygonalFans_aux_reverse (h : polygonalFans_aux_arc A x y) :
    polygonalFans_aux_arc A y x := by
  obtain ⟨P,⟨hn,rfl,rfl,ne,simpP⟩,rfl⟩ := h
  let Q : PolygonalPath := ⟨P.n,fun i ↦ P.w (P.n-i)⟩
  have eq (i) (hi : i < P.n) :
      linePart (Q.step i) = linePart (P.step (P.n-i-1)) := by
    simp only [linePart,PolygonalPath.step,Q,show P.n-i-1+1 = P.n-i by omega,
      show P.n-(i+1) = P.n-i-1 by omega]
    rw [segment_symm]
  refine ⟨Q,⟨hn,rfl,by simp [Q],ne.symm,?_,?_⟩,?_⟩
  · intro i hi
    change i < P.n at hi
    change P.w (P.n-i) ≠ P.w (P.n-(i+1))
    rw [show P.n-i = P.n-(i+1)+1 by omega]
    exact (simpP.1 _ (by omega)).symm
  · intro i j lt hj z hz
    change j < P.n at hj
    rw [eq i (lt.trans hj),eq j hj,Set.inter_comm] at hz
    rcases simpP.2 _ _ (by omega) (by omega) hz with ⟨a,b⟩|⟨f,_⟩
    · exact .inl ⟨by omega,b.trans (congrArg P.w (show P.n-i-1 = P.n-j by omega))⟩
    exact f.elim
  ext z
  rw [polygonalPaths_aux_locus,polygonalPaths_aux_locus]
  constructor
  · rintro ⟨i,hi,h⟩
    change i < P.n at hi
    exact ⟨P.n-i-1,by omega,(eq i hi).subset h⟩
  rintro ⟨i,hi,h⟩
  have lt : P.n-i-1 < P.n := by omega
  refine ⟨P.n-i-1,lt,(eq _ lt).symm.subset ?_⟩
  rw [show P.n-(P.n-i-1)-1 = i by omega]
  exact h

end

namespace Disk

section

open Filter Topology

variable {A B C D S T : Set Sphere} {x y : Sphere}

private theorem crosscuts_aux_arc (a : Arc A x y) :
    x ∈ A ∧ y ∈ A ∧ IsClosed A ∧ IsPreconnected A ∧ (A \ {x,y}).Nonempty := by
  obtain ⟨f,rfl,rfl⟩ := a
  let g (t : unitInterval) := (f t).val
  have cg : Continuous g := continuous_subtype_val.comp f.continuous
  have ig : Injective g := Subtype.val_injective.comp f.injective
  have range : Set.range g = A := by
    ext w
    exact ⟨by rintro ⟨t,rfl⟩; exact (f t).property,
      fun hw ↦ ⟨f.symm ⟨w,hw⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩⟩
  let m : unitInterval := ⟨1/2,by norm_num⟩
  refine ⟨(f _).property,(f _).property,range ▸ (isCompact_range cg).isClosed,
    range ▸ isPreconnected_range cg,_,(f m).property,?_⟩
  rintro (e|e)
  · have h := congrArg Subtype.val (ig (show g m = g 0 from e))
    norm_num [m] at h
  have h := congrArg Subtype.val (ig (show g m = g 1 from e))
  norm_num [m] at h

private theorem crosscuts_aux_minimal (a : Arc A x y) (sub : S ⊆ A)
    (hs : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) : A ⊆ S := by
  obtain ⟨e,rfl,rfl⟩ := a
  let g (t : unitInterval) := (e t).val
  have inj : Injective g := Subtype.val_injective.comp e.injective
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have inc : S ⊆ Set.range g := fun z hz ↦
    ⟨e.symm ⟨z,sub hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have ord := (hs.preimage_of_isClosedMap inj hg.isClosedMap inc).ordConnected
  intro z hz
  obtain ⟨t,rfl⟩ : z ∈ Set.range g := ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ord.out (show (0 : unitInterval) ∈ g ⁻¹' S from hx)
    (show (1 : unitInterval) ∈ g ⁻¹' S from hy) (show t ∈ Set.Icc 0 1 from t.property)

/-- A sufficiently small segment from a point of one arc to another nearby
point of it cannot switch to the complementary arc. The two arcs can meet
only at finitely many points, and the segment with its first point removed
is connected. -/
private theorem crosscuts_aux_local {U V : Set ℂ} (cu : IsClosed U) (cv : IsClosed V)
    (fin : (U ∩ V).Finite) (Ξ : PolygonalSet) (cover : U ∪ V = locus Ξ) (p : ℂ) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝[U] p, segment ℝ p q ⊆ U := by
  have ev : ∀ᶠ q in 𝓝 p, ∀ s ∈ Ξ, q ∈ linePart s → p ∈ linePart s := by
    rw [eventually_all_finset]
    intro s _
    by_cases h : p ∈ linePart s
    · exact Eventually.of_forall fun _ _ ↦ h
    have cl : IsCompact (linePart s) := by
      rw [linePart,segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact (cl.isClosed.isOpen_compl.eventually_mem h).mono fun _ hu hv ↦ (hu hv).elim
  obtain ⟨r,pos,avoid⟩ := Metric.isOpen_iff.mp (fin.sdiff (t := {p})).isClosed.isOpen_compl p
    (fun h ↦ h.2 rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ev,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p pos),self_mem_nhdsWithin] with q h close hq
  by_cases pq : p = q
  · subst q; simpa
  obtain ⟨s,hs,hqs⟩ := Set.mem_iUnion₂.mp (cover.subset (.inl hq))
  have sub := (convex_segment (𝕜 := ℝ) s.1 s.2).segment_subset (h s hs hqs) hqs
  have near := (convex_ball p r).segment_subset (Metric.mem_ball_self pos) close
  let W := segment ℝ p q \ {p}
  have con : IsPreconnected W := by
    apply (convex_openSegment (𝕜 := ℝ) p q).isPreconnected.subset_closure
    · exact fun z hz ↦ ⟨openSegment_subset_segment _ _ _ hz,by
        rintro rfl; exact pq (left_mem_openSegment_iff.mp hz)⟩
    exact Set.sdiff_subset.trans segment_subset_closure_openSegment
  have cov : W ⊆ U ∪ V :=
    fun _ hz ↦ cover.symm.subset (Set.mem_iUnion₂.mpr ⟨s,hs,sub hz.1⟩)
  have no (z) (hz : z ∈ W) (hit : z ∈ U ∩ V) : False := avoid (near hz.1) ⟨hit,hz.2⟩
  have hW := (isPreconnected_iff_subset_of_disjoint_closed.mp con U V cu cv cov
    (Set.eq_empty_of_forall_notMem fun z hz ↦ no z hz.1 hz.2)).resolve_right (fun hV ↦ by
      have mem : q ∈ W := ⟨right_mem_segment ..,Ne.symm pq⟩
      exact no q mem ⟨hq,hV mem⟩)
  intro z hz
  by_cases e : z = p
  · exact e.symm ▸ hp
  exact hW ⟨hz,e⟩

private theorem crosscuts_aux_finite (h : Polygonal C) :
    C ⊆ Set.range (fun z : ℂ ↦ (z : Sphere)) := by
  obtain ⟨Ξ,rfl⟩ := h
  intro z hz
  obtain ⟨_,_,w,_,e⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨w,e⟩

/-- Recover the ordered segments of a topological arc from a finite union
of segments, also allowing a complementary arc with the same endpoints. -/
private theorem crosscuts_aux_polygonal {u v : ℂ} (a : Arc A u v) (ne : u ≠ v)
    (cb : IsClosed B) (fin : (A ∩ B).Finite) (poly : Polygonal (A ∪ B)) :
    ∃ P : PolygonalPath, P.Arc u v ∧ liftPlane (locus P.parts) = A := by
  let j := fun z : ℂ ↦ (z : Sphere)
  let U := j ⁻¹' A
  let V := j ⁻¹' B
  have range : A ⊆ Set.range j := Set.subset_union_left.trans (crosscuts_aux_finite poly)
  obtain ⟨Ξ,eq⟩ := poly
  have cov : U ∪ V = locus Ξ := by
    change j ⁻¹' (A ∪ B) = _
    rw [eq,show (⋃ p ∈ Ξ, (fun z : ℂ ↦ (z : Sphere)) '' segment ℝ p.1 p.2) =
      j '' locus Ξ by simp only [j,locus,linePart,Set.image_iUnion]]
    exact Set.preimage_image_eq _ OnePoint.coe_injective
  obtain ⟨hu,hv,ca,con,_⟩ := crosscuts_aux_arc a
  have connected : IsPreconnected U := con.preimage_of_isOpenMap
    OnePoint.coe_injective OnePoint.isOpenMap_coe range
  have localSeg := crosscuts_aux_local (ca.preimage OnePoint.continuous_coe)
    (cb.preimage OnePoint.continuous_coe) (fin.preimage OnePoint.coe_injective.injOn) Ξ cov
  have walk : polygonalPaths_aux_walk U u v := by
    let rel (p q : ℂ) := polygonalPaths_aux_walk U q v → polygonalPaths_aux_walk U p v
    have all : rel u v := by
      refine connected.induction₂' rel ?_ (fun _ _ _ _ _ _ ij jk ↦ ij ∘ jk) hu hv
      intro p hp
      filter_upwards [localSeg p hp] with q h
      exact ⟨fun w ↦ polygonalPaths_aux_front w h,fun w ↦
        polygonalPaths_aux_front w (by rw [segment_symm]; exact h)⟩
    exact all ⟨⟨0,fun _ ↦ v⟩,rfl,rfl,by simp [PolygonalPath.parts,locus]⟩
  obtain ⟨P,l,r,hP⟩ := walk
  obtain ⟨Q,hQ,sub,_⟩ := polygonalPaths.1 P (by rwa [l,r])
  rw [l,r] at hQ
  have inc : liftPlane (locus Q.parts) ⊆ A := by
    rintro _ ⟨z,hz,rfl⟩
    exact hP (sub hz)
  obtain ⟨f,hf,eq,first,last,_,_⟩ := planeLocalStructure_aux_chain hQ.2.2.2.2 hQ.1 False.elim
  have pos : (0 : ℝ) ≤ Q.n := by positivity
  refine ⟨Q,hQ,Set.Subset.antisymm inc (crosscuts_aux_minimal a inc ?_ ?_ ?_)⟩
  · rw [← eq]
    exact isPreconnected_Icc.image _ hf
  · rw [← eq,← hQ.2.1,← first]
    exact Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr pos)
  rw [← eq,← hQ.2.2.1,← last]
  exact Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr pos)

end

section

variable {A B C D S T : Set Sphere} {x y : Sphere}

private def crosscuts_aux_cycle (C : Set Sphere) :=
  ∃ P : PolygonalPath, P.Curve ∧ liftPlane (locus P.parts) = C

private theorem crosscuts_aux_close {u v : ℂ} {P Q : PolygonalPath}
    (hp : P.Arc u v) (hq : Q.Arc u v)
    (ep : liftPlane (locus P.parts) = A) (eq : liftPlane (locus Q.parts) = B)
    (meet : A ∩ B ⊆ {↑u,↑v}) : crosscuts_aux_cycle (A ∪ B) := by
  obtain ⟨R,hR,er⟩ := polygonalFans_aux_reverse
    (show polygonalFans_aux_arc (locus Q.parts) u v from ⟨Q,hq,rfl⟩)
  have m : locus P.parts ∩ locus R.parts ⊆ {u,v} := by
    rw [er]
    rintro z ⟨hz,hz'⟩
    have h := meet (a := (z : Sphere)) ⟨ep.subset ⟨z,hz,rfl⟩,eq.subset ⟨z,hz',rfl⟩⟩
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,OnePoint.coe_eq_coe] using h
  obtain ⟨F,hF,_,e⟩ := Disk.DrawingFacts.close hp hR m
  refine ⟨F,hF,?_⟩
  rw [e,er,← ep,← eq]
  exact Set.image_union ..

private theorem crosscuts_aux_connected (hs : S ∈ components C) :
    IsConnected S ∧ S ⊆ C := by
  obtain ⟨z,hz,rfl⟩ := hs
  exact ⟨isConnected_connectedComponentIn_iff.mpr hz,connectedComponentIn_subset ..⟩

private theorem crosscuts_aux_unique (hs : S ∈ components C) (ht : T ∈ components C)
    {z} (zs : z ∈ S) (zt : z ∈ T) : S = T := by
  obtain ⟨_,_,rfl⟩ := hs
  obtain ⟨_,_,rfl⟩ := ht
  exact (connectedComponentIn_eq zs).trans (connectedComponentIn_eq zt).symm

/-- The other side is the complement of the closed disk. -/
private theorem crosscuts_aux_other (curve : Curve C) (hs : S ∈ components Cᶜ) :
    (closure S)ᶜ ∈ components Cᶜ ∧ interior (closure S) = S ∧
    frontier (closure S) = C ∧ closure S = S ∪ C := by
  obtain ⟨n,bd⟩ := jordanCurves C curve
  have alt : ∃ T, S ≠ T ∧ components Cᶜ = {S,T} := by
    obtain ⟨U,V,ne,eq⟩ := Set.ncard_eq_two.mp n
    rw [eq,Set.mem_insert_iff,Set.mem_singleton_iff] at hs
    rcases hs with rfl|rfl
    · exact ⟨V,ne,eq⟩
    exact ⟨U,ne.symm,eq.trans (Set.pair_comm ..)⟩
  obtain ⟨T,ne,eq⟩ := alt
  have ht : T ∈ components Cᶜ := eq.symm.subset (.inr rfl)
  have cls : closure S = S ∪ C := (closure_eq_self_union_frontier _).trans
    (by rw [(bd _ hs).1])
  have clt : closure T = T ∪ C := (closure_eq_self_union_frontier _).trans
    (by rw [(bd _ ht).1])
  have dis : Disjoint S T := Set.disjoint_left.mpr fun _ zs zt ↦
    ne (crosscuts_aux_unique hs ht zs zt)
  have cover : Cᶜ = S ∪ T := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (crosscuts_aux_connected hs).2
      (crosscuts_aux_connected ht).2)
    intro z hz
    have m := mem_connectedComponentIn hz
    have h : connectedComponentIn Cᶜ z ∈ components Cᶜ := ⟨z,hz,rfl⟩
    rw [eq,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with e|e
    · exact .inl (e ▸ m)
    exact .inr (e ▸ m)
  have outside : (closure S)ᶜ = T := by
    rw [cls,Set.compl_union,cover]
    exact Set.ext fun z ↦ ⟨fun h ↦ h.2.resolve_left h.1,
      fun h ↦ ⟨fun b ↦ Set.disjoint_left.mp dis b h,.inr h⟩⟩
  refine ⟨outside.symm ▸ ht,?_,?_,cls⟩
  · rw [interior_eq_compl_closure_compl,outside,clt,Set.compl_union,cover]
    exact Set.ext fun z ↦ ⟨fun h ↦ h.2.resolve_right h.1,
      fun h ↦ ⟨fun b ↦ Set.disjoint_left.mp dis h b,.inl h⟩⟩
  rw [← frontier_compl,outside]
  exact (bd _ ht).1

private theorem crosscuts_aux_disk (h : ClosedDisk D) :
    IsClosed D ∧ Polygonal (frontier D) ∧ interior D ∈ components (frontier D)ᶜ ∧
      Dᶜ ∈ components (frontier D)ᶜ := by
  obtain ⟨C,S,hc,p,hs,rfl⟩ := h
  obtain ⟨other,ins,fr,_⟩ := crosscuts_aux_other hc hs
  rw [ins,fr]
  exact ⟨isClosed_closure,p,hs,other⟩

/-- For a new boundary select the side away from the exterior of the old disk. -/
private structure crosscuts_aux_piece (D C S : Set Sphere) : Prop where
  side : S ∈ components Cᶜ
  outside : (closure S)ᶜ ∈ components Cᶜ
  disk : ClosedDisk (closure S)
  front : frontier (closure S) = C
  cl : closure S = S ∪ C
  op : IsOpen S
  con : IsConnected S
  sub : S ⊆ interior D
  ext : Dᶜ ⊆ (closure S)ᶜ

private theorem crosscuts_aux_choose (con : IsConnected Dᶜ) (cyc : crosscuts_aux_cycle C)
    (sub : C ⊆ D) : ∃ S, crosscuts_aux_piece D C S := by
  obtain ⟨P,hp,rfl⟩ := cyc
  have curve := planeLocalStructure_aux_curve hp
  obtain ⟨w,hw⟩ := con.1
  let T := connectedComponentIn (liftPlane (locus P.parts))ᶜ w
  have ext : Dᶜ ⊆ T := con.2.subset_connectedComponentIn hw (Set.compl_subset_compl.mpr sub)
  have ht : T ∈ components (liftPlane (locus P.parts))ᶜ :=
    ⟨w,Set.compl_subset_compl.mpr sub hw,rfl⟩
  have hs := (crosscuts_aux_other curve ht).1
  obtain ⟨other,_,fr,cl⟩ := crosscuts_aux_other curve hs
  have op : IsOpen (closure T)ᶜ := isClosed_closure.isOpen_compl
  refine ⟨_,hs,other,⟨_,_,curve,⟨P.parts,?_⟩,hs,rfl⟩,fr,cl,op,
    (crosscuts_aux_connected hs).1,interior_maximal ?_ op,?_⟩
  · simp only [liftPlane,locus,Set.image_iUnion,linePart]
  · intro z hz
    by_contra no
    exact hz (subset_closure (ext no))
  intro z hz h
  rcases cl.subset h with off|onC
  · exact off (subset_closure (ext hz))
  exact hz (sub onC)

private theorem crosscuts_aux_apart {E : Set Sphere}
    (s : crosscuts_aux_piece D (A ∪ B) S) (t : crosscuts_aux_piece D (A ∪ E) T)
    (be : B ∪ E = frontier D) (witness : (B \ (A ∪ E)).Nonempty) : Disjoint S T := by
  have off : S ⊆ (A ∪ E)ᶜ := by
    intro z hz he
    rcases he with h|h
    · exact (crosscuts_aux_connected s.side).2 hz (.inl h)
    exact (be.subset (.inr h)).2 (s.sub hz)
  apply Set.disjoint_left.mpr
  intro z zs zt
  have sub : S ⊆ T := by
    obtain ⟨w,_,eq⟩ := t.side
    rw [eq] at zt ⊢
    rw [connectedComponentIn_eq zt]
    exact s.con.2.subset_connectedComponentIn zs off
  obtain ⟨p,hp,notin⟩ := witness
  have hit := closure_mono sub (s.cl.symm.subset (.inr (.inr hp)))
  exact (be.subset (.inl hp)).2 (t.sub ((t.cl.subset hit).resolve_right notin))

end

section

variable {A B C D S T : Set Sphere} {u v z w : ℂ} {P Q ζ : PolygonalPath}
  {Ξ : PolygonalSet}

private theorem crosscuts_aux_locus {Φ : PolygonalSet} (sub : Φ ⊆ Ξ) : locus Φ ⊆ locus Ξ := by
  intro p hp
  obtain ⟨s,hs,hp⟩ := Set.mem_iUnion₂.mp hp
  exact Set.mem_iUnion₂.mpr ⟨s,sub hs,hp⟩

private theorem crosscuts_aux_parity (hp : P.Curve) (eq : liftPlane (locus P.parts) = C)
    (hζ : ζ.Arc z w) (gp : GeneralPosition ζ Ξ) (sub : P.parts ⊆ Ξ)
    (oz : (z : Sphere) ∉ C) (ow : (w : Sphere) ∉ C) :
    (liftPlane (locus ζ.parts) ∩ C).Finite ∧
      ((∃ U ∈ components Cᶜ, (z : Sphere) ∈ U ∧ (w : Sphere) ∈ U) ↔
        Even (liftPlane (locus ζ.parts) ∩ C).ncard) := by
  subst C
  have pos : GeneralPosition ζ P.parts :=
    ⟨gp.1.subset (Set.inter_subset_inter_right _ (crosscuts_aux_locus sub)),
      fun a ha b hb ↦ gp.2 a ha b (sub hb)⟩
  rw [liftPlane,liftPlane,← Set.image_inter OnePoint.coe_injective,
    Set.ncard_image_of_injective _ OnePoint.coe_injective]
  exact ⟨pos.1.image _,crossingParity _ _ _ _ hp hζ
    (fun h ↦ oz ⟨z,h,rfl⟩) (fun h ↦ ow ⟨w,h,rfl⟩) pos⟩

private theorem crosscuts_aux_noEnds (hp : P.Arc u v) (gp : GeneralPosition ζ Ξ)
    (sub : P.parts ⊆ Ξ) : Disjoint (liftPlane (locus ζ.parts)) {↑u,↑v} := by
  have avoid {i} (hi : i < P.n) {p : ℂ} (hz : p ∈ locus ζ.parts)
      (hit : p ∈ linePart (P.step i)) : p ≠ P.w i ∧ p ≠ P.w (i+1) := by
    obtain ⟨s,hs,hs'⟩ := Set.mem_iUnion₂.mp hz
    have h := gp.2 s hs (P.step i)
      (sub (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)) p ⟨hs',hit⟩
    exact ⟨h.2.1,h.2.2.1⟩
  rw [← hp.2.1,← hp.2.2.1]
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp',rfl⟩ h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,OnePoint.coe_eq_coe] at h
  rcases h with e|e
  · exact (avoid hp.1 hp' (e.symm ▸ (show P.w 0 ∈ linePart (P.step 0)
      from left_mem_segment ..))).1 e
  have hn := hp.1
  have last : p = P.w (P.n-1+1) := by rwa [Nat.sub_add_cancel hn]
  exact (avoid (i := P.n-1) (by omega) hp'
    (last.symm ▸ (show P.w (P.n-1+1) ∈ linePart (P.step (P.n-1))
      from right_mem_segment ..))).2 last

private theorem crosscuts_aux_even {X Y Z : Set Sphere} (fin : (Z ∩ (X ∪ Y)).Finite)
    (no : Disjoint Z {↑u,↑v}) (meet : X ∩ Y ⊆ {↑u,↑v}) :
    Even (Z ∩ (X ∪ Y)).ncard ↔ (Even (Z ∩ X).ncard ↔ Even (Z ∩ Y).ncard) := by
  rw [Set.inter_union_distrib_left] at fin ⊢
  have d : Disjoint (Z ∩ X) (Z ∩ Y) := Set.disjoint_left.mpr fun _ hx hy ↦
    Set.disjoint_left.mp no hx.1 (meet ⟨hx.2,hy.2⟩)
  rw [Set.ncard_union_eq d (fin.subset Set.subset_union_left)
    (fin.subset Set.subset_union_right),Nat.even_add]

end

section

variable {A B E D S T : Set Sphere} {u v : ℂ} {P : PolygonalPath}

/-- A point inside the original disk but outside both closed pieces would
give even crossing counts on both new curves and an odd count on the old one. -/
private theorem crosscuts_aux_cover
    (hd : ClosedDisk D) (hp : P.Arc u v) (ep : liftPlane (locus P.parts) = A)
    (be : B ∪ E = frontier D)
    (ab : A ∩ B ⊆ {↑u,↑v}) (ae : A ∩ E ⊆ {↑u,↑v}) (meet : B ∩ E ⊆ {↑u,↑v})
    (old : crosscuts_aux_cycle (B ∪ E)) (l : crosscuts_aux_cycle (A ∪ B))
    (r : crosscuts_aux_cycle (A ∪ E))
    (s : crosscuts_aux_piece D (A ∪ B) S) (t : crosscuts_aux_piece D (A ∪ E) T) :
    interior D \ A ⊆ S ∪ T := by
  obtain ⟨cl,_,inside,outside⟩ := crosscuts_aux_disk hd
  intro p hit
  by_contra missing
  have os : p ∈ (closure S)ᶜ := by
    rw [s.cl]
    rintro (h|h|h)
    · exact missing (.inl h)
    · exact hit.2 h
    exact (be.subset (.inl h)).2 hit.1
  have ot : p ∈ (closure T)ᶜ := by
    rw [t.cl]
    rintro (h|h|h)
    · exact missing (.inr h)
    · exact hit.2 h
    exact (be.subset (.inr h)).2 hit.1
  have dense : DenseRange (fun z : ℂ ↦ (z : Sphere)) := OnePoint.denseRange_coe
  obtain ⟨z,iz,sz,tz⟩ := dense.exists_mem_open
    (isOpen_interior.inter (isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl))
    ⟨p,hit.1,os,ot⟩
  obtain ⟨w,ow⟩ := dense.exists_mem_open cl.isOpen_compl
    (crosscuts_aux_connected outside).1.1
  have ne : z ≠ w := by rintro rfl; exact ow (interior_subset iz)
  have zw (q : ℂ) (qs : (q : Sphere) ∈ (closure S)ᶜ) (qt : (q : Sphere) ∈ (closure T)ᶜ) :
      (q : Sphere) ∉ A ∪ B ∧ (q : Sphere) ∉ A ∪ E ∧ (q : Sphere) ∉ B ∪ E := by
    have l := (crosscuts_aux_connected s.outside).2 qs
    have r := (crosscuts_aux_connected t.outside).2 qt
    exact ⟨l,r,fun h ↦ h.elim (fun a ↦ l (.inr a)) (fun b ↦ r (.inr b))⟩
  obtain ⟨zl,zr,zo⟩ := zw z sz tz
  obtain ⟨wl,wr,wo⟩ := zw w (s.ext ow) (t.ext ow)
  obtain ⟨F,hF,eF⟩ := old
  obtain ⟨L,hL,eL⟩ := l
  obtain ⟨R,hR,eR⟩ := r
  let Ξ := (P.parts ∪ F.parts) ∪ (L.parts ∪ R.parts)
  have clear (q : ℂ) (hl : (q : Sphere) ∉ A ∪ B) (hr : (q : Sphere) ∉ A ∪ E)
      (ho : (q : Sphere) ∉ B ∪ E) : q ∉ locus Ξ := by
    intro hq
    obtain ⟨i,hi,hqi⟩ := Set.mem_iUnion₂.mp hq
    have onPart (X : PolygonalSet) (mem : i ∈ X) : (q : Sphere) ∈ liftPlane (locus X) :=
      ⟨q,Set.mem_iUnion₂.mpr ⟨i,mem,hqi⟩,rfl⟩
    simp only [Ξ,Finset.mem_union] at hi
    rcases hi with (h|h)|(h|h)
    · exact hl (.inl (ep.subset (onPart _ h)))
    · exact ho (eF.subset (onPart _ h))
    · exact hl (eL.subset (onPart _ h))
    exact hr (eR.subset (onPart _ h))
  obtain ⟨ζ,hζ,_,gp⟩ := polygonalPaths.2.1 Set.univ Ξ z w isOpen_univ isConnected_univ
    ne trivial trivial (clear z zl zr zo) (clear w wl wr wo)
  have no := crosscuts_aux_noEnds hp gp
    (fun _ hi ↦ Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hi))))
  obtain ⟨fl,pl⟩ := crosscuts_aux_parity hL eL hζ gp
    (fun _ hi ↦ Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl hi)))) zl wl
  obtain ⟨fr,pr⟩ := crosscuts_aux_parity hR eR hζ gp
    (fun _ hi ↦ Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr hi)))) zr wr
  obtain ⟨fo,po⟩ := crosscuts_aux_parity hF eF hζ gp
    (fun _ hi ↦ Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hi)))) zo wo
  have left := (crosscuts_aux_even fl no ab).mp (pl.mp ⟨_,s.outside,sz,s.ext ow⟩)
  have right := (crosscuts_aux_even fr no ae).mp (pr.mp ⟨_,t.outside,tz,t.ext ow⟩)
  obtain ⟨U,hU,zu,wu⟩ := po.mpr ((crosscuts_aux_even fo no meet).mpr (left.symm.trans right))
  rw [be] at hU
  have eu := crosscuts_aux_unique inside hU iz zu
  exact ow (interior_subset (eu.symm.subset wu))

end

/-- Lemma 8.11(2). A polygonal crosscut splits the disk into two closed disks
whose boundaries use the two complementary arcs and whose intersection is the crosscut. -/
theorem crosscuts :
    ∀ (D A B₁ B₂ : Set Sphere) (x y : Sphere), ClosedDisk D → x ≠ y →
      x ∈ frontier D → y ∈ frontier D → Arc A x y → Polygonal A →
      A \ {x,y} ⊆ interior D → Arc B₁ x y → Arc B₂ x y →
      B₁ ∪ B₂ = frontier D → B₁ ∩ B₂ = {x,y} →
      ∃ S₁ S₂, S₁ ≠ S₂ ∧ components (interior D \ A) = {S₁,S₂} ∧
        S₁ ∈ components (A ∪ B₁)ᶜ ∧ S₂ ∈ components (A ∪ B₂)ᶜ ∧
        ClosedDisk (closure S₁) ∧ ClosedDisk (closure S₂) ∧
        frontier (closure S₁) = A ∪ B₁ ∧ frontier (closure S₂) = A ∪ B₂ ∧
        closure S₁ ∪ closure S₂ = D ∧ closure S₁ ∩ closure S₂ = A := by
  intro D A B E x y hd ne hx hy a ap inside b e be meet
  obtain ⟨cl,poly,_,out⟩ := crosscuts_aux_disk hd
  obtain ⟨u,rfl⟩ := crosscuts_aux_finite poly hx
  obtain ⟨v,rfl⟩ := crosscuts_aux_finite poly hy
  have uv : u ≠ v := fun h ↦ ne (congrArg (fun z : ℂ ↦ (z : Sphere)) h)
  obtain ⟨au,av,_⟩ := crosscuts_aux_arc a
  have fin : (B ∩ E).Finite := by rw [meet]; exact Set.toFinite _
  obtain ⟨P,hP,p⟩ := crosscuts_aux_polygonal (B := ∅) a uv isClosed_empty
    (by simp) (by simpa using ap)
  obtain ⟨Q,hQ,q⟩ := crosscuts_aux_polygonal b uv (crosscuts_aux_arc e).2.2.1
    fin (by rw [be]; exact poly)
  obtain ⟨R,hR,r⟩ := crosscuts_aux_polygonal e uv (crosscuts_aux_arc b).2.2.1
    (by rw [Set.inter_comm]; exact fin) (by rw [Set.union_comm,be]; exact poly)
  have ab : A ∩ B ⊆ {↑u,↑v} := by
    rintro z ⟨ha,hb⟩
    by_contra off
    exact (be.subset (.inl hb)).2 (inside ⟨ha,off⟩)
  have ae : A ∩ E ⊆ {↑u,↑v} := by
    rintro z ⟨ha,he⟩
    by_contra off
    exact (be.subset (.inr he)).2 (inside ⟨ha,off⟩)
  have old := crosscuts_aux_close hQ hR q r meet.subset
  have left := crosscuts_aux_close hP hQ p q ab
  have right := crosscuts_aux_close hP hR p r ae
  have aD : A ⊆ D := by
    intro z hz
    by_cases h : z ∈ ({↑u,↑v} : Set Sphere)
    · exact cl.frontier_subset (Set.pair_subset_iff.mpr ⟨hx,hy⟩ h)
    exact interior_subset (inside ⟨hz,h⟩)
  have bd := be.subset.trans cl.frontier_subset
  have con := (crosscuts_aux_connected out).1
  obtain ⟨S,s⟩ := crosscuts_aux_choose con left
    (Set.union_subset aD (Set.subset_union_left.trans bd))
  obtain ⟨T,t⟩ := crosscuts_aux_choose con right
    (Set.union_subset aD (Set.subset_union_right.trans bd))
  have dis : Disjoint S T := by
    obtain ⟨z,hb,off⟩ := (crosscuts_aux_arc b).2.2.2.2
    exact crosscuts_aux_apart s t be ⟨z,hb,fun h ↦ off (h.elim
      (fun ha ↦ ab ⟨ha,hb⟩) (fun he ↦ meet.subset ⟨hb,he⟩))⟩
  have cover : interior D \ A = S ∪ T := by
    refine Set.Subset.antisymm
      (crosscuts_aux_cover hd hP p be ab ae meet.subset old left right s t) ?_
    rintro z (h|h)
    · exact ⟨s.sub h,fun m ↦ (crosscuts_aux_connected s.side).2 h (.inl m)⟩
    exact ⟨t.sub h,fun m ↦ (crosscuts_aux_connected t.side).2 h (.inl m)⟩
  obtain ⟨diff,components_eq⟩ := jordanCurves_aux_components s.op t.op s.con t.con dis cover
  refine ⟨S,T,diff,components_eq,s.side,t.side,s.disk,t.disk,s.front,t.front,?_,?_⟩
  · refine Set.Subset.antisymm (Set.union_subset
      (closure_minimal (s.sub.trans interior_subset) cl)
      (closure_minimal (t.sub.trans interior_subset) cl)) ?_
    rw [s.cl,t.cl]
    intro z hz
    by_cases h : z ∈ interior D
    · by_cases ha : z ∈ A
      · exact .inl (.inr (.inl ha))
      exact (cover.subset ⟨h,ha⟩).elim (fun hs ↦ .inl (.inl hs)) (fun ht ↦ .inr (.inl ht))
    exact (be.symm.subset ⟨subset_closure hz,h⟩).elim
      (fun hb ↦ .inl (.inr (.inr hb))) (fun he ↦ .inr (.inr (.inr he)))
  rw [s.cl,t.cl]
  refine Set.Subset.antisymm ?_ (fun _ ha ↦ ⟨.inr (.inl ha),.inr (.inl ha)⟩)
  rintro z ⟨hs,ht⟩
  rcases hs with hs|ha|hb
  · rcases ht with ht|ha|he
    · exact (Set.disjoint_left.mp dis hs ht).elim
    · exact ha
    exact ((be.subset (.inr he)).2 (s.sub hs)).elim
  · exact ha
  rcases ht with ht|ha|he
  · exact ((be.subset (.inl hb)).2 (t.sub ht)).elim
  · exact ha
  exact Set.pair_subset_iff.mpr ⟨au,av⟩ (meet.subset ⟨hb,he⟩)

end Disk
end GroupOptimization.DeltaModularIP
end
