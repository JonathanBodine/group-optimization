import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.PatchesAndGrids
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.JordanCurvesAndCrosscuts

/-!
# Annuli, cylindrical grids and transport of tests

The annulus construction of Lemma 8.12 and the results of Section 9 through
Proposition 9.9 supply the grid and boundary tests for Appendix D.24.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-! ## Annuli -/

-- The parametrizations of adjacent arcs concatenate without identifications
-- when the two loci meet only at their common end.
theorem DrawingFacts.reverse {A : Set Sphere} {x y : Sphere} (a : Arc A x y) :
    Arc A y x := by
  obtain ⟨f,h,k⟩ := a
  exact ⟨unitInterval.symmHomeomorph.trans f,by simpa using k,by simpa using h⟩

theorem transportOfTests_aux_concat {A B : Set Sphere} {x y z : Sphere}
    (a : Arc A x y) (b : Arc B y z) (meet : ∀ p ∈ A ∩ B, p = y) :
    Arc (A ∪ B) x z := by
  obtain ⟨f,h,k⟩ := a
  obtain ⟨g,l,m⟩ := b
  let p : _root_.Path x y := ⟨⟨fun t ↦ (f t).val,by fun_prop⟩,h,k⟩
  let q : _root_.Path y z := ⟨⟨fun t ↦ (g t).val,by fun_prop⟩,l,m⟩
  have ip : Injective p := fun _ _ e ↦ f.injective (Subtype.ext e)
  have iq : Injective q := fun _ _ e ↦ g.injective (Subtype.ext e)
  have diff (u v : unitInterval) (e : p u = q v) : (v : ℝ) = 0 := by
    have e' : q v = y := meet _ ⟨e ▸ (f u).property,(g v).property⟩
    rw [show v = 0 from iq (e'.trans q.source.symm)]
    rfl
  have inj : Injective (p.trans q) := by
    intro s t eq
    rw [_root_.Path.trans_apply,_root_.Path.trans_apply] at eq
    apply Subtype.ext
    split_ifs at eq
    · have := congrArg Subtype.val (ip eq)
      dsimp at this
      linarith
    · have := diff _ _ eq
      dsimp at this
      linarith
    · have := diff _ _ eq.symm
      dsimp at this
      linarith
    · have := congrArg Subtype.val (iq eq)
      dsimp at this
      linarith
  have ran : Set.range (p.trans q) = A ∪ B := by
    rw [_root_.Path.trans_range]
    congr 1
    · exact Set.ext fun a ↦ ⟨by rintro ⟨i,rfl⟩; exact (f i).property,fun ha ↦
        ⟨f.symm ⟨a,ha⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩⟩
    exact Set.ext fun b ↦ ⟨by rintro ⟨i,rfl⟩; exact (g i).property,fun hb ↦
      ⟨g.symm ⟨b,hb⟩,congrArg Subtype.val (g.apply_symm_apply _)⟩⟩
  let e := Equiv.ofInjective (p.trans q) inj
  have he : Continuous e := (p.trans q).continuous.subtype_mk _
  exact ⟨he.homeoOfEquivCompactToT2.trans (Homeomorph.setCongr ran),
    (p.trans q).source,(p.trans q).target⟩

theorem DrawingFacts.arc {A : Set Sphere} {x y : Sphere} (a : Arc A x y) :
    x ∈ A ∧ y ∈ A ∧ IsPreconnected A := by
  obtain ⟨f,h,k⟩ := a
  exact ⟨h ▸ (f 0).property,k ▸ (f 1).property,
    isPreconnected_iff_preconnectedSpace.mpr (f.surjective.denseRange.preconnectedSpace f.continuous)⟩

theorem DrawingFacts.component {C S : Set Sphere} (h : S ∈ Disk.components Cᶜ) :
    S ⊆ Cᶜ ∧ IsConnected S := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨connectedComponentIn_subset _ _, ⟨x, mem_connectedComponentIn hx⟩,
    isPreconnected_connectedComponentIn⟩

theorem DrawingFacts.other {C S : Set Sphere} (hc : Disk.Curve C)
    (hs : S ∈ Disk.components Cᶜ) :
    ∃ T ∈ Disk.components Cᶜ, T ≠ S ∧ Disk.components Cᶜ = {S,T} := by
  obtain ⟨T,U,ne,he⟩ := Set.ncard_eq_two.mp (Disk.jordanCurvesAndCrosscuts.1 C hc).1
  rw [he] at hs ⊢
  rcases hs with rfl | h
  · exact ⟨U, Or.inr rfl, ne.symm, rfl⟩
  rw [Set.mem_singleton_iff.mp h]
  exact ⟨T, Or.inl rfl, ne, Set.pair_comm _ _⟩

theorem DrawingFacts.componentClosure {C S : Set Sphere} (hc : Disk.Curve C)
    (hs : S ∈ Disk.components Cᶜ) : closure S = S ∪ C := by
  rw [closure_eq_self_union_frontier, ((Disk.jordanCurvesAndCrosscuts.1 C hc).2 S hs).1]

theorem DrawingFacts.jordan {C S : Set Sphere} (hc : Disk.Curve C)
    (hs : S ∈ Disk.components Cᶜ) :
    interior (closure S) = S ∧ frontier (closure S) = C ∧ ∃ z, z ∉ closure S := by
  obtain ⟨T,ht,ne,_⟩ := DrawingFacts.other hc hs
  have dis : ∀ z ∈ T, z ∉ closure S := by
    rw [DrawingFacts.componentClosure hc hs]
    intro z hz
    rintro (h | h)
    · obtain ⟨s,_,rfl⟩ := hs
      obtain ⟨t,_,rfl⟩ := ht
      exact ne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq h).symm)
    exact (DrawingFacts.component ht).1 hz h
  have avoid : closure T ⊆ (interior (closure S))ᶜ :=
    closure_minimal (fun z hz he ↦ dis z hz (interior_subset he)) isOpen_interior.isClosed_compl
  rw [DrawingFacts.componentClosure hc ht] at avoid
  have eq : interior (closure S) = S := by
    apply Set.Subset.antisymm
    · intro z hz
      have h := interior_subset hz
      rw [DrawingFacts.componentClosure hc hs] at h
      exact h.resolve_right fun he ↦ avoid (Or.inr he) hz
    intro z hz
    apply interior_mono (subset_closure (s := S))
    by_contra miss
    have h : z ∈ frontier S := ⟨subset_closure hz, miss⟩
    rw [((Disk.jordanCurvesAndCrosscuts.1 C hc).2 S hs).1] at h
    exact (DrawingFacts.component hs).1 hz h
  obtain ⟨z,hz⟩ := (DrawingFacts.component ht).2.nonempty
  refine ⟨eq, ?_, z, dis z hz⟩
  rw [isClosed_closure.frontier_eq, eq, DrawingFacts.componentClosure hc hs]
  ext x
  exact ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, fun hx ↦
    (DrawingFacts.component hs).1 hx h⟩⟩

theorem DrawingFacts.cap {D : Set Sphere} (disk : ClosedDisk D) :
    IsClosed D ∧ Curve (frontier D) ∧ Polygonal (frontier D) ∧
    interior D ∈ components (frontier D)ᶜ := by
  obtain ⟨C,S,hc,hp,hs,rfl⟩ := disk
  obtain ⟨eq,feq,_⟩ := DrawingFacts.jordan hc hs
  rw [eq,feq]
  exact ⟨isClosed_closure,hc,hp,hs⟩

section

open Set (range)

def transportOfTests_aux_segment (x y : ℂ) := (OnePoint.some : ℂ → Sphere) '' segment ℝ x y

private inductive transportOfTests_aux_flat : Set Sphere → Prop
  | empty : transportOfTests_aux_flat ∅
  | union {S T} : transportOfTests_aux_flat S → transportOfTests_aux_flat T → transportOfTests_aux_flat (S ∪ T)
  | line (x y : ℂ) : transportOfTests_aux_flat (transportOfTests_aux_segment x y)

private theorem transportOfTests_aux_ofPolygonal {S : Set Sphere} (h : Polygonal S) : transportOfTests_aux_flat S := by
  obtain ⟨s,rfl⟩ := h
  induction s using Finset.induction_on with
  | empty => simp; exact .empty
  | insert p t _ ih =>
    change transportOfTests_aux_flat (⋃ q ∈ (↑(insert p t) : Set (ℂ × ℂ)), transportOfTests_aux_segment q.1 q.2)
    rw [Finset.coe_insert,Set.biUnion_insert]
    exact .union (.line p.1 p.2) ih

theorem DrawingFacts.arcOfInterval (f : ℝ → PlaneWall.Sphere)
    {s t : ℝ} (lt : s < t) (hc : ContinuousOn f (Set.Icc s t)) (hi : Set.InjOn f (Set.Icc s t)) :
    Disk.Arc (f '' Set.Icc s t) (f s) (f t) := by
  let e := Equiv.Set.imageOfInjOn f (Set.Icc s t) hi
  have ce : Continuous e := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  refine ⟨(iccHomeoI s t lt).symm.trans ce.homeoOfEquivCompactToT2, ?_, ?_⟩
  · change f ((iccHomeoI s t lt).symm 0).val = _
    simp
  change f ((iccHomeoI s t lt).symm 1).val = _
  simp

theorem DrawingFacts.param {A : Set Sphere} {x y : Sphere} (h : Disk.Arc A x y) :
    ∃ f : ℝ → Sphere, Continuous f ∧ Set.InjOn f (Set.Icc 0 1) ∧
      f 0 = x ∧ f 1 = y ∧ f '' Set.Icc 0 1 = A := by
  obtain ⟨e, rfl, rfl⟩ := h
  let p : _root_.Path (e 0).val (e 1).val :=
    ⟨⟨fun t ↦ (e t).val, continuous_subtype_val.comp e.continuous⟩, rfl, rfl⟩
  refine ⟨p.extend, p.continuous_extend, ?_, p.extend_zero, p.extend_one, ?_⟩
  · intro a ha b hb he
    rw [_root_.Path.extend_apply _ ha, _root_.Path.extend_apply _ hb] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [_root_.Path.extend_apply _ ht]
    exact (e _).property
  intro hz
  obtain ⟨t, eq⟩ := e.surjective ⟨z, hz⟩
  exact ⟨t.val, t.property, (p.extend_apply t.property).trans (congrArg Subtype.val eq)⟩

theorem DrawingFacts.arcMin {A T : Set Sphere} {x y : Sphere} (h : Disk.Arc A x y)
    (sub : T ⊆ A) (conn : IsPreconnected T) (hx : x ∈ T) (hy : y ∈ T) : A ⊆ T := by
  obtain ⟨e, rfl, rfl⟩ := h
  let g := fun t ↦ (e t).val
  have inj : Injective g := Subtype.val_injective.comp e.injective
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have hT : T ⊆ range g := fun z hz ↦
    ⟨e.symm ⟨z, sub hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have pre := (conn.preimage_of_isClosedMap inj hg.isClosedMap hT).ordConnected
  intro z hz
  obtain ⟨t, rfl⟩ : z ∈ range g := ⟨e.symm ⟨z,hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact pre.out (show (0 : unitInterval) ∈ g ⁻¹' T from hx)
    (show (1 : unitInterval) ∈ g ⁻¹' T from hy) (show t ∈ Set.Icc 0 1 from t.property)

theorem transportOfTests_aux_line (u v : ℂ) :
    Continuous (OnePoint.some ∘ AffineMap.lineMap u v : ℝ → Sphere) ∧
      (OnePoint.some ∘ AffineMap.lineMap u v) '' Set.Icc (0 : ℝ) 1 = transportOfTests_aux_segment u v := by
  constructor
  · have hc : Continuous (AffineMap.lineMap u v : ℝ → ℂ) := by
      change Continuous (fun t : ℝ ↦ AffineMap.lineMap u v t)
      simp only [AffineMap.lineMap_apply]
      fun_prop
    exact OnePoint.continuous_coe.comp hc
  rw [transportOfTests_aux_segment, segment_eq_image_lineMap, ← Set.image_comp]

private theorem transportOfTests_aux_segmentClosed (u v : ℂ) : IsClosed (transportOfTests_aux_segment u v) := by
  rw [← (transportOfTests_aux_line u v).2]
  exact (isCompact_Icc.image (transportOfTests_aux_line u v).1).isClosed

theorem transportOfTests_aux_linear {T : Set Sphere} {x y u v : ℂ}
    (h : Disk.Arc T (OnePoint.some x) (OnePoint.some y)) (sub : T ⊆ transportOfTests_aux_segment u v) :
    T = transportOfTests_aux_segment x y := by
  obtain ⟨hx,hy,conn⟩ := DrawingFacts.arc h
  have ne : (x : Sphere) ≠ (y : Sphere) := by
    obtain ⟨f,h,k⟩ := h
    exact fun eq ↦ zero_ne_one (f.injective (Subtype.ext (h.trans (eq.trans k.symm))))
  have uv : u ≠ v := by
    rintro rfl
    simp only [transportOfTests_aux_segment, segment_same, Set.image_singleton] at sub
    exact ne ((Set.mem_singleton_iff.mp (sub hx)).trans (Set.mem_singleton_iff.mp (sub hy)).symm)
  let g : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap u v
  let f (a : unitInterval) := OnePoint.some (g a)
  have pi : Injective (OnePoint.some : ℂ → Sphere) := OnePoint.coe_injective
  have fi : Injective f := pi.comp ((AffineMap.lineMap_injective ℝ uv).comp Subtype.val_injective)
  have fc : Continuous f := (transportOfTests_aux_line u v).1.comp continuous_subtype_val
  have cover : T ⊆ range f := by
    rw [← (transportOfTests_aux_line u v).2] at sub
    intro z hz
    obtain ⟨a,ha,rfl⟩ := sub hz
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨a,ha⟩ := cover hx
  obtain ⟨b,hb⟩ := cover hy
  have ia : a ∈ f ⁻¹' T := show f a ∈ T from ha.symm ▸ hx
  have ib : b ∈ f ⁻¹' T := show f b ∈ T from hb.symm ▸ hy
  have le := (conn.preimage_of_isClosedMap fi fc.isClosedMap cover).ordConnected.uIcc_subset ia ib
  have sub' : transportOfTests_aux_segment x y ⊆ T := by
    have ax : g a = x := pi ha
    have by' : g b = y := pi hb
    rw [transportOfTests_aux_segment, ← ax, ← by', ← image_segment, segment_eq_uIcc, ← Set.image_subtype_val_uIcc a b]
    rintro _ ⟨_,⟨_,⟨c,hc,rfl⟩,rfl⟩,rfl⟩
    exact le hc
  have pre : IsPreconnected (transportOfTests_aux_segment x y) := by
    rw [← (transportOfTests_aux_line x y).2]
    exact isPreconnected_Icc.image _ (transportOfTests_aux_line x y).1.continuousOn
  exact Set.Subset.antisymm (DrawingFacts.arcMin h sub' pre
    ⟨_,left_mem_segment ℝ x y,rfl⟩ ⟨_,right_mem_segment ℝ x y,rfl⟩) sub'

theorem DrawingFacts.times {f : ℝ → Sphere} (hi : Set.InjOn f (Set.Ico 0 2))
    {Z : Set Sphere} (hz : Z.Finite) :
    ∃ (k : ℕ) (l : Fin (k+1) → ℝ), 3 ≤ k ∧ StrictMono l ∧ l 0 = 0 ∧
      l (Fin.last k) = 2 ∧ ∀ i : Fin k, ∀ t ∈ Set.Ioo (l i.castSucc) (l i.succ),
        t ≠ 1 ∧ f t ∉ Z := by
  let M := Set.Ico (0 : ℝ) 2 ∩ f ⁻¹' Z
  have fin : M.Finite := Set.Finite.of_finite_image
    (hz.subset (Set.image_subset_iff.mpr Set.inter_subset_right)) (hi.mono Set.inter_subset_left)
  let A : Finset ℝ := {0,1/2,1,2}
  let S := A ∪ fin.toFinset
  have big : 4 ≤ S.card := calc
    4 = A.card := by norm_num [A,Finset.card_insert_of_notMem]
    _ ≤ S.card := Finset.card_le_card Finset.subset_union_left
  have mem (t) : t ∈ S ↔ t ∈ A ∨ t ∈ M := by simp [S]
  have bound (t) (h : t ∈ S) : t ∈ Set.Icc (0 : ℝ) 2 := by
    rcases (mem t).mp h with h | h
    · simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> norm_num
    exact Set.Ico_subset_Icc_self h.1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
  let e := S.orderIsoOfFin hk
  let l := fun i ↦ (e i).val
  have mono : StrictMono l := fun _ _ h ↦ e.strictMono h
  have hits (t) (h : t ∈ S) : ∃ i, l i = t := ⟨e.symm ⟨t,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have start : l 0 = 0 := by
    obtain ⟨i,hi⟩ := hits 0 ((mem _).mpr (Or.inl (by simp [A])))
    exact le_antisymm ((mono.monotone (Fin.zero_le i)).trans_eq hi) (bound _ (e 0).property).1
  have stop : l (Fin.last k) = 2 := by
    obtain ⟨i,hi⟩ := hits 2 ((mem _).mpr (Or.inl (by simp [A])))
    exact le_antisymm (bound _ (e _).property).2 (hi ▸ mono.monotone (Fin.le_last i))
  refine ⟨k,l,by omega,mono,start,stop,?_⟩
  intro i t ht
  have out : t ∉ S := by
    intro h
    obtain ⟨j,rfl⟩ := hits t h
    have h₁ : i.val < j.val := mono.lt_iff_lt.mp ht.1
    have h₂ : j.val < i.val + 1 := mono.lt_iff_lt.mp ht.2
    omega
  refine ⟨fun he ↦ out ((mem _).mpr (.inl (by simp [he,A]))), fun h ↦ out ((mem _).mpr
    (.inr ⟨⟨?_,?_⟩,h⟩))⟩
  · exact (bound _ (e i.castSucc).property).1.trans ht.1.le
  exact ht.2.trans_le (bound _ (e i.succ).property).2

private theorem transportOfTests_aux_cuts {A : Set Sphere} (h : transportOfTests_aux_flat A)
    (p q : ℂ) : (closure (A \ transportOfTests_aux_segment p q) ∩ transportOfTests_aux_segment p q).Finite := by
  induction h with
  | empty => simp
  | @union S T s t ih jh =>
    rw [Set.union_sdiff_distrib,closure_union,Set.union_inter_distrib_right]
    exact ih.union jh
  | line u v =>
    let L : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap u v
    let f := OnePoint.some ∘ L
    let Y := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' transportOfTests_aux_segment p q
    have c : Continuous f := OnePoint.continuous_coe.comp (by
      change Continuous (fun t : ℝ ↦ AffineMap.lineMap u v t)
      simp only [AffineMap.lineMap_apply_module]
      fun_prop)
    have hc : IsCompact Y := isCompact_Icc.inter_right
      ((transportOfTests_aux_segmentClosed p q).preimage c)
    have eq : transportOfTests_aux_segment u v = f '' Set.Icc 0 1 := by
      rw [transportOfTests_aux_segment,segment_eq_image_lineMap,← Set.image_comp]
    have pre : f ⁻¹' transportOfTests_aux_segment p q = L ⁻¹' segment ℝ p q := by
      ext t
      exact OnePoint.coe_injective.mem_set_image
    have cv : Convex ℝ Y := by
      unfold Y
      rw [pre]
      exact (convex_Icc ..).inter (Convex.affine_preimage L (convex_segment ..))
    by_cases live : Y.Nonempty
    · obtain ⟨a,ha,lo⟩ := hc.exists_isLeast live
      obtain ⟨b,hb,hi⟩ := hc.exists_isGreatest live
      have sub : closure (transportOfTests_aux_segment u v \ transportOfTests_aux_segment p q) ⊆
          f '' Set.Icc 0 a ∪ f '' Set.Icc b 1 := by
        apply closure_minimal _ ((isCompact_Icc.image c).isClosed.union (isCompact_Icc.image c).isClosed)
        rw [eq]
        rintro _ ⟨⟨t,ht,rfl⟩,miss⟩
        rcases le_or_gt t a with h | h
        · exact .inl ⟨t,⟨ht.1,h⟩,rfl⟩
        rcases le_or_gt b t with e | e
        · exact .inr ⟨t,⟨e,ht.2⟩,rfl⟩
        exact (miss ((cv.isPreconnected.ordConnected.out ha hb ⟨h.le,e.le⟩).2)).elim
      apply (Set.finite_singleton (f b) |>.insert (f a)).subset
      intro z hz
      have mem := hz.2
      rcases sub hz.1 with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact .inl (congrArg f (le_antisymm ht.2
          (lo (show t ∈ Y from ⟨⟨ht.1,ht.2.trans ha.1.2⟩,mem⟩))))
      exact .inr (congrArg f (le_antisymm
        (hi (show t ∈ Y from ⟨⟨hb.1.1.trans ht.1,ht.2⟩,mem⟩)) ht.1))
    apply Set.finite_empty.subset
    intro z hz
    have mem := closure_minimal Set.sdiff_subset (transportOfTests_aux_segmentClosed u v) hz.1
    obtain ⟨t,ht,rfl⟩ := eq.subset mem
    exact (live ⟨t,ht,hz.2⟩).elim

private theorem transportOfTests_aux_marks {A : Set Sphere} (h : transportOfTests_aux_flat A) :
    ∃ Z : Set Sphere, Z.Finite ∧ ∀ T : Set Sphere, T ⊆ A → IsConnected T →
      Disjoint T Z → ∃ a b, T ⊆ transportOfTests_aux_segment a b := by
  have aux (B : Set Sphere) (b : transportOfTests_aux_flat B) :
      ∃ Z : Set Sphere, Z.Finite ∧ ∀ T : Set Sphere, T ⊆ A → IsConnected T →
        Disjoint T Z → ∀ z ∈ T ∩ B, ∃ a b, T ⊆ transportOfTests_aux_segment a b := by
    induction b with
    | empty => exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ hz ↦ hz.2.elim⟩
    | @union S U _ _ ih jh =>
      obtain ⟨Z,hz,s⟩ := ih
      obtain ⟨W,hw,u⟩ := jh
      refine ⟨_,hz.union hw,?_⟩
      rintro T sub c dis z ⟨ht,h | h⟩
      · exact s T sub c (dis.mono_right Set.subset_union_left) z ⟨ht,h⟩
      exact u T sub c (dis.mono_right Set.subset_union_right) z ⟨ht,h⟩
    | line p q =>
      refine ⟨_,transportOfTests_aux_cuts h p q,?_⟩
      intro T sub c dis z hz
      refine ⟨p,q,?_⟩
      by_contra miss
      obtain ⟨w,hw,out⟩ := Set.not_subset.mp miss
      have cover : T ⊆ closure (A \ transportOfTests_aux_segment p q) ∪ transportOfTests_aux_segment p q := by
        intro t ht
        by_cases a : t ∈ transportOfTests_aux_segment p q
        · exact .inr a
        exact .inl (subset_closure ⟨sub ht,a⟩)
      obtain ⟨x,hx,bad⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _
        isClosed_closure (transportOfTests_aux_segmentClosed p q) cover
        ⟨w,hw,subset_closure ⟨sub hw,out⟩⟩ ⟨z,hz⟩
      exact Set.disjoint_left.mp dis hx bad
  obtain ⟨Z,hz,all⟩ := aux A h
  refine ⟨Z,hz,fun T sub c dis ↦ ?_⟩
  obtain ⟨z,m⟩ := c.nonempty
  exact all T sub c dis z ⟨m,sub m⟩

private theorem transportOfTests_aux_pieces {A : Set Sphere} (h : transportOfTests_aux_flat A)
    {f : ℝ → Sphere} (hc : Continuous f) (hi : Set.InjOn f (Set.Ico 0 2))
    (he : f '' Set.Icc 0 2 ⊆ A) :
    ∃ (k : ℕ) (l : Fin (k+1) → ℝ), 3 ≤ k ∧ StrictMono l ∧ l 0 = 0 ∧
      l (Fin.last k) = 2 ∧ ∀ i : Fin k, ∃ u w,
        f '' Set.Icc (l i.castSucc) (l i.succ) ⊆ transportOfTests_aux_segment u w := by
  obtain ⟨Z,fin,marks⟩ := transportOfTests_aux_marks h
  obtain ⟨k,l,hk,mono,start,stop,gap⟩ := DrawingFacts.times hi fin
  refine ⟨k,l,hk,mono,start,stop,?_⟩
  intro i
  let T := Set.Ioo (l i.castSucc) (l i.succ)
  have sub : T ⊆ Set.Icc 0 2 := fun _ h ↦
    ⟨(start.symm.le.trans (mono.monotone (Fin.zero_le _))).trans h.1.le,
      h.2.le.trans ((mono.monotone (Fin.le_last _)).trans_eq stop)⟩
  have lt := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have con : IsConnected (f '' T) := (isConnected_Ioo lt).image _ hc.continuousOn
  obtain ⟨u,w,piece⟩ := marks _ ((Set.image_mono sub).trans he) con (by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ hz
    exact (gap i t ht).2 hz)
  refine ⟨u,w,?_⟩
  rw [← closure_Ioo lt.ne]
  exact (image_closure_subset_closure_image hc).trans (closure_minimal piece (transportOfTests_aux_segmentClosed ..))

end

section

open Real PlaneWall

theorem DrawingFacts.loop {A : Set Sphere} (hc : Curve A) {x : Sphere} (hx : x ∈ A) :
    ∃ f : ℝ → Sphere, Continuous f ∧ Set.InjOn f (Set.Ico 0 2) ∧
      f 0 = x ∧ f 2 = x ∧ f '' Set.Icc 0 2 = A := by
  obtain ⟨g⟩ := hc
  let z : Circle := g ⟨x,hx⟩
  let f (t : ℝ) : Sphere := (g.symm (z * Circle.exp (t * π))).val
  refine ⟨f,continuous_subtype_val.comp (g.symm.continuous.comp (by
    exact continuous_const.mul (Circle.exp.continuous.comp (continuous_id.mul_const π)))),?_,?_,?_,?_⟩
  · intro a ha b hb eq
    have h : Circle.exp (a * π) = Circle.exp (b * π) :=
      mul_left_cancel (g.symm.injective (Subtype.ext eq) :
        z * Circle.exp (a * π) = z * Circle.exp (b * π))
    have mem (u) (hu : u ∈ Set.Ico (0 : ℝ) 2) : u * π ∈ Set.Ico 0 (2*π) :=
      ⟨mul_nonneg hu.1 pi_pos.le,mul_lt_mul_of_pos_right hu.2 pi_pos⟩
    exact mul_right_cancel₀ pi_pos.ne' (Circle.exp_injOn_Ico (by simp) (mem _ ha) (mem _ hb) h)
  · simp only [f,zero_mul,Circle.exp_zero,mul_one]
    exact congrArg Subtype.val (g.symm_apply_apply ⟨x,hx⟩)
  · simp only [f,Circle.exp_two_pi,mul_one]
    exact congrArg Subtype.val (g.symm_apply_apply ⟨x,hx⟩)
  apply Set.Subset.antisymm
  · rintro _ ⟨t,_,rfl⟩
    exact (g.symm _).property
  intro y hy
  let w : Circle := g ⟨y,hy⟩
  obtain ⟨t,ht,he⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ (z⁻¹ * w))
  obtain ⟨u,hu,eq⟩ : ∃ u ∈ Set.Icc (0 : ℝ) (2*π), Circle.exp u = z⁻¹ * w := by
    rcases le_or_gt 0 t with h|h
    · exact ⟨t,⟨h,by linarith [ht.2,pi_pos]⟩,he⟩
    exact ⟨t+2*π,⟨by linarith [ht.1,pi_pos],by linarith⟩,(Circle.exp_add_two_pi _).trans he⟩
  refine ⟨u / π,⟨div_nonneg hu.1 pi_pos.le,(div_le_iff₀ pi_pos).mpr hu.2⟩,?_⟩
  unfold f
  rw [div_mul_cancel₀ _ pi_pos.ne',eq,mul_inv_cancel_left]
  exact congrArg Subtype.val (g.symm_apply_apply ⟨y,hy⟩)

private theorem transportOfTests_aux_moreInj {f : ℝ → Sphere} (hi : Set.InjOn f (Set.Ico 0 2))
    (last : f 0 = f 2 ∨ Set.InjOn f (Set.Icc 0 2))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 2) (hb : b ∈ Set.Icc (0 : ℝ) 2)
    (lt : a < b) (eq : f a = f b) : a = 0 ∧ b = 2 := by
  rcases last with h|h
  · have m : a ∈ Set.Ico (0 : ℝ) 2 := ⟨ha.1,lt.trans_le hb.2⟩
    rcases hb.2.eq_or_lt with rfl|e
    · exact ⟨hi m (by simp) (eq.trans h.symm),rfl⟩
    exact (lt.ne (hi m ⟨hb.1,e⟩ eq)).elim
  exact (lt.ne (h ha hb eq)).elim

private theorem transportOfTests_aux_parametrize {A : Set Sphere} {x y : ℂ}
    (shape : if x = y then Curve A ∧ (x : Sphere) ∈ A else Arc A x y) :
    ∃ f : ℝ → Sphere, Continuous f ∧ Set.InjOn f (Set.Ico 0 2) ∧
      f 0 = x ∧ f 2 = y ∧ f '' Set.Icc 0 2 = A ∧
      (f 0 = f 2 ∨ Set.InjOn f (Set.Icc 0 2)) := by
  split at shape
  · rename_i h
    subst y
    obtain ⟨f,c,i,s,t,eq⟩ := DrawingFacts.loop shape.1 shape.2
    exact ⟨_,c,i,s,t,eq,.inl (s.trans t.symm)⟩
  obtain ⟨g,c,i,s,t,eq⟩ := DrawingFacts.param shape
  let f (u : ℝ) := g (u / 2)
  have half (u) (hu : u ∈ Set.Icc (0 : ℝ) 2) : u/2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have inj : Set.InjOn f (Set.Icc 0 2) := by
    intro u hu v hv e
    linarith [i (half _ hu) (half _ hv) e]
  refine ⟨f,c.comp (continuous_id.div_const _),inj.mono Set.Ico_subset_Icc_self,
    by simpa [f] using s,by simpa [f] using t,?_,.inr inj⟩
  rw [← eq]
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,half u hu,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨2*u,⟨by linarith [hu.1],by linarith [hu.2]⟩,by simp [f]⟩

end

section

open PlaneWall

theorem transportOfTests_aux_partition {A D : Set Sphere} {x y : ℂ}
    (shape : if x = y then Curve A ∧ (x : Sphere) ∈ A else Arc A x y)
    (flat : Polygonal D) (sub : A ⊆ D) :
    ∃ P : PolygonalPath, P.w 0 = x ∧ P.w P.n = y ∧
      (if x = y then P.Curve else P.Arc x y) ∧ liftPlane (locus P.parts) = A := by
  obtain ⟨f,c,hi,x₀,y₂,eq,last⟩ := transportOfTests_aux_parametrize shape
  obtain ⟨k,l,hk,mono,start,stop,pieces⟩ :=
    transportOfTests_aux_pieces (transportOfTests_aux_ofPolygonal flat) c hi (eq.subset.trans sub)
  let m (i : ℕ) := l ⟨min i k,by omega⟩
  have val (i) (h : i ≤ k) : m i = l ⟨i,Nat.lt_succ_of_le h⟩ := congrArg l (Fin.ext (min_eq_left h))
  have inc (i j) (lt : i < j) (h : j ≤ k) : m i < m j := by
    rw [val _ (lt.le.trans h), val _ h]
    exact mono lt
  have le (i j) (lt : i ≤ j) (h : j ≤ k) : m i ≤ m j := by
    rcases lt.eq_or_lt with rfl|e
    · rfl
    exact (inc i j e h).le
  have z : m 0 = 0 := (val 0 (Nat.zero_le _)).trans start
  have end' : m k = 2 := (val k le_rfl).trans stop
  have pos (i) (h : i < k) := inc i (i+1) (Nat.lt_succ_self _) h
  have mem (i) (h : i ≤ k) : m i ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨z.symm.le.trans (le _ _ (Nat.zero_le _) h),(le _ _ h le_rfl).trans_eq end'⟩
  have pt (i : ℕ) : ∃ w : ℂ, (w : Sphere) = f (m i) := by
    have bd : m i ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨start.symm.le.trans (mono.monotone (Fin.zero_le _)),(mono.monotone (Fin.le_last _)).trans_eq stop⟩
    have h := sub (eq.subset (Set.mem_image_of_mem f bd))
    obtain ⟨s,rfl⟩ := flat
    obtain ⟨_,_,w,_,e⟩ := Set.mem_iUnion₂.mp h
    exact ⟨w,e⟩
  choose w hw using pt
  let P : PolygonalPath := ⟨k,w⟩
  have start' : w 0 = x := OnePoint.coe_injective ((hw _).trans ((congrArg f z).trans x₀))
  have stop' : w k = y := OnePoint.coe_injective ((hw _).trans ((congrArg f end').trans y₂))
  have inside (i) (h : i < k) : Set.Icc (m i) (m (i+1)) ⊆ Set.Icc (0 : ℝ) 2 :=
    Set.Icc_subset_Icc (mem _ h.le).1 (mem _ h).2
  have inj (i) (h : i < k) : Set.InjOn f (Set.Icc (m i) (m (i+1))) := by
    have neq (a) (ha : a ∈ Set.Icc (m i) (m (i+1))) (b) (hb : b ∈ Set.Icc (m i) (m (i+1)))
        (ab : a < b) : f a ≠ f b := by
      intro e
      obtain ⟨rfl,rfl⟩ := transportOfTests_aux_moreInj hi last (inside i h ha) (inside i h hb) ab e
      by_cases he : i = 0
      · have := inc (i+1) k (by omega) le_rfl
        linarith [hb.2]
      have := inc 0 i (by omega) h.le
      linarith [ha.1]
    intro a ha b hb e
    exact le_antisymm (le_of_not_gt (fun h ↦ neq b hb a ha h e.symm))
      (le_of_not_gt (fun h ↦ neq a ha b hb h e))
  have step (i) (h : i < k) :
      liftPlane (linePart (P.step i)) = f '' Set.Icc (m i) (m (i+1)) := by
    obtain ⟨u,v,piece⟩ := pieces ⟨i,h⟩
    have arc := DrawingFacts.arcOfInterval f (pos i h) c.continuousOn (inj i h)
    rw [← hw,← hw] at arc
    apply Eq.symm
    apply transportOfTests_aux_linear arc (u := u) (v := v)
    rw [val i h.le,val (i+1) h]
    exact piece
  have simple : P.Simple (x = y) := by
    constructor
    · intro i h eq
      have e := (hw i).symm.trans ((congrArg (OnePoint.some : ℂ → Sphere) eq).trans (hw _))
      exact (pos i h).ne (inj i h (Set.left_mem_Icc.mpr (pos i h).le)
        (Set.right_mem_Icc.mpr (pos i h).le) e)
    intro i j ij hj u hu
    change j < k at hj
    have hi' := ij.trans hj
    obtain ⟨s,hs,es⟩ := (step i hi').subset ⟨u,hu.1,rfl⟩
    obtain ⟨t,ht,et⟩ := (step j hj).subset ⟨u,hu.2,rfl⟩
    have st := (hs.2.trans (le (i+1) j ij hj.le)).trans ht.1
    rcases st.eq_or_lt with rfl|lt
    · have e : j = i+1 := by
        by_contra ne
        exact (inc _ _ (by omega : i+1 < j) hj.le).not_ge (ht.1.trans hs.2)
      have e' : m j = s := le_antisymm ht.1 (hs.2.trans_eq (congrArg m e.symm))
      exact .inl ⟨e,OnePoint.coe_injective
        (es.symm.trans ((congrArg f e'.symm).trans (hw _).symm))⟩
    obtain ⟨rfl,rfl⟩ := transportOfTests_aux_moreInj hi last (inside _ hi' hs) (inside _ hj ht) lt (es.trans et.symm)
    have left : i = 0 := by
      by_contra ne
      have := inc 0 i (by omega) hi'.le
      linarith [hs.1]
    have right : j+1 = k := by
      by_contra ne
      have := inc (j+1) k (by omega) le_rfl
      linarith [ht.2]
    exact .inr ⟨OnePoint.coe_injective (x₀.symm.trans (es.trans (et.symm.trans y₂))),
      left,right,(OnePoint.coe_injective (es.symm.trans x₀)).trans start'.symm⟩
  refine ⟨P,start',stop',?_,?_⟩
  · split
    · rename_i e
      exact ⟨hk,stop'.trans (e.symm.trans start'.symm),by simpa [e] using simple⟩
    rename_i ne
    exact ⟨show 1 ≤ k by omega,start',stop',ne,by simpa [ne] using simple⟩
  rw [← eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨s,hs,hu⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hs
    have lt : i < k := Finset.mem_range.mp h
    exact Set.image_mono (inside i lt) ((step i lt).subset ⟨u,hu,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  have ex : ∃ j : ℕ, t ≤ m (j+1) := ⟨k-1,by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),end']; exact ht.2⟩
  let i := Nat.find ex
  have small : i ≤ k-1 := Nat.find_min' ex (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),end']; exact ht.2)
  have lt : i < k := by omega
  have lower : m i ≤ t := by
    by_cases h : i = 0
    · rw [h,z]; exact ht.1
    have prev : ¬t ≤ m (i-1+1) := Nat.find_min ex (by change i-1 < i; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prev
    exact (lt_of_not_ge prev).le
  obtain ⟨u,hu,he⟩ := (step i lt).symm.subset (Set.mem_image_of_mem f
    (show t ∈ Set.Icc (m i) (m (i+1)) from ⟨lower,Nat.find_spec ex⟩))
  exact ⟨u,DrawingFacts.piece lt hu,he⟩

end

theorem transportOfTests_aux_cutLoop {A : Set Sphere} (hc : Curve A) {x y : Sphere} (hx : x ∈ A)
    (hy : y ∈ A) (ne : x ≠ y) :
    ∃ C B, Arc C x y ∧ Arc B y x ∧ C ∪ B = A ∧ C ∩ B ⊆ {x,y} := by
  obtain ⟨f,c,hi,h,k,eq⟩ := DrawingFacts.loop hc hx
  obtain ⟨t,ht,yt⟩ := eq.symm.subset hy
  have pos : 0 < t := lt_of_le_of_ne ht.1 (fun e ↦ ne
    (h.symm.trans ((congrArg f e).trans yt)))
  have lt : t < 2 := lt_of_le_of_ne ht.2 (fun e ↦ ne
    (k.symm.trans ((congrArg f e.symm).trans yt)))
  let C := f '' Set.Icc 0 t
  let B := f '' Set.Icc t 2
  have left := DrawingFacts.arcOfInterval f pos c.continuousOn (hi.mono
    (show Set.Icc 0 t ⊆ Set.Ico (0 : ℝ) 2 from fun _ hu ↦ ⟨hu.1,hu.2.trans_lt lt⟩))
  have avoid (s u) (hs : s ∈ Set.Icc t (2 : ℝ)) (hu : u ∈ Set.Icc t (2 : ℝ))
      (su : s < u) (e : f s = f u) : False := by
    have := (transportOfTests_aux_moreInj hi (.inl (h.trans k.symm)) ⟨pos.le.trans hs.1,hs.2⟩
      ⟨pos.le.trans hu.1,hu.2⟩ su e).1
    exact (pos.trans_le hs.1).ne' this
  have right := DrawingFacts.arcOfInterval f lt c.continuousOn (by
    intro u hu s hs e
    exact le_antisymm (le_of_not_gt fun l ↦ avoid _ _ hs hu l e.symm)
      (le_of_not_gt fun l ↦ avoid _ _ hu hs l e))
  rw [h,yt] at left
  rw [yt,k] at right
  refine ⟨C,B,left,right,?_,?_⟩
  · unfold C B
    rw [← Set.image_union,Set.Icc_union_Icc_eq_Icc pos.le lt.le,eq]
  rintro _ ⟨⟨s,hs,rfl⟩,⟨u,hu,e⟩⟩
  rcases (hs.2.trans hu.1).eq_or_lt with rfl|l
  · exact .inr ((congrArg f (le_antisymm hs.2 hu.1)).trans yt)
  have p := (transportOfTests_aux_moreInj hi (.inl (h.trans k.symm)) ⟨hs.1,hs.2.trans lt.le⟩
    ⟨pos.le.trans hu.1,hu.2⟩ l e.symm).1
  exact .inl ((congrArg f p).trans h)

section

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem annuli_aux_glue {S T : Set X} {A B : Set Y} {f g : X → Y}
    (hs : IsClosed S) (ht : IsClosed T) (cf : ContinuousOn f S) (cg : ContinuousOn g T)
    (bf : BijOn f S A) (bg : BijOn g T B) (eq : EqOn f g (S ∩ T))
    (cover : A ∩ B ⊆ f '' (S ∩ T)) :
    ∃ h, ContinuousOn h (S ∪ T) ∧ BijOn h (S ∪ T) (A ∪ B) ∧ EqOn h f S ∧ EqOn h g T := by
  let h x := if x ∈ S then f x else g x
  have l : EqOn h f S := fun _ hx ↦ ite_eq_left hx
  have r : EqOn h g T := by
    intro x hx
    by_cases s : x ∈ S
    · exact (l s).trans (eq ⟨s,hx⟩)
    exact ite_eq_right s
  refine ⟨h,(cf.congr l).union_of_isClosed (cg.congr r) hs ht,?_,l,r⟩
  have a := bf.congr l.symm
  have b := bg.congr r.symm
  have sep {x y} (hx : x ∈ S) (hy : y ∈ T) (he : h x = h y) : x = y := by
    obtain ⟨z,hz,ez⟩ := cover ⟨a.mapsTo hx, he.symm ▸ b.mapsTo hy⟩
    have e := (l hz.1).trans ez
    exact (a.injOn hx hz.1 e.symm).trans (b.injOn hz.2 hy (e.trans he))
  apply a.union b
  rintro x (hx|hx) y (hy|hy) he
  · exact a.injOn hx hy he
  · exact sep hx hy he
  · exact (sep hy hx he.symm).symm
  exact b.injOn hx hy he

theorem annuli_aux_homeo [T2Space Y] {S : Set X} {T : Set Y} {f : X → Y}
    (hs : IsCompact S) (cf : ContinuousOn f S) (bf : BijOn f S T) :
    ∃ e : S ≃ₜ T, ∀ x, (e x).val = f x.val := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have h : Continuous (bf.equiv f) := cf.domRestrict.subtype_mk _
  exact ⟨h.homeoOfEquivCompactToT2,fun _ ↦ rfl⟩

theorem annuli_aux_total [Nonempty Y] {S : Set X} {T : Set Y} (e : S ≃ₜ T) :
    ∃ f : X → Y, ContinuousOn f S ∧ BijOn f S T ∧ ∀ x : S, f x.val = (e x).val := by
  let f x := if h : x ∈ S then (e ⟨x,h⟩).val else Classical.arbitrary Y
  have eq (x : S) : f x.val = (e x).val := dite_eq_left x.property
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,⟨?_,?_,?_⟩,eq⟩
  · exact (continuous_subtype_val.comp e.continuous).congr (fun x ↦ (eq x).symm)
  · intro x hx
    exact (eq ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
  · intro x hx y hy h
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((eq ⟨x,hx⟩).symm.trans (h.trans (eq ⟨y,hy⟩)))))
  intro y hy
  let x := e.symm ⟨y,hy⟩
  exact ⟨_,x.property,(eq x).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

end

section

open Set

theorem annuli_aux_interval {S : Set Sphere} {x y : Sphere} (arc : Arc S x y) :
    IsClosed S ∧ ∃ f : Sphere → ℝ, ContinuousOn f S ∧ BijOn f S unitInterval ∧
      f x = 0 ∧ f y = 1 := by
  obtain ⟨e,h,k⟩ := arc
  have cp : S = range (fun t ↦ (e t).val) := by
    ext z
    exact ⟨fun hz ↦ ⟨_,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩,
      by rintro ⟨_,rfl⟩; exact (e _).property⟩
  obtain ⟨f,c,b,eq⟩ := annuli_aux_total e.symm
  refine ⟨by rw [cp]; exact (isCompact_range (continuous_subtype_val.comp e.continuous)).isClosed,
    _,c,b,?_,?_⟩
  · rw [← h,eq,e.symm_apply_apply]; rfl
  rw [← k,eq,e.symm_apply_apply]; rfl

end

section

open Real Set

theorem annuli_aux_halves :
    ∃ f g : ℝ → Circle, Continuous f ∧ Continuous g ∧ InjOn f unitInterval ∧
      InjOn g unitInterval ∧ f 0 = g 0 ∧ f 1 = g 1 ∧
      f '' unitInterval ∪ g '' unitInterval = univ ∧
      f '' unitInterval ∩ g '' unitInterval ⊆ {f 0,f 1} := by
  let f (t : ℝ) := Circle.exp (t*π)
  let g (t : ℝ) := Circle.exp (-(t*π))
  have bounds (x : ℝ) (hx : x ∈ unitInterval) : x*π ∈ Icc (0 : ℝ) π :=
    ⟨mul_nonneg hx.1 pi_pos.le,by simpa using mul_le_mul_of_nonneg_right hx.2 pi_pos.le⟩
  have neg (x : ℝ) (hx : x ∈ unitInterval) : -(x*π) ∈ Icc (-π) 0 :=
    ⟨neg_le_neg (bounds _ hx).2,neg_nonpos.mpr (bounds _ hx).1⟩
  refine ⟨f,g,Circle.exp.continuous.comp (by fun_prop : Continuous fun x : ℝ ↦ x*π),
    Circle.exp.continuous.comp (by fun_prop : Continuous fun x : ℝ ↦ -(x*π)),?_,?_,
    by simp [f,g],?_,?_,?_⟩
  · intro x hx y hy eq
    exact mul_right_cancel₀ pi_pos.ne' (Circle.exp_injOn_Icc (by linarith [pi_pos])
      (bounds x hx) (bounds y hy) eq)
  · intro x hx y hy eq
    exact mul_right_cancel₀ pi_pos.ne' (neg_injective (Circle.exp_injOn_Icc
      (by linarith [pi_pos]) (neg x hx) (neg y hy) eq))
  · unfold f g
    rw [← Circle.exp_add_two_pi (-(1*π)),show -(1*π)+2*π = 1*π by ring]
  · apply eq_univ_of_forall
    intro z
    obtain ⟨t,ht,he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
    rcases le_or_gt 0 t with h | h
    · exact .inl ⟨t/π,⟨div_nonneg h pi_pos.le,(div_le_one pi_pos).mpr ht.2⟩,
        by unfold f; rwa [div_mul_cancel₀ _ pi_pos.ne']⟩
    exact .inr ⟨(-t)/π,⟨div_nonneg (by linarith) pi_pos.le,(div_le_one pi_pos).mpr
      (by linarith [ht.1])⟩,by unfold g; rwa [div_mul_cancel₀ _ pi_pos.ne',neg_neg]⟩
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
  rcases (bounds x hx).2.eq_or_lt with eq|lt
  · exact .inr (congrArg Circle.exp (eq.trans (one_mul _).symm))
  have ne := neg y hy
  have h := Circle.exp_injOn_Ico (a := -π) (b := π) (by linarith)
    (show -(y*π) ∈ Ico (-π) π from ⟨ne.1,ne.2.trans_lt pi_pos⟩)
    (show x*π ∈ Ico (-π) π from ⟨(neg_nonpos.mpr pi_pos.le).trans (bounds _ hx).1,lt⟩) e
  exact .inl (congrArg Circle.exp (show x*π = 0*π by linarith [ne.2,(bounds x hx).1]))

end

section

open Set

theorem annuli_aux_regular {D : Set Sphere} (d : ClosedDisk D) :
    closure (interior D) = D := by
  obtain ⟨C,S,hc,_,hs,rfl⟩ := d
  rw [(DrawingFacts.jordan hc hs).1]

theorem annuli_aux_split {D : Set Sphere} (d : ClosedDisk D)
    {x y : Sphere} (hx : x ∈ frontier D) (hy : y ∈ frontier D) (ne : x ≠ y) :
    ∃ A B, Arc A x y ∧ Arc B x y ∧ A ∪ B = frontier D ∧ A ∩ B = {x,y} := by
  obtain ⟨A,B,a,b,eq,meet⟩ := transportOfTests_aux_cutLoop (DrawingFacts.cap d).2.1 hx hy ne
  refine ⟨A,B,a,DrawingFacts.reverse b,eq,Subset.antisymm meet ?_⟩
  have am := DrawingFacts.arc a
  have bm := DrawingFacts.arc b
  exact insert_subset ⟨am.1,bm.2.1⟩ (singleton_subset_iff.mpr ⟨am.2.1,bm.1⟩)

end
end GroupOptimization.DeltaModularIP.Disk
end
