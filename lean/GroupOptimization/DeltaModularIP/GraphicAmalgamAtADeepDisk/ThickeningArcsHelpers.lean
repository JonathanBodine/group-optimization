import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.GluingDisks

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

section

local notation "ιₚ" => ((↑) : Plane → Sphere)
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem thickeningArcs_aux_closed {D : Set Sphere} (hd : PolygonalDisk D) :
    IsClosed D := by
  obtain ⟨_,_,_,_,rfl⟩ := hd
  exact isClosed_closure

private theorem thickeningArcs_aux_front {D : Set Sphere} (hd : PolygonalDisk D) :
    PolygonalCurve (frontier D) := by
  obtain ⟨C,_,hc,_,_,_,he⟩ := gluingDisks_aux_drawing hd
  rw [Set.image_injective.mpr testsAtLinkedBoundary_aux_sphere.injective he]
  exact hc

private theorem thickeningArcs_aux_side {S C H : Set Sphere} (hc : PolygonalCurve C)
    (hs : IsConnected S) (ho : IsOpen S) (hh : IsClosed H)
    (he : H = S ∪ C) (hd : Disjoint S C) :
    PolygonalDisk H ∧ frontier H = C := by
  obtain ⟨p,hp⟩ := hs.nonempty
  have sub : S ⊆ Cᶜ := Set.disjoint_left.mp hd
  have side : Side C S := by
    refine ⟨p,sub hp,Set.Subset.antisymm (hs.isPreconnected.subset_connectedComponentIn hp sub) ?_⟩
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hh.isOpen_compl
    · exact Set.disjoint_left.mpr fun _ h h' ↦ h' (he.symm.subset (Or.inl h))
    · intro z hz
      by_cases h : z ∈ H
      · exact Or.inl ((he.subset h).resolve_right (connectedComponentIn_subset _ _ hz))
      exact Or.inr h
    exact ⟨p,mem_connectedComponentIn (sub hp),hp⟩
  have eq : H = closure S := by
    apply Set.image_injective.mpr testsAtLinkedBoundary_aux_sphere.injective
    rw [he, Set.image_union,Homeomorph.image_closure,Disk.DrawingFacts.componentClosure
      (testsAtLinkedBoundary_aux_curve hc).1 (testsAtLinkedBoundary_aux_side side)]
  have h : PolygonalDisk H := ⟨C,S,hc,side,eq⟩
  refine ⟨h, Set.image_injective.mpr testsAtLinkedBoundary_aux_sphere.injective ?_⟩
  rw [eq,Homeomorph.image_frontier,Homeomorph.image_closure]
  exact (Disk.DrawingFacts.jordan (testsAtLinkedBoundary_aux_curve hc).1
    (testsAtLinkedBoundary_aux_side side)).2.1

theorem thickeningArcs_aux_segments :
    segment ℝ (0 : Plane) e₁ = {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = 0} ∧
    segment ℝ e₁ e₂ = {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = 1} ∧
    segment ℝ e₂ (0 : Plane) = {z | z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1} := by
  refine ⟨?_,?_,?_⟩ <;> ext ⟨x,y⟩ <;> rw [segment_eq_image_lineMap] <;>
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, AffineMap.lineMap_apply_module,
      Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq,
      smul_zero, add_zero, zero_add, mul_one, mul_zero] <;> constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl,rfl⟩
    exact ⟨ht,ht',rfl⟩
  · rintro ⟨h,h',rfl⟩
    exact ⟨x,⟨h,h'⟩,rfl,rfl⟩
  · rintro ⟨t,⟨ht,ht'⟩,rfl,rfl⟩
    exact ⟨by linarith,ht,by ring⟩
  · rintro ⟨h,h',he⟩
    exact ⟨y,⟨h',by linarith⟩,by linarith,rfl⟩
  · rintro ⟨t,⟨ht,ht'⟩,rfl,rfl⟩
    exact ⟨rfl,by linarith,by linarith⟩
  rintro ⟨rfl,h,h'⟩
  exact ⟨1-y,⟨by linarith,by linarith⟩,rfl,by ring⟩

private theorem thickeningArcs_aux_shape (g : Plane ≃ᵃ[ℝ] Plane) :
    PolygonalCurve (straight (g 0) (g e₁) ∪ straight (g e₁) (g e₂) ∪
      straight (g e₂) (g 0)) := by
  let v : Fin 3 → Plane := ![0,e₁,e₂]
  have inj : Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [v,Prod.ext_iff]
  let w : Fin 3 ↪ Plane := ⟨g ∘ v,g.injective.comp inj⟩
  let L (i : Fin 3) := segment ℝ (v i) (v (finRotate 3 i))
  let F := ιₚ ∘ g
  have fi : Injective F := OnePoint.coe_injective.comp g.injective
  have map (i : Fin 3) : straight (w i) (w (finRotate 3 i)) = F '' L i := by
    rw [Set.image_comp]
    change _ = ιₚ '' (g.toAffineMap '' segment ℝ (v i) (v (finRotate 3 i)))
    rw [image_segment]
    rfl
  have e₀ : L 0 = {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = 0} := thickeningArcs_aux_segments.1
  have e₁' : L 1 = {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = 1} := thickeningArcs_aux_segments.2.1
  have e₂' : L 2 = {z | z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1} := thickeningArcs_aux_segments.2.2
  have hit (i j : Fin 3) (ne : i ≠ j) (z : Plane) (h : z ∈ L i) (h' : z ∈ L j) :
      z = v i ∨ z = v (finRotate 3 i) := by
    have r0 : finRotate 3 0 = 1 := rfl
    have r1 : finRotate 3 1 = 2 := rfl
    have r2 : finRotate 3 2 = 0 := rfl
    fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
    all_goals
      norm_num [e₀,e₁',e₂',r0,r1,r2,v,Prod.ext_iff] at h h' ⊢
      first | left; constructor <;> linarith | right; constructor <;> linarith
  refine ⟨3,w,le_rfl,?_,?_⟩
  · ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      exact ⟨2,h⟩
    rintro ⟨i,hi⟩
    fin_cases i
    · exact .inl (.inl hi)
    · exact .inl (.inr hi)
    exact .inr hi
  intro i j ne z h
  dsimp only at h
  rw [map,map, ← Set.image_inter fi] at h
  obtain ⟨z,⟨hi,hj⟩,rfl⟩ := h
  have endpt (k) (h : z = v k ∨ z = v (finRotate 3 k)) :
      F z ∈ ({↑(w k),↑(w (finRotate 3 k))} : Set Sphere) :=
    h.imp (congrArg F) (congrArg F)
  exact ⟨endpt i (hit _ _ ne z hi hj),endpt j (hit _ _ ne.symm z hj hi)⟩

private def thickeningArcs_aux_T : Set Plane :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

private theorem thickeningArcs_aux_triangle (g : Plane ≃ᵃ[ℝ] Plane) :
    let H := (ιₚ ∘ g) '' thickeningArcs_aux_T
    PolygonalDisk H ∧ frontier H =
      straight (g 0) (g e₁) ∪ straight (g e₁) (g e₂) ∪ straight (g e₂) (g 0) := by
  let O : Set Plane := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1}
  let F := ιₚ ∘ g
  have inj : Injective F := OnePoint.coe_injective.comp g.injective
  have cont : Continuous F := OnePoint.continuous_coe.comp (AffineEquiv.toContinuousAffineEquiv g).toHomeomorph.continuous
  have op : IsOpenMap F :=
    OnePoint.isOpenMap_coe.comp (AffineEquiv.toContinuousAffineEquiv g).toHomeomorph.isOpenMap
  have openO : IsOpen O := by
    change IsOpen ({z : Plane | 0 < z.1} ∩ ({z : Plane | 0 < z.2} ∩ {z : Plane | z.1+z.2 < 1}))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have con : Convex ℝ O := by
    rintro x ⟨hx,hy,hz⟩ y ⟨hx',hy',hz'⟩ a b ha hb e
    have pos (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u + b*v := by
      rcases ha.eq_or_lt with rfl | h
      · simp at e
        simp [e,hv]
      exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
    refine ⟨pos _ _ hx hx',pos _ _ hy hy',?_⟩
    change a*x.1+b*y.1+(a*x.2+b*y.2) < 1
    linarith [pos _ _ (sub_pos.mpr hz) (sub_pos.mpr hz')]
  have hc : IsConnected O := ⟨⟨(1/4,1/4),by norm_num [O]⟩,con.isPreconnected⟩
  have closed : IsClosed thickeningArcs_aux_T := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have comp : IsCompact thickeningArcs_aux_T := by
    apply (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).of_isClosed_subset closed
    rintro z ⟨h,j,k⟩
    exact ⟨⟨h,by linarith⟩,j,by linarith⟩
  let C := segment ℝ (0 : Plane) e₁ ∪ segment ℝ e₁ e₂ ∪ segment ℝ e₂ (0 : Plane)
  have coord : thickeningArcs_aux_T = O ∪ C ∧ Disjoint O C := by
    obtain ⟨h,j,k⟩ := thickeningArcs_aux_segments
    unfold C
    rw [h,j,k]
    constructor
    · ext z
      simp only [thickeningArcs_aux_T,O,Set.mem_union,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx,hy,hz⟩
        rcases hx.eq_or_lt with e | ex
        · exact .inr (.inr ⟨e.symm,hy,by linarith⟩)
        rcases hy.eq_or_lt with e | ey
        · exact .inr (.inl (.inl ⟨hx,by linarith,e.symm⟩))
        rcases hz.eq_or_lt with e | ez
        · exact .inr (.inl (.inr ⟨hx,hy,e⟩))
        exact .inl ⟨ex,ey,ez⟩
      rintro (⟨_,_,_⟩ | ((⟨_,_,_⟩ | ⟨_,_,_⟩) | ⟨_,_,_⟩)) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    apply Set.disjoint_left.mpr
    rintro z ⟨hx,hy,hz⟩ ((⟨_,_,_⟩ | ⟨_,_,_⟩) | ⟨_,_,_⟩) <;> linarith
  have map (x y : Plane) : F '' segment ℝ x y = straight (g x) (g y) := by
    rw [Set.image_comp]
    change ιₚ '' (g.toAffineMap '' segment ℝ x y) = _
    rw [image_segment]
    rfl
  apply thickeningArcs_aux_side (thickeningArcs_aux_shape g) (hc.image F cont.continuousOn)
    (op _ openO) (comp.image cont).isClosed
  · change F '' thickeningArcs_aux_T = _
    rw [coord.1,Set.image_union]
    unfold C
    rw [Set.image_union,Set.image_union,map,map,map]
  rw [← map,← map,← map,← Set.image_union,← Set.image_union]
  exact Set.disjoint_image_iff inj |>.mpr coord.2

private theorem thickeningArcs_aux_triCover (g : Plane ≃ᵃ[ℝ] Plane)
    (z : Sphere) (hz : z ∈ (ιₚ ∘ g) '' thickeningArcs_aux_T) :
    ∃ r ∈ segment ℝ (g 0) (g e₂), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      z = ιₚ (AffineMap.lineMap (g e₁) r t) := by
  obtain ⟨⟨x,y⟩,⟨hx,hy,le⟩,rfl⟩ := hz
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x + y ≤ 1 at le
  have mem (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : g (0,u) ∈ segment ℝ (g 0) (g e₂) := by
    change _ ∈ segment ℝ (g.toAffineMap 0) (g.toAffineMap e₂)
    rw [← image_segment,segment_symm,thickeningArcs_aux_segments.2.2]
    exact ⟨(0,u),⟨rfl,hu⟩,rfl⟩
  rcases (show x ≤ 1 by linarith).eq_or_lt with eq | lt
  · have h : y = 0 := by linarith
    exact ⟨_,mem 0 (by simp),0,by simp,by simp [eq,h]⟩
  have pos : 0 < 1-x := by linarith
  have frac : y/(1-x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy pos.le, (div_le_iff₀ pos).mpr (by linarith)⟩
  refine ⟨_,mem _ frac,1-x,⟨pos.le,by linarith⟩,?_⟩
  change ιₚ (g.toAffineMap (x,y)) = ιₚ
    (AffineMap.lineMap (g.toAffineMap e₁) (g.toAffineMap (0,y/(1-x))) (1-x))
  rw [← AffineMap.apply_lineMap]
  apply congrArg (ιₚ ∘ g)
  simp [AffineMap.lineMap_apply_module, mul_div_cancel₀ _ pos.ne']

private theorem thickeningArcs_aux_axis {p q b : Plane} (g : Plane ≃ᵃ[ℝ] Plane)
    (hp : g 0 = p) (hq : g e₁ = q) (hb : g e₂ = b) :
    ∃ H, PolygonalDisk H ∧ straight p q ⊆ H ∧ straight p b ⊆ frontier H ∧
      (q : Sphere) ∈ frontier H ∧ ∀ z ∈ H, ∃ r ∈ segment ℝ p b,
        ∃ t ∈ Set.Icc (0 : ℝ) 1, z = ιₚ (AffineMap.lineMap q r t) := by
  subst p q b
  obtain ⟨hd,he⟩ := thickeningArcs_aux_triangle g
  have sub := (thickeningArcs_aux_closed hd).frontier_subset
  rw [he] at sub
  refine ⟨_,hd,Set.subset_union_left.trans (Set.subset_union_left.trans sub),?_,?_,
    thickeningArcs_aux_triCover g⟩
  · rw [he,straight,segment_symm]
    exact Set.subset_union_right
  rw [he]
  exact .inl (.inl ⟨_,right_mem_segment ℝ _ _,rfl⟩)

private theorem thickeningArcs_aux_tube {q p : Plane} {U : Set Sphere} (hu : IsOpen U)
    (h : straight q p ⊆ U) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ ∀ r ∈ V, straight q r ⊆ U := by
  let f (x : Plane × ℝ) : Sphere := ιₚ (AffineMap.lineMap q x.1 x.2)
  have hc : Continuous f := OnePoint.continuous_coe.comp (by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop)
  have hsub : ({p} : Set Plane) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' U := by
    rintro ⟨w,t⟩ ⟨(he : w = p),ht⟩
    subst w
    change ιₚ (AffineMap.lineMap q p t) ∈ U
    exact h (Set.mem_image_of_mem ιₚ (lineMap_mem_segment ℝ q p ht))
  obtain ⟨V,W,hv,_,hp,hw,sub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (hu.preimage hc) hsub
  refine ⟨V,hv,hp rfl,?_⟩
  intro r hr
  rw [straight,segment_eq_image_lineMap]
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  change f (r,t) ∈ U
  exact @sub (r,t) ⟨hr,hw ht⟩

theorem thickeningArcs_aux_splitSegment {p u v : Plane} (hp : p ∈ segment ℝ u v) :
    segment ℝ u v = segment ℝ p u ∪ segment ℝ p v := by
  have cv := convex_segment u v (𝕜 := ℝ)
  refine Set.Subset.antisymm ?_ (Set.union_subset (cv.segment_subset hp (left_mem_segment ..))
    (cv.segment_subset hp (right_mem_segment ..)))
  intro x hx
  by_cases h : u = x
  · exact .inl (h ▸ right_mem_segment ℝ p u)
  by_cases h' : v = x
  · exact .inr (h' ▸ right_mem_segment ℝ p v)
  rw [segment_eq_image_lineMap] at hp
  rcases openSegment_subset_union u v (Set.image_subset_range _ _ hp)
      (mem_openSegment_of_ne_left_right h h' hx) with e | h₁ | h₂
  · exact .inl (e.symm ▸ left_mem_segment ℝ p u)
  · rw [openSegment_symm] at h₁
    exact .inl (openSegment_subset_segment ℝ _ _ h₁)
  exact .inr (openSegment_subset_segment ℝ _ _ h₂)

private theorem thickeningArcs_aux_common {q u v z : Plane} (ne : z ≠ q)
    (h : z ∈ segment ℝ q u) (h' : z ∈ segment ℝ q v) :
    u ∈ segment ℝ q v ∨ v ∈ segment ℝ q u := by
  rw [segment_eq_image_lineMap] at h h'
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := h'
  have nz (c : ℝ) (w : Plane) (e : AffineMap.lineMap q w c = z) : c ≠ 0 := by
    rintro rfl
    exact ne (by simpa using e.symm)
  have le (c d : ℝ) (w r : Plane) (pos : 0 ≤ c) (hle : c ≤ d)
      (he : AffineMap.lineMap q w c = z) (hf : AffineMap.lineMap q r d = z) :
      r ∈ segment ℝ q w := by
    have dpos : 0 < d := lt_of_le_of_ne (pos.trans hle) (nz d _ hf).symm
    have eq : AffineMap.lineMap q w (c/d) = r := by
      have eq := he.trans hf.symm
      simp only [AffineMap.lineMap_apply_module',add_left_inj] at eq
      rw [AffineMap.lineMap_apply_module',div_eq_inv_mul,mul_smul,eq,
        inv_smul_smul₀ dpos.ne',sub_add_cancel]
    exact eq ▸ lineMap_mem_segment ℝ q w (show c/d ∈ Set.Icc 0 1 from
      ⟨div_nonneg pos dpos.le,(div_le_iff₀ dpos).mpr (by simpa using hle)⟩)
  exact (le_total a b).symm.imp (fun h ↦ le b a v u hb.1 h eb ea)
    (fun h ↦ le a b u v ha.1 h ea eb)

def thickeningArcs_aux_clear (K : Set Sphere) : Prop :=
  IsClosed K ∧ ∀ q p : Plane, (p : Sphere) ∉ K → straight q p ∩ K ⊆ {↑q} →
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ ∀ r ∈ V, straight q r ∩ K ⊆ {↑q}

theorem thickeningArcs_aux_straightClosed (u v : Plane) :
    IsClosed (straight u v) := by
  rw [straight,segment_eq_image_lineMap,← Set.image_comp]
  apply IsCompact.isClosed
  apply isCompact_Icc.image
  apply OnePoint.continuous_coe.comp
  change Continuous (fun t : ℝ ↦ AffineMap.lineMap u v t)
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

theorem thickeningArcs_aux_clearUnion {K L : Set Sphere}
    (hk : thickeningArcs_aux_clear K) (hl : thickeningArcs_aux_clear L) :
    thickeningArcs_aux_clear (K ∪ L) := by
  refine ⟨hk.1.union hl.1,?_⟩
  intro q p hp meet
  obtain ⟨V,hv,pv,sub⟩ := hk.2 q p (fun h ↦ hp (.inl h))
    (fun _ h ↦ meet ⟨h.1,.inl h.2⟩)
  obtain ⟨W,hw,pw,sub'⟩ := hl.2 q p (fun h ↦ hp (.inr h))
    (fun _ h ↦ meet ⟨h.1,.inr h.2⟩)
  refine ⟨V ∩ W,hv.inter hw,⟨pv,pw⟩,?_⟩
  rintro r hr z ⟨hz,h | h⟩
  · exact sub r hr.1 ⟨hz,h⟩
  exact sub' r hr.2 ⟨hz,h⟩

theorem thickeningArcs_aux_clearLine (u v : Plane) :
    thickeningArcs_aux_clear (straight u v) := by
  refine ⟨thickeningArcs_aux_straightClosed u v,?_⟩
  intro q p hp meet
  by_cases mem : q ∈ segment ℝ u v
  · have ray (r : Plane) (hr : straight q r ⊆ straight u v) :
        ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ ∀ w ∈ V, straight q w ∩ straight q r ⊆ {↑q} := by
      by_cases eq : q = r
      · subst r
        exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ ↦ by
          exact Set.inter_subset_right.trans (show straight q q ⊆ {↑q} by simp [straight])⟩
      have h : straight q p ⊆ ({↑r} : Set Sphere)ᶜ := by
        rintro z hz (e : z = _)
        subst z
        exact Ne.symm eq (OnePoint.coe_injective
          (Set.mem_singleton_iff.mp (meet ⟨hz,hr ⟨_,right_mem_segment ℝ _ _,rfl⟩⟩)))
      obtain ⟨V,hv,pv,sub⟩ := thickeningArcs_aux_tube isClosed_singleton.isOpen_compl h
      refine ⟨V ∩ ιₚ ⁻¹' (straight u v)ᶜ,
        hv.inter (((thickeningArcs_aux_straightClosed u v).isOpen_compl).preimage
          OnePoint.continuous_coe),⟨pv,hp⟩,?_⟩
      rintro w hw _ ⟨⟨z,hz,rfl⟩,hz'⟩
      by_cases e : z = q
      · exact congrArg ιₚ e
      rcases thickeningArcs_aux_common e hz (OnePoint.coe_injective.mem_set_image.mp hz') with h | h
      · exact (hw.2 (hr ⟨_,h,rfl⟩)).elim
      exact (sub _ hw.1 ⟨_,h,rfl⟩ rfl).elim
    have eq : straight u v = straight q u ∪ straight q v := by
      rw [straight,thickeningArcs_aux_splitSegment mem,Set.image_union]
      rfl
    obtain ⟨V,hv,pv,sv⟩ := ray u (Set.subset_union_left.trans eq.symm.subset)
    obtain ⟨W,hw,pw,sw⟩ := ray v (Set.subset_union_right.trans eq.symm.subset)
    refine ⟨V ∩ W,hv.inter hw,⟨pv,pw⟩,?_⟩
    rw [eq]
    rintro r hr _ ⟨hz,h | h⟩
    · exact sv _ hr.1 ⟨hz,h⟩
    exact sw _ hr.2 ⟨hz,h⟩
  have dis : straight q p ⊆ (straight u v)ᶜ := by
    intro z hz h
    rw [Set.mem_singleton_iff.mp (meet ⟨hz,h⟩)] at h
    exact mem (OnePoint.coe_injective.mem_set_image.mp h)
  obtain ⟨V,hv,pv,sub⟩ := thickeningArcs_aux_tube
    (thickeningArcs_aux_straightClosed u v).isOpen_compl dis
  exact ⟨V,hv,pv,fun r hr _ h ↦ (sub r hr h.1 h.2).elim⟩

theorem thickeningArcs_aux_normalize {p q : Plane} (ne : q ≠ p) :
    ∃ g : Plane ≃ᵃ[ℝ] Plane, g p = 0 ∧ g q = e₁ := by
  let a := (q-p).1
  let b := (q-p).2
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z ↦ (a*z.1-b*z.2,b*z.1+a*z.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  have nz : a^2+b^2 ≠ 0 := by
    intro eq
    exact ne (sub_eq_zero.mp (Prod.ext
      (show a = 0 by nlinarith [sq_nonneg b]) (show b = 0 by nlinarith [sq_nonneg a])))
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨x,y⟩ h
    have h₁ : a*x-b*y = 0 := congrArg Prod.fst h
    have h₂ : b*x+a*y = 0 := congrArg Prod.snd h
    apply Prod.ext
    · exact (mul_eq_zero.mp (show (a^2+b^2)*x = 0 by linear_combination a*h₁ + b*h₂)).resolve_left nz
    exact (mul_eq_zero.mp (show (a^2+b^2)*y = 0 by linear_combination a*h₂ - b*h₁)).resolve_left nz
  let e := LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let g := AffineEquiv.ofLinearEquiv e (0 : Plane) p
  refine ⟨g.symm,g.symm_apply_eq.mpr ?_,g.symm_apply_eq.mpr ?_⟩
  · simp [g]
  have h : e e₁ = q-p := by
    change (a*1-b*0,b*1+a*0) = _
    simp [a,b,Prod.ext_iff]
  simp [g,h]

private theorem thickeningArcs_aux_frame (g : Plane ≃ᵃ[ℝ] Plane)
    {p q b : Plane} (hp : g p = 0) (hq : g q = e₁) (hb : (g b).2 ≠ 0) :
    ∃ f : Plane ≃ᵃ[ℝ] Plane, f 0 = p ∧ f e₁ = q ∧ f e₂ = b := by
  let a := (g b).1
  let c := (g b).2
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z ↦ (z.1+a*z.2,c*z.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨x,y⟩ h
    have h₁ : x+a*y = 0 := congrArg Prod.fst h
    have h₂ : c*y = 0 := congrArg Prod.snd h
    have hy := (mul_eq_zero.mp h₂).resolve_left hb
    simp [hy] at h₁
    simp [h₁,hy,Prod.ext_iff]
  let e := LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨e.toAffineEquiv.trans g.symm,g.symm_apply_eq.mpr ?_,g.symm_apply_eq.mpr ?_,
    g.symm_apply_eq.mpr ?_⟩
  · change e 0 = g p
    rw [hp,map_zero]
  · change (1+a*0,c*0) = g q
    simp [hq]
  change (0+a*1,c*1) = g b
  simp [a,c]

private theorem thickeningArcs_aux_directions {p u v : Plane} (hu : u ≠ p) (hv : v ≠ p)
    (ne : u ≠ v) (h : p ∈ segment ℝ u v ∨ straight p u ∩ straight p v ⊆ {↑p}) :
    let L := Complex.equivRealProdCLM.symm
    PlaneWall.direction (L p) (L u) ≠ PlaneWall.direction (L p) (L v) := by
  let L := Complex.equivRealProdCLM.symm
  have map (x y : Plane) : L '' segment ℝ x y = segment ℝ (L x) (L y) :=
    image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap x y
  have diff (Ξ : PlaneWall.PolygonalSet) (ends : PlaneWall.CommonEnds Ξ)
      (nz : ∀ s ∈ Ξ, s.1 ≠ s.2) (s t : PlaneWall.Segment)
      (hs : (s,L u) ∈ PlaneWall.radiusEnds Ξ (L p))
      (ht : (t,L v) ∈ PlaneWall.radiusEnds Ξ (L p)) :
      PlaneWall.direction (L p) (L u) ≠ PlaneWall.direction (L p) (L v) := by
    obtain ⟨r,pos,rad⟩ := planeLocalStructure.1 Ξ (L p) ends nz
    exact fun e ↦ ne (L.injective (congrArg Prod.snd ((rad r ⟨pos,le_rfl⟩).1.1 hs ht e)))
  rcases h with h | h
  · let s := (L u,L v)
    have hp : L p ∈ PlaneWall.linePart s := (map u v).subset (Set.mem_image_of_mem _ h)
    exact diff {s} (by intro i hi j hj he; simp only [Finset.mem_singleton] at hi hj
                       exact (he (hi.trans hj.symm)).elim)
      (by intro i hi; rw [Finset.mem_singleton.mp hi]; exact L.injective.ne ne)
      s s ⟨by simp,hp,.inl rfl,L.injective.ne hu⟩ ⟨by simp,hp,.inr rfl,L.injective.ne hv⟩
  let s := (L p,L u)
  let t := (L p,L v)
  have meet : PlaneWall.linePart s ∩ PlaneWall.linePart t = {L p} := by
    apply Set.Subset.antisymm
    · change segment ℝ (L p) (L u) ∩ segment ℝ (L p) (L v) ⊆ _
      rw [← map,← map,← Set.image_inter L.injective]
      rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
      exact congrArg L (OnePoint.coe_injective (Set.mem_singleton_iff.mp
        (h ⟨⟨z,hz,rfl⟩,⟨z,hz',rfl⟩⟩)))
    exact Set.singleton_subset_iff.mpr ⟨left_mem_segment ..,left_mem_segment ..⟩
  have common : PlaneWall.CommonEnds {s,t} := by
    intro i hi j hj ij
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> try exact (ij rfl).elim
    · exact .inr ⟨L p,⟨.inl rfl,.inl rfl⟩,meet⟩
    exact .inr ⟨L p,⟨.inl rfl,.inl rfl⟩,(Set.inter_comm _ _).trans meet⟩
  have nontriv : ∀ i ∈ ({s,t} : Finset PlaneWall.Segment), i.1 ≠ i.2 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact L.injective.ne hu.symm
    exact L.injective.ne hv.symm
  exact diff _ common nontriv s t
    ⟨by simp,left_mem_segment ..,.inr rfl,L.injective.ne hu⟩
    ⟨by simp,left_mem_segment ..,.inr rfl,L.injective.ne hv⟩

private theorem thickeningArcs_aux_negative {p q r : Plane} (g : Plane ≃ᵃ[ℝ] Plane)
    (hp : g p = 0) (hq : g q = e₁) (hr : (g r).2 = 0) (lt : (g r).1 < 0) :
    let L := Complex.equivRealProdCLM.symm
    PlaneWall.direction (L p) (L r) = PlaneWall.direction (L p) (L (p - (q-p))) := by
  let L := Complex.equivRealProdCLM.symm
  let a := -(g r).1
  have pos : 0 < a := neg_pos.mpr lt
  have eq : r = AffineMap.lineMap p q (-a) := by
    apply g.injective
    rw [AffineEquiv.apply_lineMap,hp,hq,AffineMap.lineMap_apply_module']
    simp [a,Prod.ext_iff,hr]
  have he : L r - L p = a • (L (p - (q-p)) - L p) := by
    conv => lhs; lhs; rw [eq,AffineMap.lineMap_apply_module']
    simp [map_add,map_sub,map_smul,neg_smul]
    ring
  change PlaneWall.direction (L p) (L r) = _
  unfold PlaneWall.direction
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos pos,Complex.real_smul,
    Complex.ofReal_mul,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr pos.ne')]

private theorem thickeningArcs_aux_branches {C : Set Sphere} {v : Fin n ↪ Plane}
    (h : Traces v C) {p : Plane} (mem : (p : Sphere) ∈ C) :
    ∃ u ∈ range v, ∃ w ∈ range v, u ≠ p ∧ w ≠ p ∧ u ≠ w ∧ straight p u ⊆ C ∧
      straight p w ⊆ C ∧ (p ∈ segment ℝ u w ∨ straight p u ∩ straight p w ⊆ {↑p}) := by
  obtain ⟨hn,eq,meet⟩ := h
  have idx (i : Fin n) : i ≠ finRotate n i ∧ i ≠ finRotate n (finRotate n i) := by
    cases n with
    | zero => omega
    | succ n =>
      have r (j : Fin (n+1)) : (finRotate _ j).val = j.val + 1 ∨
          (j.val = n ∧ (finRotate _ j).val = 0) := by
        rw [coe_finRotate]
        split
        · next e => exact Or.inr ⟨congrArg Fin.val e,rfl⟩
        exact Or.inl rfl
      have := r i
      have := r (finRotate _ i)
      omega
  have sub (i) : straight (v i) (v (finRotate n i)) ⊆ C := by
    rw [eq]
    exact fun _ hz ↦ Set.mem_iUnion.mpr ⟨i,hz⟩
  by_cases hv : p ∈ range v
  · obtain ⟨j,rfl⟩ := hv
    obtain ⟨i,rfl⟩ := (finRotate n).surjective j
    let j := finRotate n i
    have sym : straight (v j) (v i) = straight (v i) (v j) := by
      unfold straight
      rw [segment_symm]
    refine ⟨v i,Set.mem_range_self _,v (finRotate n j),Set.mem_range_self _,
      v.injective.ne (idx i).1,v.injective.ne (idx j).1.symm,v.injective.ne (idx i).2,
      sym.subset.trans (sub i),sub j,Or.inr ?_⟩
    rw [sym]
    intro z hz
    have both := meet i j (idx i).1 hz
    rcases both.1 with rfl | e
    · rcases both.2 with e | e
      · exact e
      exact ((idx i).2 (v.injective (OnePoint.coe_injective (Set.mem_singleton_iff.mp e)))).elim
    exact e
  rw [eq] at mem
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
  have hp := OnePoint.coe_injective.mem_set_image.mp hi
  have parts : straight (v i) (v (finRotate n i)) =
      straight p (v i) ∪ straight p (v (finRotate n i)) := by
    rw [straight,thickeningArcs_aux_splitSegment hp,Set.image_union]
    rfl
  have miss (j) : v j ≠ p := fun e ↦ hv ⟨j,e⟩
  exact ⟨_,Set.mem_range_self i,_,Set.mem_range_self (finRotate n i),miss _,miss _,
    v.injective.ne (idx i).1,Set.subset_union_left.trans (parts.symm.subset.trans (sub i)),
    Set.subset_union_right.trans (parts.symm.subset.trans (sub i)),Or.inl hp⟩

private theorem thickeningArcs_aux_incident {C : Set Sphere} {v : Fin n ↪ Plane}
    (h : Traces v C) {p q : Plane} (meet : straight q p ∩ C ⊆ {↑p}) :
    ∃ V : Set Sphere, IsOpen V ∧ straight q p ⊆ V ∧ ∀ z ∈ V ∩ C,
      ∃ u ∈ range v, straight p u ⊆ C ∧ z ∈ straight p u := by
  let L (i : Fin n) := straight (v i) (v (finRotate n i))
  let far := ⋃ i : {i // (p : Sphere) ∉ L i}, L i.val
  have cf : IsClosed far := isClosed_iUnion_of_finite (fun _ ↦ thickeningArcs_aux_straightClosed ..)
  have sub (i) : L i ⊆ C := (Set.subset_iUnion L i).trans h.2.1.symm.subset
  refine ⟨farᶜ,cf.isOpen_compl,?_,?_⟩
  · intro z hz hf
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact i.property ((Set.mem_singleton_iff.mp (meet ⟨hz,sub _ hi⟩)) ▸ hi)
  rintro z ⟨hz,mem⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h.2.1.subset mem)
  have hp : (p : Sphere) ∈ L i := by
    by_contra ne
    exact hz (Set.mem_iUnion.mpr ⟨⟨i,ne⟩,hi⟩)
  have eq : L i = straight p (v i) ∪ straight p (v (finRotate n i)) := by
    unfold L straight
    rw [thickeningArcs_aux_splitSegment (OnePoint.coe_injective.mem_set_image.mp hp),
      Set.image_union]
  rcases eq.subset hi with a | b
  · exact ⟨_,Set.mem_range_self i,Set.subset_union_left.trans (eq.symm.subset.trans (sub i)),a⟩
  exact ⟨_,Set.mem_range_self _,Set.subset_union_right.trans (eq.symm.subset.trans (sub i)),b⟩

theorem thickeningArcs_aux_left {p q u : Plane} {C : Set Sphere}
    (g : Plane ≃ᵃ[ℝ] Plane) (hp : g p = 0) (hq : g q = e₁)
    (meet : straight q p ∩ C ⊆ {↑p}) (sub : straight p u ⊆ C)
    (hu : (g u).2 = 0) (ne : u ≠ p) : (g u).1 < 0 := by
  have reflectSeg (x y z : Plane) (h : g z ∈ segment ℝ (g x) (g y)) : z ∈ segment ℝ x y := by
    change g z ∈ segment ℝ (g.toAffineMap x) (g.toAffineMap y) at h
    rw [← image_segment] at h
    exact g.injective.mem_set_image.mp h
  have miss (z : Plane) (h : z ∈ segment ℝ q p) (h' : z ∈ segment ℝ p u) : z = p :=
    OnePoint.coe_injective (Set.mem_singleton_iff.mp (meet
      ⟨⟨_,h,rfl⟩,sub ⟨_,h',rfl⟩⟩))
  by_contra! pos
  rcases le_total (g u).1 1 with le | ge
  · refine ne (miss u (reflectSeg _ _ _ ?_) (right_mem_segment ..))
    rw [hq,hp,segment_symm,thickeningArcs_aux_segments.1]
    exact ⟨pos,le,hu⟩
  have he : q = p := by
    apply miss q (left_mem_segment ..)
    apply reflectSeg
    rw [hp,hq,segment_eq_image_lineMap]
    have nz : (g u).1 ≠ 0 := by linarith
    refine ⟨(g u).1⁻¹,⟨by positivity,inv_le_one_of_one_le₀ ge⟩,?_⟩
    simp [AffineMap.lineMap_apply_module,Prod.ext_iff,hu,nz]
  rw [he,hp] at hq
  norm_num [Prod.ext_iff] at hq

private theorem thickeningArcs_aux_support {p q : Plane} {C : Set Sphere}
    {v : Fin n ↪ Plane} (tr : Traces v C) (g : Plane ≃ᵃ[ℝ] Plane) (hp : g p = 0)
    (hq : g q = e₁) (mem : (p : Sphere) ∈ C) (meet : straight q p ∩ C ⊆ {↑p}) :
    ∃ (w : Plane) (d m : ℝ), straight p w ⊆ C ∧ 0 < d*(g w).2 ∧
      (g w).1 = m * (d*(g w).2) ∧
      ∀ u ∈ range v, straight p u ⊆ C → 0 ≤ d*(g u).2 → (g u).1 ≤ m * (d*(g u).2) := by
  obtain ⟨a,ha,b,hb,ap,bp,ab,sa,sb,h⟩ := thickeningArcs_aux_branches tr mem
  have existsY : ∃ r ∈ range v, straight p r ⊆ C ∧ (g r).2 ≠ 0 := by
    by_cases ea : (g a).2 = 0
    · by_cases eb : (g b).2 = 0
      · have la := thickeningArcs_aux_left g hp hq meet sa ea ap
        have lb := thickeningArcs_aux_left g hp hq meet sb eb bp
        exact (thickeningArcs_aux_directions ap bp ab h
          ((thickeningArcs_aux_negative g hp hq ea la).trans
            (thickeningArcs_aux_negative g hp hq eb lb).symm)).elim
      exact ⟨b,hb,sb,eb⟩
    exact ⟨a,ha,sa,ea⟩
  obtain ⟨r,hr,sr,yr⟩ := existsY
  let d := (g r).2
  let S := {u ∈ range v | straight p u ⊆ C ∧ 0 < d*(g u).2}
  have fin : S.Finite := (Set.finite_range v).subset (fun _ h ↦ h.1)
  have live : fin.toFinset.Nonempty := ⟨r,fin.mem_toFinset.mpr
    ⟨hr,sr,mul_self_pos.mpr yr⟩⟩
  let score := fun u ↦ (g u).1 / (d*(g u).2)
  obtain ⟨w,hw,max⟩ := fin.toFinset.exists_max_image score live
  obtain ⟨_,sw,yw⟩ := fin.mem_toFinset.mp hw
  refine ⟨w,d,score w,sw,yw,(div_mul_cancel₀ _ yw.ne').symm,?_⟩
  intro u hu su pos
  rcases pos.eq_or_lt with eq | lt
  · rw [← eq,mul_zero]
    by_cases ne : u = p
    · simp [ne,hp]
    exact (thickeningArcs_aux_left g hp hq meet su
      ((mul_eq_zero.mp eq.symm).resolve_left yr) ne).le
  exact (div_le_iff₀ lt).mp (max u (fin.mem_toFinset.mpr ⟨hu,su,lt⟩))

private theorem thickeningArcs_aux_scale {p u z : Plane} (g : Plane ≃ᵃ[ℝ] Plane) (hp : g p = 0)
    (h : z ∈ segment ℝ p u) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, (g z).1 = a*(g u).1 ∧ (g z).2 = a*(g u).2 := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,by rw [AffineEquiv.apply_lineMap]; simp [AffineMap.lineMap_apply_module,hp],
    by rw [AffineEquiv.apply_lineMap]; simp [AffineMap.lineMap_apply_module,hp]⟩

private theorem thickeningArcs_aux_wedge {p q : Plane} {C : Set Sphere}
    (curve : PolygonalCurve C) (g : Plane ≃ᵃ[ℝ] Plane) (hp : g p = 0)
    (hq : g q = e₁) (mem : (p : Sphere) ∈ C) (meet : straight q p ∩ C ⊆ {↑p}) :
    ∃ w : Plane, straight p w ⊆ C ∧ (g w).2 ≠ 0 ∧
      ∃ V : Set Sphere, IsOpen V ∧ straight q p ⊆ V ∧
      ∀ r ∈ segment ℝ p w, straight q r ⊆ V →
        ∀ t ∈ Set.Ico (0 : ℝ) 1, ιₚ (AffineMap.lineMap q r t) ∉ C := by
  obtain ⟨_,v,tr⟩ := curve
  obtain ⟨w,d,m,sw,yw,xw,support⟩ := thickeningArcs_aux_support tr g hp hq mem meet
  obtain ⟨V,hv,sv,hit⟩ := thickeningArcs_aux_incident tr meet
  refine ⟨w,sw,right_ne_zero_of_mul yw.ne',V,hv,sv,?_⟩
  intro r hr hv' t ht he
  let z := AffineMap.lineMap q r t
  obtain ⟨u,hu,su,zu⟩ := hit (ιₚ z)
    ⟨hv' ⟨_,lineMap_mem_segment ℝ _ _ (Set.Ico_subset_Icc_self ht),rfl⟩,he⟩
  obtain ⟨a,ha,xa,ya⟩ := thickeningArcs_aux_scale g hp hr
  obtain ⟨b,hb,xb,yb⟩ := thickeningArcs_aux_scale g hp (OnePoint.coe_injective.mem_set_image.mp zu)
  have xr : (g r).1 = m * (d * (g r).2) := by rw [xa,ya,xw]; ring
  have yr : 0 ≤ d*(g r).2 := by
    rw [ya,mul_left_comm]
    exact mul_nonneg ha.1 yw.le
  have xz : (g z).1 = 1-t + t*(g r).1 := by
    unfold z
    rw [AffineEquiv.apply_lineMap,hq]
    simp [AffineMap.lineMap_apply_module]
  have yz : (g z).2 = t*(g r).2 := by
    unfold z
    rw [AffineEquiv.apply_lineMap,hq]
    simp [AffineMap.lineMap_apply_module]
  have gt : m*(d*(g z).2) < (g z).1 := by
    rw [xz,yz,xr]
    linarith only [ht.2]
  rw [xb,yb,mul_left_comm d b,mul_left_comm m b] at gt
  have bpos : 0 < b := by
    refine lt_of_le_of_ne hb.1 ?_
    intro h
    rw [← h] at gt
    simp at gt
  have nonneg : 0 ≤ d*(g u).2 := by
    apply nonneg_of_mul_nonneg_right _ bpos
    rw [mul_left_comm,← yb,yz,mul_left_comm]
    exact mul_nonneg ht.1 yr
  exact gt.not_ge (mul_le_mul_of_nonneg_left (support u hu su nonneg) bpos.le)

private theorem thickeningArcs_aux_small {p w : Plane} {V : Set Plane}
    (hv : IsOpen V) (mem : p ∈ V) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, segment ℝ p (AffineMap.lineMap p w a) ⊆ V := by
  have cont : Continuous (AffineMap.lineMap p w : ℝ → Plane) := by
    change Continuous (fun t : ℝ ↦ AffineMap.lineMap p w t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp (hv.preimage cont) 0 (by
    rw [Set.mem_preimage,AffineMap.lineMap_apply_zero]
    exact mem)
  obtain ⟨a,ha,lt⟩ := exists_between (lt_min pos zero_lt_one)
  refine ⟨a,⟨ha,lt.trans_le (min_le_right ..)⟩,?_⟩
  have eq : segment ℝ p (AffineMap.lineMap p w a) =
      AffineMap.lineMap p w '' Set.Icc (0 : ℝ) a := by
    rw [← segment_eq_Icc ha.le,image_segment,AffineMap.lineMap_apply_zero]
  rw [eq]
  rintro _ ⟨b,hb,rfl⟩
  exact sub (show b ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hb.1]
    exact hb.2.trans_lt (lt.trans_le (min_le_left ..)))

private theorem thickeningArcs_aux_start {p q : Plane} (ne : p ≠ q)
    {D : Set Sphere} (hp : (p : Sphere) ∈ D) (meet : straight q p ∩ D ⊆ {↑p}) :
    (p : Sphere) ∈ frontier D := by
  refine ⟨subset_closure hp,?_⟩
  intro hi
  obtain ⟨a,ha,h⟩ := thickeningArcs_aux_small (w := q)
    (isOpen_interior.preimage OnePoint.continuous_coe)
    (show p ∈ ιₚ ⁻¹' interior D from hi)
  have hz : ιₚ (AffineMap.lineMap p q a) ∈ D := interior_subset (h (right_mem_segment ..))
  have hs : ιₚ (AffineMap.lineMap p q a) ∈ straight q p := by
    rw [straight,segment_symm]
    exact ⟨_,lineMap_mem_segment ℝ _ _ (Set.Ioo_subset_Icc_self ha),rfl⟩
  exact ha.1.ne' (AffineMap.lineMap_injective ℝ ne
    ((OnePoint.coe_injective (Set.mem_singleton_iff.mp (meet ⟨hs,hz⟩))).trans
      (AffineMap.lineMap_apply_zero _ _).symm))

private theorem thickeningArcs_aux_avoid {q r : Plane} {D : Set Sphere} (hd : IsClosed D)
    (hq : (q : Sphere) ∉ D)
    (avoid : ∀ t ∈ Set.Ico (0 : ℝ) 1, ιₚ (AffineMap.lineMap q r t) ∉ frontier D) :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, ιₚ (AffineMap.lineMap q r t) ∉ D := by
  let f (t : ℝ) := ιₚ (AffineMap.lineMap q r t)
  have cont : Continuous f := OnePoint.continuous_coe.comp (by
    change Continuous (fun t : ℝ ↦ AffineMap.lineMap q r t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop)
  have sub : f '' Set.Ico 0 1 ⊆ Dᶜ := by
    apply (isPreconnected_Ico.image f cont.continuousOn).subset_left_of_subset_union
      hd.isOpen_compl isOpen_interior
    · exact Set.disjoint_left.mpr fun _ h h' ↦ h (interior_subset h')
    · rintro _ ⟨t,ht,rfl⟩
      by_cases h : f t ∈ D
      · exact .inr (by_contra fun he ↦ avoid t ht ⟨subset_closure h,he⟩)
      exact .inl h
    exact ⟨_,Set.mem_image_of_mem f (show 0 ∈ Set.Ico (0 : ℝ) 1 by simp),by simpa [f]⟩
  exact fun _ ht ↦ sub (Set.mem_image_of_mem f ht)

private theorem thickeningArcs_aux_arc {p b : Plane} (ne : p ≠ b) :
    PolygonalArc (straight p b) p b := by
  let v : Fin 2 ↪ Plane := ⟨![p,b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne]⟩
  refine ⟨1,v,le_rfl,rfl,rfl,?_,fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
  ext x
  rw [Set.mem_iUnion]
  constructor
  · exact fun h ↦ ⟨0,h⟩
  rintro ⟨i,hi⟩
  fin_cases i
  exact hi

def thickeningArcs_aux_extend (S : Set Sphere) (p q : Sphere) : Prop :=
  ∀ D K U : Set Sphere, PolygonalDisk D → thickeningArcs_aux_clear K → IsOpen U → S ⊆ U →
    p ∈ D → S ∩ D ⊆ {p} → p ∉ K → S ∩ K ⊆ {q} → D ∩ K ⊆ frontier D →
    ∃ H, PolygonalDisk H ∧ D ∪ S ⊆ H ∧ H ⊆ D ∪ U ∧ H ∩ K ⊆ D ∩ K ∪ {q} ∧
      H ∩ K ⊆ frontier H

private theorem thickeningArcs_aux_line {p q : Plane} (ne : p ≠ q) :
    thickeningArcs_aux_extend (straight p q) ↑p ↑q := by
  intro D K U hd hk hu su pd sd pk sk old
  rw [show straight p q = straight q p by unfold straight; rw [segment_symm]] at su sd sk
  have closed := thickeningArcs_aux_closed hd
  have out : (q : Sphere) ∉ D := fun h ↦ ne.symm (OnePoint.coe_injective
    (Set.mem_singleton_iff.mp (sd ⟨⟨_,left_mem_segment ..,rfl⟩,h⟩)))
  obtain ⟨g,hp,hq⟩ := thickeningArcs_aux_normalize ne.symm
  obtain ⟨w,sw,yw,V,hv,sv,avoid⟩ := thickeningArcs_aux_wedge
    (thickeningArcs_aux_front hd) g hp hq (thickeningArcs_aux_start ne pd sd)
    (fun _ h ↦ sd ⟨h.1,closed.frontier_subset h.2⟩)
  obtain ⟨W,hw,pw,sub⟩ := thickeningArcs_aux_tube (hu.inter hv) (Set.subset_inter su sv)
  obtain ⟨X,hx,px,free⟩ := hk.2 q p pk sk
  obtain ⟨a,ha,small⟩ := thickeningArcs_aux_small (w := w) (hw.inter hx)
    (show p ∈ W ∩ X from ⟨pw,px⟩)
  let b := AffineMap.lineMap p w a
  have by' : (g b).2 ≠ 0 := by
    unfold b
    rw [AffineEquiv.apply_lineMap,hp]
    simpa [AffineMap.lineMap_apply_module] using mul_ne_zero ha.1.ne' yw
  have pb : p ≠ b := fun e ↦ by' (by rw [← e,hp];rfl)
  have part : segment ℝ p b ⊆ segment ℝ p w := (convex_segment ..).segment_subset
    (left_mem_segment ..) (lineMap_mem_segment ℝ _ _ (Set.Ioo_subset_Icc_self ha))
  have base : straight p b ⊆ frontier D := (Set.image_mono part).trans sw
  obtain ⟨f,f0,f1,f2⟩ := thickeningArcs_aux_frame g hp hq by'
  obtain ⟨H,hh,inside,hbase,hq',cover⟩ := thickeningArcs_aux_axis f f0 f1 f2
  have bound (z : Sphere) (hz : z ∈ H) :
      z ∈ U ∧ (z ∈ K → z = ↑q) ∧ (z ∈ D → z ∈ straight p b) := by
    obtain ⟨r,hr,t,ht,rfl⟩ := cover z hz
    have mem : ιₚ (AffineMap.lineMap q r t) ∈ straight q r :=
      ⟨_,lineMap_mem_segment ℝ _ _ ht,rfl⟩
    have tube := sub r (small hr).1
    refine ⟨(tube mem).1,fun h ↦ free _ (small hr).2 ⟨mem,h⟩,?_⟩
    intro h
    rcases ht.2.eq_or_lt with rfl | lt
    · rw [AffineMap.lineMap_apply_one]
      exact ⟨_,hr,rfl⟩
    exact (thickeningArcs_aux_avoid closed out (avoid r (part hr)
      (tube.trans Set.inter_subset_right)) t ⟨ht.1,lt⟩ h).elim
  have eq : D ∩ H = straight p b := Set.Subset.antisymm
    (fun z hz ↦ (bound z hz.2).2.2 hz.1)
    (fun _ h ↦ ⟨closed.frontier_subset (base h),
      (thickeningArcs_aux_closed hh).frontier_subset (hbase h)⟩)
  obtain ⟨disk,front⟩ := gluingDisks D H hd hh
    ⟨p,b,eq.symm ▸ thickeningArcs_aux_arc pb⟩
    (eq.subset.trans (Set.subset_inter base hbase))
  refine ⟨_,disk,Set.union_subset_union_right _ inside,
    Set.union_subset_union_right _ (fun z hz ↦ (bound z hz).1),?_,?_⟩
  · rintro z ⟨h | h,k⟩
    · exact .inl ⟨h,k⟩
    exact .inr ((bound z h).2.1 k)
  rw [front]
  rintro z ⟨h | h,k⟩
  · refine .inl (subset_closure ⟨old ⟨h,k⟩,fun he ↦ out ?_⟩)
    exact (bound z he.2).2.1 k ▸ h
  have e := (bound z h).2.1 k
  subst z
  exact .inr (subset_closure ⟨hq',fun h ↦ out h.1⟩)

private theorem thickeningArcs_aux_append {S T : Set Sphere} {p r q : Sphere}
    (s : thickeningArcs_aux_extend S p r) (t : thickeningArcs_aux_extend T r q)
    (cl : thickeningArcs_aux_clear T) (pr : p ≠ r) (rq : r ≠ q)
    (ps : p ∈ S) (qt : q ∈ T) (rr : r ∈ S) (meet : S ∩ T ⊆ {r}) :
    thickeningArcs_aux_extend (S ∪ T) p q := by
  intro D K U hd hk hu sub pd sd pk sk old
  have pt : p ∉ T := fun h ↦ pr (meet ⟨ps,h⟩)
  have td : ∀ z ∈ T, z ∉ D := by
    intro z hz h
    exact pt ((Set.mem_singleton_iff.mp (sd ⟨.inr hz,h⟩)) ▸ hz)
  have qS : q ∉ S := fun h ↦ rq.symm (meet ⟨h,qt⟩)
  have rk : r ∉ K := fun h ↦ rq (sk ⟨.inl rr,h⟩)
  obtain ⟨D',hd',sub',small,hit,front⟩ := s D (K ∪ T) U hd
    (thickeningArcs_aux_clearUnion hk cl) hu (Set.subset_union_left.trans sub) pd
    (fun _ h ↦ sd ⟨.inl h.1,h.2⟩) (fun h ↦ h.elim pk pt) (by
      rintro z ⟨h,h' | h'⟩
      · exact (qS ((Set.mem_singleton_iff.mp (sk ⟨.inl h,h'⟩)) ▸ h)).elim
      exact meet ⟨h,h'⟩) (by
      rintro z ⟨h,h' | h'⟩
      · exact old ⟨h,h'⟩
      exact (td z h' h).elim)
  obtain ⟨H,d,h,b,k,f⟩ := t D' K U hd' hk hu (Set.subset_union_right.trans sub) (sub' (.inr rr))
    (fun z h ↦ (hit ⟨h.2,.inr h.1⟩).resolve_left fun e ↦ td z h.1 e.1) rk
    (fun _ h ↦ sk ⟨.inr h.1,h.2⟩) (fun _ h ↦ front ⟨h.1,.inl h.2⟩)
  refine ⟨H,d,?_,b.trans (Set.union_subset small Set.subset_union_right),?_,f⟩
  · rw [← Set.union_assoc]
    exact (Set.union_subset_union_left T sub').trans h
  intro z hz
  rcases k hz with h' | h'
  · have aux := hit ⟨h'.1,.inl h'.2⟩
    exact .inl ⟨(aux.resolve_right fun e ↦ rk ((Set.mem_singleton_iff.mp e) ▸ h'.2)).1,h'.2⟩
  exact .inr h'

def thickeningArcs_aux_piece (S : Set Sphere) (p q : Sphere) : Prop :=
  p ≠ q ∧ p ∈ S ∧ q ∈ S ∧ thickeningArcs_aux_clear S ∧
    thickeningArcs_aux_extend S p q ∧ thickeningArcs_aux_extend S q p

private theorem thickeningArcs_aux_join {S T : Set Sphere} {p r q : Sphere}
    (s : thickeningArcs_aux_piece S p r) (t : thickeningArcs_aux_piece T r q)
    (ne : p ≠ q) (meet : S ∩ T ⊆ {r}) :
    thickeningArcs_aux_piece (S ∪ T) p q := by
  obtain ⟨pr,ps,rs,cs,s,s'⟩ := s
  obtain ⟨rq,rt,qt,ct,t,t'⟩ := t
  refine ⟨ne,.inl ps,.inr qt,thickeningArcs_aux_clearUnion cs ct,
    thickeningArcs_aux_append s t ct pr rq ps qt rs meet,?_⟩
  rw [Set.union_comm]
  exact thickeningArcs_aux_append t' s' cs rq.symm pr.symm qt ps rt
    ((Set.inter_comm _ _).subset.trans meet)

theorem thickeningArcs_aux_chainGen (P : Set Sphere → Sphere → Sphere → Prop)
    (join : ∀ {S T p r q}, P S p r → P T r q → p ≠ q → S ∩ T ⊆ {r} → P (S ∪ T) p q)
    {m : ℕ} (v : Fin (m+1) → Sphere)
    (S : Fin m → Set Sphere) (pos : 0 < m) (inj : Injective v)
    (piece : ∀ i, P (S i) (v i.castSucc) (v i.succ))
    (meet : ∀ i j, i ≠ j → S i ∩ S j ⊆
      ({v i.castSucc,v i.succ} ∩ {v j.castSucc,v j.succ} : Set Sphere)) :
    P (⋃ i, S i) (v 0) (v (Fin.last m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have eq : (⋃ i, S i) = S 0 := by
        ext z
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨i,hi⟩
          have e : i = 0 := Fin.ext (by simp)
          exact e ▸ hi
        exact fun h ↦ ⟨0,h⟩
      rw [eq]
      exact piece 0
    | succ k =>
      let j := Fin.last (k+1)
      have eq : (⋃ i, S i) = (⋃ i : Fin (k+1), S i.castSucc) ∪ S j := by
        ext z
        simp only [Set.mem_iUnion,Set.mem_union]
        constructor
        · rintro ⟨i,hi⟩
          cases i using Fin.lastCases with
          | last => exact .inr hi
          | cast i => exact .inl ⟨i,hi⟩
        rintro (⟨i,hi⟩ | h)
        · exact ⟨_,hi⟩
        exact ⟨_,h⟩
      rw [eq]
      have prev := ih (v ∘ Fin.castSucc) (S ∘ Fin.castSucc) (by omega)
        (inj.comp (Fin.castSucc_injective _)) (fun i ↦ piece i.castSucc)
        (fun i j n ↦ meet _ _ ((Fin.castSucc_injective _).ne n))
      have ne : (0 : Fin (k+1+1+1)) ≠ j.succ := Fin.ne_of_val_ne (by simp [j])
      apply join prev (piece j) (inj.ne ne)
      rintro z ⟨hz,hz'⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      have both := meet i.castSucc j (Fin.castSucc_ne_last i) ⟨hi,hz'⟩
      rcases both.2 with e | e
      · exact e
      have ez := Set.mem_singleton_iff.mp e
      rcases both.1 with e | e
      · have hh := congrArg Fin.val (inj (e.symm.trans ez))
        simp [j] at hh
        omega
      have hh := congrArg Fin.val (inj ((Set.mem_singleton_iff.mp e).symm.trans ez))
      simp [j] at hh
      omega

theorem thickeningArcs_aux_chain {m : ℕ} (v : Fin (m+1) → Sphere)
    (S : Fin m → Set Sphere) (pos : 0 < m) (inj : Injective v)
    (piece : ∀ i, thickeningArcs_aux_piece (S i) (v i.castSucc) (v i.succ))
    (meet : ∀ i j, i ≠ j → S i ∩ S j ⊆
      ({v i.castSucc,v i.succ} ∩ {v j.castSucc,v j.succ} : Set Sphere)) :
    thickeningArcs_aux_piece (⋃ i, S i) (v 0) (v (Fin.last m)) := by
  exact thickeningArcs_aux_chainGen _ (fun s t ↦ thickeningArcs_aux_join s t)
    v S pos inj piece meet

theorem thickeningArcs_aux_stroke {S : Set Sphere} {p q : Plane}
    (h : PolygonalArc S p q) : thickeningArcs_aux_piece S ↑p ↑q := by
  obtain ⟨m,v,pos,rfl,rfl,rfl,meet⟩ := h
  apply thickeningArcs_aux_chain (ιₚ ∘ v) (fun i ↦ straight (v i.castSucc) (v i.succ))
    pos (OnePoint.coe_injective.comp v.injective) _ meet
  intro i
  have ne : v i.castSucc ≠ v i.succ := v.injective.ne Fin.castSucc_lt_succ.ne
  refine ⟨OnePoint.coe_injective.ne ne,⟨_,left_mem_segment ..,rfl⟩,
    ⟨_,right_mem_segment ..,rfl⟩,thickeningArcs_aux_clearLine ..,thickeningArcs_aux_line ne,?_⟩
  rw [show straight (v i.castSucc) (v i.succ) = straight (v i.succ) (v i.castSucc) by
    unfold straight; rw [segment_symm]]
  exact thickeningArcs_aux_line ne.symm

theorem thickeningArcs_aux_edge {e : E} {u v : V} (δ : Drawing Γ)
    (ne : u ≠ v) (h : Γ.Joins e u v) :
    thickeningArcs_aux_piece (δ.edge e) (δ.point u) (δ.point v) ∧
    ({δ.point (Γ.left e),δ.point (Γ.right e)} : Set Sphere) = {δ.point u,δ.point v} := by
  have neq : Γ.left e ≠ Γ.right e := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    exact ne.symm
  have sh := δ.shape e
  rw [ite_eq_right neq] at sh
  have part := thickeningArcs_aux_stroke sh
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨part,rfl⟩
  obtain ⟨n,h₁,h₂,c,s,t⟩ := part
  exact ⟨⟨n.symm,h₂,h₁,c,t,s⟩,Set.pair_comm ..⟩

theorem thickeningArcs_aux_pathEnds (R : Γ.Path) (i : Fin R.length) :
    Γ.left (R.edge i) ∈ range R.vertex ∧ Γ.right (R.edge i) ∈ range R.vertex := by
  rcases R.follows i with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨⟨i.castSucc,a.symm⟩,⟨i.succ,b.symm⟩⟩
  exact ⟨⟨i.succ,a.symm⟩,⟨i.castSucc,b.symm⟩⟩

end
end GroupOptimization.DeltaModularIP.DiskAmalgam
end
