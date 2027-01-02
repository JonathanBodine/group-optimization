import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructure

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {C ζ : PolygonalPath} {x y : ℂ}

private def crossingParity_aux_cc (C : PolygonalPath) (z : ℂ) :=
  connectedComponentIn (liftPlane (locus C.parts))ᶜ (z : Sphere)

private theorem crossingParity_aux_same {z : ℂ} {O : Set Sphere}
    (ho : Side (locus C.parts) O) (hz : (z : Sphere) ∈ O) :
    crossingParity_aux_cc C z = O := by
  obtain ⟨_,_,rfl⟩ := ho
  exact (connectedComponentIn_eq hz).symm

private theorem crossingParity_aux_avoid {z : ℂ} (hz : z ∉ locus C.parts) :
    (z : Sphere) ∈ (liftPlane (locus C.parts))ᶜ := by
  rintro ⟨w,hw,he⟩
  exact hz (OnePoint.coe_injective he ▸ hw)

private theorem crossingParity_aux_interval (f : ℝ → ℂ) (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (off : ∀ t ∈ Set.Icc a b, f t ∉ locus C.parts) :
    crossingParity_aux_cc C (f a) = crossingParity_aux_cc C (f b) := by
  let g : ℝ → Sphere := fun t ↦ ↑(f t)
  have pre := (show IsPreconnected (Set.Icc a b) from isPreconnected_Icc).image g
    (OnePoint.continuous_coe.comp hf).continuousOn
  apply connectedComponentIn_eq
  apply pre.subset_connectedComponentIn ⟨a,Set.left_mem_Icc.mpr hab,rfl⟩ _ ⟨b,Set.right_mem_Icc.mpr hab,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  exact crossingParity_aux_avoid (off t ht)

-- A single loop gives a fixed unordered pair, also for crossings on different edges of C.
private def crossingParity_aux_faces (C : PolygonalPath) (F : Set (Set Sphere)) : Prop :=
  ∀ p ∈ locus C.parts \ C.bends, ∀ r : ℝ, 0 < r → Radial C.parts p r →
    ∃ S T O U, sectors p r (directions C.parts p) = {S,T} ∧
      Side (locus C.parts) O ∧ Side (locus C.parts) U ∧
      liftPlane S ⊆ O ∧ liftPlane T ⊆ U ∧ F = {O,U}

private theorem crossingParity_aux_loop (h : C.Curve) :
    ∃ F, crossingParity_aux_faces C F := by
  let G : PlaneWall.Graph Unit Unit := fun _ _ ↦ ()
  let v : Unit → ℂ := fun _ ↦ C.w 0
  let P : Unit → PolygonalPath := fun _ ↦ C
  have start : C.w 0 ∈ locus C.parts :=
    Disk.DrawingFacts.piece (C := C) (i := 0) (by have := h.1; omega)
      (left_mem_segment ℝ _ _)
  have hd : Drawing G v P := by
    refine ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦
      ⟨fun _ ↦ ⟨false,rfl⟩,fun _ ↦ start⟩, fun _ _ ne ↦ (ne rfl).elim⟩, ?_⟩
    exact fun _ ↦ ⟨rfl,h.2.1,by simpa [G,P] using h⟩
  have parts : drawingParts P = C.parts := by
    ext s
    simp [drawingParts,P]
  have vertices : locus C.parts ∪ Set.range v = locus C.parts :=
    Set.union_eq_self_of_subset_right (by rintro _ ⟨_,rfl⟩; exact start)
  obtain ⟨faces,he,_⟩ := planeLocalStructure.2 G v P hd
  refine ⟨faces (),fun p hp r hr rad ↦ ?_⟩
  obtain ⟨S,T,O,U,_,eq,_,ho,hu,hs,ht,pair⟩ := he () p hp r hr (parts.symm ▸ rad)
    (fun _ iso ↦ (iso () false rfl).elim)
  unfold Face at ho hu
  rw [parts,vertices] at ho hu
  rw [parts] at eq
  exact ⟨S,T,O,U,eq,ho,hu,hs,ht,pair⟩

private def crossingParity_aux_rel (F : Set (Set Sphere)) (A B : Set Sphere) (n : ℕ) :=
  (Even n ∧ A = B) ∨ (¬ Even n ∧ A ≠ B ∧ F = {A,B})

private theorem crossingParity_aux_add {F : Set (Set Sphere)} {A B D : Set Sphere} {m n : ℕ}
    (h : crossingParity_aux_rel F A B m) (k : crossingParity_aux_rel F B D n) :
    crossingParity_aux_rel F A D (m+n) := by
  unfold crossingParity_aux_rel at *
  rw [Nat.even_add]
  rcases h with ⟨_,rfl⟩ | ⟨_,_,he⟩ <;> rcases k with ⟨_,rfl⟩ | ⟨_,_,ke⟩
  · exact .inl ⟨iff_of_true ‹_› ‹_›,rfl⟩
  · right; tauto
  · right; tauto
  · left
    have : A ∈ ({B,D} : Set (Set Sphere)) := by rw [← ke,he]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    tauto

variable {F : Set (Set Sphere)}

private theorem crossingParity_aux_switch (hf : crossingParity_aux_faces C F)
    {p : ℂ} (hp : p ∈ locus C.parts \ C.bends) {r : ℝ} (hr : 0 < r)
    (rad : Radial C.parts p r) (two : TwoSides C.parts p r)
    (hx : x ∈ Metric.ball p r \ locus C.parts) (hy : y ∈ Metric.ball p r \ locus C.parts)
    (apart : ∀ S ∈ sectors p r (directions C.parts p), x ∈ S → y ∉ S) :
    crossingParity_aux_rel F (crossingParity_aux_cc C x) (crossingParity_aux_cc C y) 1 := by
  have cover := rad.2.2.2.1
  have casesOf {S T} (eq : sectors p r (directions C.parts p) = {S,T}) :
      (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S) := by
    rw [eq,Set.sUnion_pair] at cover
    have h₁ := cover.subset hx
    have h₂ := cover.subset hy
    have s := apart S (by rw [eq]; simp)
    have t := apart T (by rw [eq]; simp)
    simp only [Set.mem_union] at h₁ h₂
    tauto
  have val {z : ℂ} {S : Set ℂ} {O : Set Sphere} (ho : Side (locus C.parts) O)
      (sub : liftPlane S ⊆ O) (hz : z ∈ S) : crossingParity_aux_cc C z = O :=
    crossingParity_aux_same ho (sub ⟨z,hz,rfl⟩)
  refine .inr ⟨by simp,?_,?_⟩
  · obtain ⟨_,S,T,O,U,eq,_,ho,hu,ne,hs,ht⟩ := two
    rcases casesOf eq with ⟨a,b⟩ | ⟨a,b⟩
    · rwa [val ho hs a,val hu ht b]
    · rw [val hu ht a,val ho hs b]
      exact ne.symm
  · obtain ⟨S,T,O,U,eq,ho,hu,hs,ht,pair⟩ := hf p hp r hr rad
    rcases casesOf eq with ⟨a,b⟩ | ⟨a,b⟩
    · rwa [val ho hs a,val hu ht b]
    · rw [val hu ht a,val ho hs b,pair,Set.pair_comm]

private theorem crossingParity_aux_sign {S : Set ℂ} (conn : IsConnected S)
    (g : ℂ → ℝ) (hg : Continuous g) (nz : ∀ z ∈ S, g z ≠ 0)
    (op : g x * g y < 0) (hx : x ∈ S) (hy : y ∈ S) : False := by
  have : 0 ∈ g '' S := by
    rcases mul_neg_iff.mp op with ⟨xp,yn⟩ | ⟨xn,yp⟩
    · exact conn.2.intermediate_value hy hx hg.continuousOn ⟨yn.le,xp.le⟩
    · exact conn.2.intermediate_value hx hy hg.continuousOn ⟨xn.le,yp.le⟩
  obtain ⟨z,hz,he⟩ := this
  exact nz z hz he

private theorem crossingParity_aux_line {u v a d : ℂ} {t : ℝ}
    (ne : u ≠ v) (inside : a + t • d ∈ openSegment ℝ u v)
    (trans : ¬ ∃ b : ℝ, d = b • (v-u)) :
    ∃ (g : ℂ → ℝ) (ε : ℝ), Continuous g ∧ 0 < ε ∧
      (∀ z ∈ Metric.ball (a + t • d) ε, g z = 0 → z ∈ segment ℝ u v) ∧
      ∀ l h : ℝ, l < t → t < h → g (a + l • d) * g (a + h • d) < 0 := by
  let f := fun z : ℂ ↦ (z-u)/(v-u)
  have nz := sub_ne_zero.mpr ne.symm
  have ct : Continuous f := by unfold f; fun_prop
  have realOf {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
    Complex.ext rfl (by simpa using hz)
  have back (z : ℂ) (hz : (f z).im = 0) : z ∈ segment ℝ u v ∨ (f z).re ∉ Set.Ioo (0 : ℝ) 1 := by
    by_cases mem : (f z).re ∈ Set.Ioo (0 : ℝ) 1
    · left
      rw [segment_eq_image']
      refine ⟨(f z).re,Set.Ioo_subset_Icc_self mem,?_⟩
      dsimp only
      rw [Complex.real_smul,← realOf hz]
      simp [f,div_mul_cancel₀ _ nz]
    exact .inr mem
  rw [openSegment_eq_image'] at inside
  obtain ⟨q,hq,hp⟩ := inside
  have fp : f (a + t • d) = (q : ℂ) := by
    rw [← hp]
    simp [f,Complex.real_smul,mul_div_cancel_right₀ _ nz]
  have mem : (f (a + t • d)).re ∈ Set.Ioo (0 : ℝ) 1 := by rw [fp,Complex.ofReal_re]; exact hq
  obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.preimage (Complex.continuous_re.comp ct)) _ mem
  refine ⟨fun z ↦ (f z).im,ε,Complex.continuous_im.comp ct,he,
    fun z hz h ↦ (back z h).resolve_right (fun no ↦ no (sub hz)),?_⟩
  have nn : (d / (v-u)).im ≠ 0 := by
    intro heq
    refine trans ⟨(d / (v-u)).re,?_⟩
    rw [Complex.real_smul,← realOf heq,div_mul_cancel₀ _ nz]
  have calcIm (s : ℝ) : (f (a + s • d)).im = (s - t) * (d / (v-u)).im := by
    have eq : f (a + s • d) = f (a + t • d) + ((s-t : ℝ) : ℂ) * (d / (v-u)) := by
      simp only [f,Complex.real_smul,Complex.ofReal_sub]
      ring
    rw [eq,fp]
    simp
  intro l h lt gt
  dsimp only
  rw [calcIm,calcIm,mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr gt))
    (mul_self_pos.mpr nn)

private def crossingParity_aux_param (s : Segment) (t : ℝ) : ℂ :=
  s.1 + t • (s.2 - s.1)

private theorem crossingParity_aux_inj {s : Segment} (ne : s.1 ≠ s.2) :
    Injective (crossingParity_aux_param s) :=
  fun _ _ eq ↦ smul_left_injective ℝ (sub_ne_zero.mpr ne.symm) (add_left_cancel eq)

private theorem crossingParity_aux_one (hC : C.Curve) (hf : crossingParity_aux_faces C F)
    (gp : GeneralPosition ζ C.parts) {s : Segment} (hs : s ∈ ζ.parts)
    {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : a < t) (hb : t < b)
    (hit : crossingParity_aux_param s t ∈ locus C.parts)
    (onlyHit : ∀ u ∈ Set.Icc a b, crossingParity_aux_param s u ∈ locus C.parts → u = t) :
    crossingParity_aux_rel F (crossingParity_aux_cc C (crossingParity_aux_param s a))
      (crossingParity_aux_cc C (crossingParity_aux_param s b)) 1 := by
  let f := crossingParity_aux_param s
  have ct : Continuous f := by unfold f crossingParity_aux_param; fun_prop
  have onSeg : f t ∈ linePart s := by
    rw [linePart,segment_eq_image']
    exact ⟨t,ht,rfl⟩
  obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp hit
  obtain ⟨_,nu,nv,trans⟩ := gp.2 s hs w hw (f t) ⟨onSeg,hw'⟩
  have nb : f t ∉ C.bends := by
    intro bend
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact (Disk.DrawingFacts.atEnd hC.2.2 (Finset.mem_range.mp hi) hw' bend
      (fun _ ↦ hC.2.1)).elim nu nv
  have nz := Disk.DrawingFacts.nonzero hC.2.2
  obtain ⟨g,ε,cg,he,sub,op⟩ := crossingParity_aux_line (t := t) (a := s.1)
    (d := s.2 - s.1) (nz w hw) (mem_openSegment_of_ne_left_right nu.symm nv.symm hw') trans
  obtain ⟨ρ,hρ,small⟩ := planeLocalStructure.1 C.parts (f t)
    (Disk.DrawingFacts.common hC.2.2 (fun _ ↦ hC.1) (fun _ ↦ hC.2.1)) nz
  let r := min ρ ε
  have hr : 0 < r := lt_min hρ he
  obtain ⟨rad,_,two⟩ := small r ⟨hr,min_le_left _ _⟩
  obtain ⟨δ,hd,close⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball (x := f t) (ε := r)).preimage ct) t (Metric.mem_ball_self (x := f t) hr)
  obtain ⟨l,hl,lt⟩ := exists_between (max_lt ha (sub_lt_self t hd))
  obtain ⟨h,gt,hh⟩ := exists_between (lt_min hb (lt_add_of_pos_right t hd))
  obtain ⟨al,ll⟩ := max_lt_iff.mp hl
  obtain ⟨hb',hh'⟩ := lt_min_iff.mp hh
  have offL : ∀ z ∈ Set.Icc a l, f z ∉ locus C.parts :=
    fun z hz hz' ↦ (hz.2.trans_lt lt).ne (onlyHit z ⟨hz.1,hz.2.trans (lt.trans hb).le⟩ hz')
  have offH : ∀ z ∈ Set.Icc h b, f z ∉ locus C.parts :=
    fun z hz hz' ↦ (gt.trans_le hz.1).ne' (onlyHit z ⟨(ha.trans gt).le.trans hz.1,hz.2⟩ hz')
  change crossingParity_aux_rel F (crossingParity_aux_cc C (f a)) (crossingParity_aux_cc C (f b)) 1
  rw [crossingParity_aux_interval f ct al.le offL,← crossingParity_aux_interval f ct hb'.le offH]
  refine crossingParity_aux_switch hf ⟨hit,nb⟩ hr rad (two ⟨C,hC,rfl⟩ hit)
    ⟨close ?_,offL l ⟨al.le,le_rfl⟩⟩ ⟨close ?_,offH h ⟨le_rfl,hb'.le⟩⟩ ?_
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
  · intro S hS
    apply crossingParity_aux_sign (rad.2.2.2.2 S hS) g cg _ (op l h lt gt)
    intro z hz eq
    have mem := rad.2.2.2.1.symm.subset (Set.mem_sUnion_of_mem hz hS)
    exact mem.2 (Set.subset_biUnion_of_mem hw (sub z
      (Metric.ball_subset_ball (min_le_right _ _) mem.1) eq))

private theorem crossingParity_aux_step (hC : C.Curve) (hf : crossingParity_aux_faces C F)
    (gp : GeneralPosition ζ C.parts) {s : Segment} (hs : s ∈ ζ.parts) (ne : s.1 ≠ s.2) :
    s.1 ∉ locus C.parts ∧ s.2 ∉ locus C.parts ∧
    crossingParity_aux_rel F (crossingParity_aux_cc C s.1) (crossingParity_aux_cc C s.2)
      (linePart s ∩ locus C.parts).ncard := by
  let f := crossingParity_aux_param s
  have inj : Injective f := crossingParity_aux_inj ne
  have ct : Continuous f := by unfold f crossingParity_aux_param; fun_prop
  have h0 : f 0 = s.1 := by simp [f,crossingParity_aux_param]
  have h1 : f 1 = s.2 := by simp [f,crossingParity_aux_param]
  have image : linePart s = f '' Set.Icc 0 1 := segment_eq_image' ℝ _ _
  let Z := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' locus C.parts
  have eq : linePart s ∩ locus C.parts = f '' Z := by
    rw [image]
    exact (Set.image_inter_preimage _ _ _).symm
  have fin : Z.Finite := Set.Finite.of_finite_image
    (by rw [← eq]; exact gp.1.subset (fun _ h ↦ ⟨Set.subset_biUnion_of_mem hs h.1,h.2⟩)) inj.injOn
  have mid : ∀ t ∈ Z, 0 < t ∧ t < 1 := by
    rintro t ⟨ht,ht'⟩
    obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp (show f t ∈ locus C.parts from ht')
    have op := (gp.2 s hs w hw (f t) ⟨image.symm.subset ⟨t,ht,rfl⟩,hw'⟩).1
    rw [openSegment_eq_image'] at op
    obtain ⟨u,hu,he⟩ := op
    exact (inj he : u = t) ▸ hu
  have off0 : f 0 ∉ locus C.parts := fun h ↦ (lt_irrefl _) (mid 0 ⟨⟨le_rfl,zero_le_one⟩,h⟩).1
  have off1 : f 1 ∉ locus C.parts := fun h ↦ (lt_irrefl _) (mid 1 ⟨⟨zero_le_one,le_rfl⟩,h⟩).2
  refine ⟨h0 ▸ off0,h1 ▸ off1,?_⟩
  let hits := fun a b : ℝ ↦ Set.Icc a b ∩ f ⁻¹' locus C.parts
  have aux (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (oa : f a ∉ locus C.parts) (ob : f b ∉ locus C.parts) (hn : (hits a b).ncard = n) :
      crossingParity_aux_rel F (crossingParity_aux_cc C (f a)) (crossingParity_aux_cc C (f b)) n := by
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
    have sub : hits a b ⊆ Z := fun _ h ↦ ⟨⟨ha.trans h.1.1,h.1.2.trans hb⟩,h.2⟩
    have fin' := fin.subset sub
    rcases lt_trichotomy n 1 with lo | one | big
    · have empty := (Set.ncard_eq_zero fin').mp (by omega)
      refine .inl ⟨by simp [show n = 0 by omega],crossingParity_aux_interval f ct hab ?_⟩
      exact fun t ht ht' ↦ (show t ∈ (∅ : Set ℝ) from empty.subset ⟨ht,ht'⟩)
    · obtain ⟨t,ht⟩ := Set.ncard_eq_one.mp (hn.trans one)
      have hit : t ∈ hits a b := ht.symm.subset rfl
      rw [one]
      refine crossingParity_aux_one hC hf gp hs (sub hit).1
        (hit.1.1.lt_of_ne fun e ↦ oa (e.symm ▸ (show f t ∈ locus C.parts from hit.2)))
        (hit.1.2.lt_of_ne fun e ↦ ob (e ▸ (show f t ∈ locus C.parts from hit.2))) hit.2 ?_
      exact fun u hu hu' ↦ ht.subset ⟨hu,hu'⟩
    have pair : ∃ u v, u ∈ hits a b ∧ v ∈ hits a b ∧ u < v := by
      obtain ⟨u,v,hu,hv,ne'⟩ := (Set.one_lt_ncard_iff fin').mp (hn.symm ▸ big)
      rcases ne'.lt_or_gt with lt | gt
      · exact ⟨u,v,hu,hv,lt⟩
      · exact ⟨v,u,hv,hu,gt⟩
    obtain ⟨u,v,hu,hv,lt⟩ := pair
    obtain ⟨m,⟨um,mv⟩,om⟩ := Set.not_subset.mp
      (show ¬ Set.Ioo u v ⊆ hits a b from fun h ↦ Set.Ioo_infinite lt (fin'.subset h))
    have am := hu.1.1.trans um.le
    have mb := mv.le.trans hv.1.2
    have miss : f m ∉ locus C.parts := fun h ↦ om ⟨⟨am,mb⟩,h⟩
    have left : hits a m ⊂ hits a b := by
      refine ⟨fun _ h ↦ ⟨⟨h.1.1,h.1.2.trans mb⟩,h.2⟩,fun h ↦ mv.not_ge (h hv).1.2⟩
    have right : hits m b ⊂ hits a b := by
      refine ⟨fun _ h ↦ ⟨⟨am.trans h.1.1,h.1.2⟩,h.2⟩,fun h ↦ um.not_ge (h hu).1.1⟩
    have dis : Disjoint (hits a m) (hits m b) := by
      rw [Set.disjoint_left]
      intro z hl hr
      exact miss ((le_antisymm hl.1.2 hr.1.1) ▸ (show f z ∈ locus C.parts from hl.2))
    have union : hits a b = hits a m ∪ hits m b := by
      dsimp only [hits]
      rw [← Set.union_inter_distrib_right,Set.Icc_union_Icc_eq_Icc am mb]
    have add := (congrArg Set.ncard union).trans
      (Set.ncard_union_eq dis (fin'.subset left.1) (fin'.subset right.1))
    exact (hn.symm.trans add).symm ▸ crossingParity_aux_add
      (ih _ ((Set.ncard_lt_ncard left fin').trans_eq hn) a m ha am (mb.trans hb) oa miss rfl)
      (ih _ ((Set.ncard_lt_ncard right fin').trans_eq hn) m b (ha.trans am) mb hb miss ob rfl)
  rw [eq,Set.ncard_image_of_injective Z inj,← h0,← h1]
  exact aux _ 0 1 le_rfl zero_le_one le_rfl off0 off1 rfl

end

/-- Lemma D.12 (Crossing parity). The ends of a polygonal arc in general
position off the closed curve lie on the same side exactly for even crossing count. -/
theorem crossingParity (C ζ : PolygonalPath) (x y : ℂ) (hC : C.Curve) (hζ : ζ.Arc x y)
    (hx : x ∉ locus C.parts) (hy : y ∉ locus C.parts) (h : GeneralPosition ζ C.parts) :
    (∃ O, Side (locus C.parts) O ∧ (x : Sphere) ∈ O ∧ (y : Sphere) ∈ O) ↔
      Even (locus ζ.parts ∩ locus C.parts).ncard := by
  obtain ⟨F,hf⟩ := crossingParity_aux_loop hC
  let Z := fun m : ℕ ↦ (⋃ i < m, linePart (ζ.step i)) ∩ locus C.parts
  have sub {m} (hm : m ≤ ζ.n) : Z m ⊆ locus ζ.parts ∩ locus C.parts := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨Disk.DrawingFacts.piece (hi.trans_le hm) hi',hz'⟩
  have prefixRel (m : ℕ) (hm : m ≤ ζ.n) :
      crossingParity_aux_rel F (crossingParity_aux_cc C x) (crossingParity_aux_cc C (ζ.w m))
        (Z m).ncard := by
    induction m with
    | zero =>
      have empty : Z 0 = ∅ := by simp [Z]
      exact .inl ⟨by simp [empty],by rw [hζ.2.1]⟩
    | succ m ih =>
      have lt : m < ζ.n := hm
      have mem : ζ.step m ∈ ζ.parts := Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr lt,rfl⟩
      obtain ⟨off,_,step⟩ := crossingParity_aux_step hC hf h mem (hζ.2.2.2.2.1 m lt)
      have eq : Z (m+1) = Z m ∪ (linePart (ζ.step m) ∩ locus C.parts) := by
        unfold Z
        rw [← Set.union_inter_distrib_right]
        congr 1
        ext z
        simp only [Set.mem_iUnion,Set.mem_union,exists_prop,Nat.lt_succ_iff]
        constructor
        · rintro ⟨i,hi,hi'⟩
          rcases hi.eq_or_lt with rfl | lt
          · exact .inr hi'
          exact .inl ⟨i,lt,hi'⟩
        · rintro (⟨i,hi,hi'⟩ | hi')
          · exact ⟨i,hi.le,hi'⟩
          exact ⟨m,le_rfl,hi'⟩
      have dis : Disjoint (Z m) (linePart (ζ.step m) ∩ locus C.parts) := by
        rw [Set.disjoint_left]
        rintro z ⟨hz,hz'⟩ ⟨hz'',_⟩
        obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hz
        rcases hζ.2.2.2.2.2 i m hi lt ⟨hi',hz''⟩ with ⟨_,rfl⟩ | ⟨no,_⟩
        · exact off hz'
        · exact no
      rw [eq,Set.ncard_union_eq dis (h.1.subset (sub lt.le))
        (h.1.subset (fun _ h ↦ ⟨Disk.DrawingFacts.piece lt h.1,h.2⟩))]
      exact crossingParity_aux_add (ih lt.le) step
  have last : Z ζ.n = locus ζ.parts ∩ locus C.parts := by
    refine Set.Subset.antisymm (sub le_rfl) ?_
    rintro z ⟨hz,hz'⟩
    obtain ⟨s,hs,hs'⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mp hi,hs'⟩,hz'⟩
  have rel := prefixRel ζ.n le_rfl
  rw [last,hζ.2.2.1] at rel
  constructor
  · rintro ⟨O,ho,ox,oy⟩
    have eq := (crossingParity_aux_same ho ox).trans (crossingParity_aux_same ho oy).symm
    exact rel.elim And.left (fun h ↦ (h.2.1 eq).elim)
  · intro even
    have eq := rel.elim And.right (fun h ↦ (h.1 even).elim)
    refine ⟨crossingParity_aux_cc C x,⟨x,crossingParity_aux_avoid hx,rfl⟩,
      mem_connectedComponentIn (crossingParity_aux_avoid hx),?_⟩
    rw [eq]
    exact mem_connectedComponentIn (crossingParity_aux_avoid hy)

end GroupOptimization.DeltaModularIP
end
