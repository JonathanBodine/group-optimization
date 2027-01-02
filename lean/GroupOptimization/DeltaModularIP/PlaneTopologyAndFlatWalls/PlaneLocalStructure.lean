import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.ForEach
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

/-! ## Statements in paper order -/

section

variable {C : PolygonalPath}

open Real

variable {p x y z : ℂ} {r : ℝ} {Ξ : PolygonalSet}

private theorem planeLocalStructure_aux_finite (Ξ : PolygonalSet) (p : ℂ) :
    (radiusEnds Ξ p).Finite := by
  have fin : (⋃ s ∈ Ξ, ({(s,s.1),(s,s.2)} : Set (Segment × ℂ))).Finite :=
    Ξ.finite_toSet.biUnion fun _ _ ↦ (Set.finite_singleton _).insert _
  apply fin.subset
  rintro ⟨s,q⟩ ⟨hs,_,hq,_⟩
  refine Set.mem_iUnion₂.mpr ⟨s,hs,?_⟩
  rcases hq with h|h
  · exact .inl (Prod.ext rfl h)
  exact .inr (Prod.ext rfl h)

private theorem planeLocalStructure_aux_short {u : ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (st : s ≤ t) : p + s • u ∈ segment ℝ p (p + t • u) := by
  by_cases ht : t = 0
  · rw [show s = 0 by linarith,zero_smul,add_zero]
    exact left_mem_segment _ _ _
  have pos : 0 < t := (hs.trans st).lt_of_ne (Ne.symm ht)
  rw [segment_eq_image']
  exact ⟨s/t,⟨div_nonneg hs pos.le,(div_le_one pos).mpr st⟩,
    by simp only [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht]⟩

private theorem planeLocalStructure_aux_towards {s : ℝ} (hp : x ≠ p)
    (hs : 0 ≤ s) (lim : s ≤ ‖x-p‖) : p + s • direction p x ∈ segment ℝ p x := by
  have m := planeLocalStructure_aux_short (p := p) (u := direction p x) hs lim
  rwa [planeLocalStructure_aux_scale hp] at m

private theorem planeLocalStructure_aux_on {a : Segment × ℂ} (ha : a ∈ radiusEnds Ξ p)
    {s : ℝ} (hs : 0 ≤ s) (lim : s ≤ ‖a.2-p‖) :
    p+s • direction p a.2 ∈ linePart a.1 := by
  have endpt : a.2 ∈ linePart a.1 := by
    rcases ha.2.2.1 with he|he
    · rw [he]; exact left_mem_segment _ _ _
    rw [show a.2 = a.1.2 from he]
    exact right_mem_segment _ _ _
  exact (convex_segment _ _).segment_subset ha.2.1 endpt
    (planeLocalStructure_aux_towards ha.2.2.2 hs lim)

private theorem planeLocalStructure_aux_inj (com : CommonEnds Ξ) (p : ℂ) :
    Set.InjOn (fun a ↦ direction p a.2) (radiusEnds Ξ p) := by
  rintro ⟨s,x⟩ hx ⟨t,y⟩ hy eq
  change direction p x = direction p y at eq
  have nx : x ≠ p := hx.2.2.2
  have ny : y ≠ p := hy.2.2.2
  have same : s = t := by
    by_contra ne
    have pos := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr nx)) (norm_pos_iff.mpr (sub_ne_zero.mpr ny))
    have a := planeLocalStructure_aux_on hx pos.le (min_le_left _ _)
    have b := planeLocalStructure_aux_on hy pos.le (min_le_right _ _)
    rw [show direction p (s,x).2 = direction p (t,y).2 from eq] at a
    have one : (linePart s ∩ linePart t).Subsingleton := by
      rcases com _ hx.1 _ hy.1 ne with dis|⟨q,_,e⟩
      · exact fun _ h ↦ (Set.disjoint_left.mp dis h.1 h.2).elim
      rw [e]; exact Set.subsingleton_singleton
    have e := one ⟨a,b⟩ ⟨hx.2.1,hy.2.1⟩
    have h := (planeLocalStructure_aux_polar (p := p) pos (planeLocalStructure_aux_unit ny)).1
    rw [show p + _ • direction p y = p from e,dist_self] at h
    exact pos.ne h
  subst t
  suffices x = y from Prod.ext rfl this
  have diff (a b : ℂ) (na : a ≠ p) (nb : b ≠ p) (ne : a ≠ b)
      (hz : p ∈ segment ℝ a b) (h : direction p a = direction p b) : False := by
    have opp := (planeLocalStructure_aux_open (mem_openSegment_of_ne_left_right na nb hz) ne).2.2.2
    rw [h] at opp
    have zero := neg_eq_self.mp opp.symm
    simpa only [zero,norm_zero,zero_ne_one] using planeLocalStructure_aux_unit nb
  by_contra ne
  have a : x = s.1 ∨ x = s.2 := hx.2.2.1
  have b : y = s.1 ∨ y = s.2 := hy.2.2.1
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact ne rfl
  · exact diff _ _ nx ny ne hx.2.1 eq
  · exact diff _ _ ny nx (Ne.symm ne) hx.2.1 eq.symm
  exact ne rfl

private theorem planeLocalStructure_aux_pointOn (nd : ∀ s ∈ Ξ, s.1 ≠ s.2) {s : Segment}
    (hs : s ∈ Ξ) (hp : p ∈ linePart s) (hz : z ∈ linePart s) :
    ∃ u ∈ directions Ξ p, z = p + ‖z-p‖ • u := by
  by_cases same : z = p
  · subst z
    have alt : ∃ x ∈ ({s.1,s.2} : Set ℂ), x ≠ p := by
      by_cases h : s.1 = p
      · exact ⟨_,.inr rfl,fun he ↦ nd s hs (h.trans he.symm)⟩
      exact ⟨_,.inl rfl,h⟩
    obtain ⟨x,hx,ne⟩ := alt
    exact ⟨_,⟨(s,x),⟨hs,hp,hx,ne⟩,rfl⟩,by simp⟩
  refine ⟨direction p z,?_,(planeLocalStructure_aux_scale same).symm⟩
  have towards (q) (hq : q ∈ ({s.1,s.2} : Set ℂ)) (h : z ∈ segment ℝ p q) :
      direction p z ∈ directions Ξ p := by
    have ne : q ≠ p := by rintro rfl; exact same (by simpa using h)
    rw [segment_eq_image'] at h
    obtain ⟨t,ht,rfl⟩ := h
    have pos := ht.1.lt_of_ne (by rintro e; exact same (by simp [← e]))
    exact ⟨(s,q),⟨hs,hp,hq,ne⟩,(planeLocalStructure_aux_along pos ne).symm⟩
  change p ∈ segment ℝ s.1 s.2 at hp
  rw [segment_eq_image_lineMap] at hp
  change z ∈ segment ℝ s.1 s.2 at hz
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl|rfl|hz
  · exact towards _ (.inl rfl) (right_mem_segment _ _ _)
  · exact towards _ (.inr rfl) (right_mem_segment _ _ _)
  rcases openSegment_subset_union _ _ (Set.image_subset_range _ _ hp) hz with h|h|h
  · exact (same h).elim
  · exact towards _ (.inl rfl) (by rw [segment_symm]; exact openSegment_subset_segment _ _ _ h)
  exact towards _ (.inr rfl) (openSegment_subset_segment _ _ _ h)

private theorem planeLocalStructure_aux_interval {R : Set ℂ} (fin : R.Finite)
    {t : ℝ} (off : ray t ∉ R) {u : ℝ} (hu : ray u ∈ R) :
    ∃ a b, Consecutive R a b ∧ t ∈ Set.Ioo a b := by
  let A := {a ∈ Set.Ico (t-2*π) t | ray a ∈ R}
  have fA : A.Finite := Set.Finite.of_injOn (f := ray) (fun _ h ↦ h.2)
    (fun _ x _ y eq ↦ Circle.exp_injOn_Ico (by linarith : t - (t - 2*π) ≤ 2*π)
      x.1 y.1 (Subtype.ext eq)) fin
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) u (t-2*π)
  rw [sub_add_cancel] at hm
  have shift : ray (u - m • (2*π)) = ray u :=
    congrArg Subtype.val (Circle.exp_eq_exp.mpr ⟨-m,by rw [zsmul_eq_mul,Int.cast_neg]; ring⟩)
  obtain ⟨a,⟨⟨ha,lt⟩,ma⟩,max⟩ := Set.exists_max_image A id fA
    ⟨_,hm,by rw [shift]; exact hu⟩
  obtain ⟨_,b,_,ab⟩ := Disk.DrawingFacts.angles fin ma
  refine ⟨a,b,ab,lt,?_⟩
  rcases lt_trichotomy t b with h|rfl|h
  · exact h
  · exact (off ab.2.2.2.1).elim
  exact (ab.1.not_ge (max b ⟨⟨ha.trans ab.1.le,h⟩,ab.2.2.2.1⟩)).elim

private theorem planeLocalStructure_aux_connected {a b : ℝ} (ab : a < b) (hr : 0 < r) :
    IsConnected (sector p r a b) := by
  let f (v : ℝ × ℝ) := p + v.2 • ray v.1
  have eq : sector p r a b = f '' (Set.Ioo a b ×ˢ Set.Ioo 0 r) := by
    ext z
    constructor
    · rintro ⟨t,ht,s,hs,rfl⟩
      exact ⟨(t,s),⟨ht,hs⟩,rfl⟩
    rintro ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩
    exact ⟨t,ht,s,hs,rfl⟩
  rw [eq]
  exact ((isConnected_Ioo ab).prod (isConnected_Ioo hr)).image _ (by
    unfold f ray; fun_prop)

private theorem planeLocalStructure_aux_complement (hr : 0 < r)
    (disk : Metric.closedBall p r ∩ locus Ξ =
      ⋃ u ∈ directions Ξ p, segment ℝ p (p + r • u)) :
    Metric.ball p r \ locus Ξ = ⋃₀ sectors p r (directions Ξ p) ∧
    ∀ S ∈ sectors p r (directions Ξ p), IsConnected S := by
  unfold sectors
  split
  · rename_i he
    simp only [he,Set.mem_empty_iff_false,Set.iUnion_of_empty,Set.iUnion_empty] at disk
    simp only [Set.sUnion_singleton,Set.mem_singleton_iff,forall_eq]
    refine ⟨Set.Subset.antisymm Set.sdiff_subset (fun z hz ↦ ⟨hz,?_⟩),
      (convex_ball p r).isConnected ⟨p,Metric.mem_ball_self hr⟩⟩
    intro b
    have hit : z ∈ Metric.closedBall p r ∩ locus Ξ := ⟨Metric.ball_subset_closedBall hz,b⟩
    simp [disk] at hit
  rename_i ne
  have finite := (planeLocalStructure_aux_finite Ξ p).image (fun a ↦ direction p a.2)
  refine ⟨Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro z ⟨hz,off⟩
    obtain ⟨_,⟨s,x⟩,hx,rfl⟩ := Set.nonempty_iff_ne_empty.mpr ne
    have avoid (u) (hu : u ∈ directions Ξ p) : z ≠ p + ‖z-p‖ • u := by
      intro eq
      apply off
      refine (show z ∈ Metric.closedBall p r ∩ locus Ξ from disk.symm.subset ?_).2
      refine Set.mem_iUnion₂.mpr ⟨u,hu,?_⟩
      exact (congrArg (fun w ↦ w ∈ segment ℝ p (p + r • u)) eq).mpr (planeLocalStructure_aux_short (p := p) (u := u) (norm_nonneg _)
        (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le : ‖z-p‖ ≤ r))
    have inR : ray (Complex.arg (x-p)) ∈ directions Ξ p := by
      rw [← planeLocalStructure_aux_arg (show x ≠ p from hx.2.2.2)]
      exact ⟨_,hx,rfl⟩
    have nz : z ≠ p := fun eq ↦ avoid _ inR (by simp [eq])
    have hn : ray (Complex.arg (z-p)) ∉ directions Ξ p := by
      rw [← planeLocalStructure_aux_arg nz]
      exact fun h ↦ avoid _ h (planeLocalStructure_aux_scale nz).symm
    obtain ⟨a,b,ab,mem⟩ := planeLocalStructure_aux_interval finite hn inR
    refine Set.mem_sUnion.mpr ⟨_,⟨a,b,ab,rfl⟩,_,mem,‖z-p‖,⟨norm_pos_iff.mpr (sub_ne_zero.mpr nz),
      by rw [← dist_eq_norm]; exact hz⟩,?_⟩
    rw [← planeLocalStructure_aux_arg nz,planeLocalStructure_aux_scale nz]
  · rintro z ⟨_,⟨a,b,ab,rfl⟩,t,ht,s,hs,rfl⟩
    have polar := planeLocalStructure_aux_polar (p := p) hs.1 (u := ray t)
      (Complex.norm_exp_ofReal_mul_I t)
    have mem := Metric.mem_ball.mpr (polar.1.trans_lt hs.2)
    refine ⟨mem,fun hit ↦ ?_⟩
    obtain ⟨u,hu,seg⟩ := Set.mem_iUnion₂.mp (disk.subset ⟨Metric.ball_subset_closedBall mem,hit⟩)
    obtain ⟨⟨l,q⟩,hq,rfl⟩ := hu
    rw [segment_eq_image'] at seg
    obtain ⟨v,hv,he⟩ := seg
    simp only [add_sub_cancel_left,smul_smul] at he
    have vp : 0 < v := hv.1.lt_of_ne (by
      intro e
      rw [← e,zero_mul,zero_smul,add_zero] at he
      have h := polar.1
      rw [← he,dist_self] at h
      exact hs.1.ne h)
    have un := planeLocalStructure_aux_unit (show q ≠ p from hq.2.2.2)
    have h := (planeLocalStructure_aux_polar (p := p) (mul_pos vp hr) un).2
    rw [he,polar.2] at h
    exact ab.2.2.2.2 _ ht ⟨_,hq,h.symm⟩
  rintro _ ⟨a,b,ab,rfl⟩
  exact planeLocalStructure_aux_connected ab.1 hr

open Filter Topology

private theorem planeLocalStructure_aux_radial (com : CommonEnds Ξ)
    (nd : ∀ s ∈ Ξ, s.1 ≠ s.2) (p : ℂ) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioc 0 r₀, Radial Ξ p r ∧
      ∀ a ∈ radiusEnds Ξ p, p + r • direction p a.2 ∈ linePart a.1 := by
  have ev : ∀ᶠ z in 𝓝 p, ∀ s ∈ Ξ, z ∈ linePart s → p ∈ linePart s := by
    rw [eventually_all_finset]
    intro s _
    by_cases mem : p ∈ linePart s
    · exact Eventually.of_forall fun _ _ ↦ mem
    have hc : IsCompact (linePart s) := by
      rw [linePart,segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact (hc.isClosed.isOpen_compl.eventually_mem mem).mono fun _ h h' ↦ (h h').elim
  have near : ∀ᶠ z in 𝓝 p, ∀ a ∈ radiusEnds Ξ p, z ≠ a.2 :=
    (eventually_all_finite (planeLocalStructure_aux_finite Ξ p)).mpr fun _ ha ↦
      isOpen_ne_fun continuous_id continuous_const |>.eventually_mem (Ne.symm ha.2.2.2)
  obtain ⟨r₀,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ev.and near)
  refine ⟨r₀,pos,fun r hr ↦ ?_⟩
  have onRadius (a) (ha : a ∈ radiusEnds Ξ p) : p+r • direction p a.2 ∈ linePart a.1 := by
    apply planeLocalStructure_aux_on ha hr.1.le
    by_contra! h
    exact (sub (Metric.mem_closedBall.mpr ((dist_eq_norm a.2 p).trans_le
      (h.le.trans hr.2)))).2 a ha rfl
  have eq : Metric.closedBall p r ∩ locus Ξ =
      ⋃ u ∈ directions Ξ p, segment ℝ p (p + r • u) := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz,hit⟩
      obtain ⟨s,hs,h⟩ := Set.mem_iUnion₂.mp hit
      obtain ⟨u,hu,eq⟩ := planeLocalStructure_aux_pointOn nd hs
        ((sub (Metric.closedBall_subset_closedBall hr.2 hz)).1 _ hs h) h
      have le : ‖z-p‖ ≤ r := by rw [← dist_eq_norm]; exact hz
      have m := planeLocalStructure_aux_short (p := p) (u := u) (norm_nonneg _) le
      rw [← eq] at m
      exact Set.mem_iUnion₂.mpr ⟨u,hu,m⟩
    intro z hz
    obtain ⟨_,⟨a,ha,rfl⟩,h⟩ := Set.mem_iUnion₂.mp hz
    have endpt : p+r • direction p a.2 ∈ Metric.closedBall p r := Metric.mem_closedBall.mpr
      (planeLocalStructure_aux_polar hr.1 (planeLocalStructure_aux_unit ha.2.2.2)).1.le
    exact ⟨(convex_closedBall p r).segment_subset (Metric.mem_closedBall_self hr.1.le) endpt h,
      Set.mem_iUnion₂.mpr ⟨_,ha.1,(convex_segment _ _).segment_subset ha.2.1 (onRadius _ ha) h⟩⟩
  exact ⟨⟨planeLocalStructure_aux_inj com p,
    fun s hs h ↦ (planeLocalStructure_aux_open h (nd s hs)).2.2.2,eq,
    planeLocalStructure_aux_complement hr.1 eq⟩, onRadius⟩

private theorem planeLocalStructure_aux_sectors {R : Set ℂ} (fin : R.Finite) (ne : R ≠ ∅) :
    (sectors p r R).Finite ∧ (sectors p r R).ncard ≤ R.ncard := by
  have h (S : ↥(sectors p r R)) : ∃ a b, Consecutive R a b ∧ S.val = sector p r a b := by
    have mem : S.val ∈ sectors p r R := S.property
    simpa only [sectors,ite_eq_right ne,Set.mem_ofPred_eq] using mem
  choose a b hab hs using h
  let f := fun S ↦ ray (b S)
  have fi : Injective f := by
    intro S T eq
    apply Subtype.ext
    rw [hs S,hs T]
    exact Set.Subset.antisymm ((Disk.DrawingFacts.gap (hab S) (hab T) eq).2 _ _)
      ((Disk.DrawingFacts.gap (hab T) (hab S) eq.symm).2 _ _)
  have le : Set.range f ⊆ R := by rintro _ ⟨S,rfl⟩; exact (hab S).2.2.2.1
  let _ : Finite ↥R := fin.to_subtype
  let _ : Finite ↥(sectors p r R) := Finite.of_injective
    (fun S ↦ (⟨f S,le ⟨_,rfl⟩⟩ : R)) (fun _ _ h ↦ fi (congrArg Subtype.val h))
  refine ⟨Set.toFinite _,?_⟩
  simpa only [Set.ncard_range_of_injective fi,Nat.card_coe_set_eq] using Set.ncard_le_ncard le fin

private theorem planeLocalStructure_aux_twoSectors {R : Set ℂ} (unit : ∀ z ∈ R, ∃ u, ray u = z)
    (n : R.ncard = 2) (hr : 0 < r)
    {a t b : ℝ} (left : Consecutive R a t) (right : Consecutive R t b) :
    sectors p r R = {sector p r a t,sector p r t b} ∧ sector p r a t ≠ sector p r t b := by
  have fin := Set.finite_of_ncard_ne_zero (by omega : R.ncard ≠ 0)
  have ne : R ≠ ∅ := Set.Nonempty.ne_empty ⟨_,left.2.2.1⟩
  have diff : sector p r a t ≠ sector p r t b := by
    intro eq
    obtain ⟨s,hs⟩ := exists_between hr
    have sub (u : ℝ) (hu : u ∈ Set.Ioo a t) : ∃ w ∈ Set.Ioo t b, ray u = ray w := by
      have hu' : p+s • ray u ∈ sector p r a t := ⟨u,hu,s,hs,rfl⟩
      rw [eq] at hu'
      obtain ⟨w,hw,v,hv,he⟩ := hu'
      have es : s = v := by
        simpa only [norm_smul,ray,Real.norm_of_nonneg hs.1.le,Real.norm_of_nonneg hv.1.le,
          Complex.norm_exp_ofReal_mul_I,mul_one] using congrArg norm (add_left_cancel he)
      subst v
      exact ⟨_,hw,smul_right_injective ℂ hs.1.ne' (add_left_cancel he)⟩
    have atLeast : t + 2*π ≤ b := by
      by_contra! lt
      obtain ⟨u,hu⟩ := exists_between (max_lt left.1 (by linarith : b - 2*π < t))
      obtain ⟨w,hw,eq⟩ := sub u ⟨(le_max_left _ _).trans_lt hu.1,hu.2⟩
      exact Disk.DrawingFacts.ray_ne (hu.2.trans hw.1)
        (by linarith [le_max_right a (b - 2*π),hu.1,hw.2]) eq
    have one : R ⊆ {ray t} := by
      intro z hz
      obtain ⟨u,hu⟩ := unit z hz
      obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) u t
      have shift : ray (u - m • (2*π)) = z :=
        (congrArg Subtype.val (Circle.exp_eq_exp.mpr ⟨-m,by rw [zsmul_eq_mul,Int.cast_neg]; ring⟩)).trans hu
      rcases hm.1.eq_or_lt with e|lt
      · exact shift.symm.trans (congrArg ray e.symm)
      exact (right.2.2.2.2 _ ⟨lt,hm.2.trans_le atLeast⟩ (shift.symm ▸ hz)).elim
    have := Set.ncard_le_ncard one
    simp [n] at this
  refine ⟨Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_
    (planeLocalStructure_aux_sectors fin ne).1),diff⟩
  · rw [sectors,ite_eq_right ne]
    exact Set.pair_subset_iff.mpr ⟨⟨_,_,left,rfl⟩,⟨_,_,right,rfl⟩⟩
  rw [Set.ncard_pair diff,← n]
  exact (planeLocalStructure_aux_sectors fin ne).2

private def planeLocalStructure_aux_near (X : Set ℂ) (q : ℂ) :=
  {O : Set Sphere | Side X O ∧ (q : Sphere) ∈ closure O}

private theorem planeLocalStructure_aux_sweep {a b : ℝ} (ab : a < b) (hr : 0 < r) :
    closure (sector p r a b) =
    (fun w : ℝ × ℝ ↦ p + w.2 • ray w.1) '' (Set.Icc a b ×ˢ Set.Icc 0 r) := by
  let f (w : ℝ × ℝ) := p + w.2 • ray w.1
  have cf : Continuous f := by unfold f ray; fun_prop
  have eq : sector p r a b = f '' (Set.Ioo a b ×ˢ Set.Ioo 0 r) := by
    ext z
    constructor
    · rintro ⟨t,ht,s,hs,rfl⟩
      exact ⟨(t,s),⟨ht,hs⟩,rfl⟩
    rintro ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩
    exact ⟨t,ht,s,hs,rfl⟩
  rw [eq]
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.image_mono (Set.prod_mono Set.Ioo_subset_Icc_self
      Set.Ioo_subset_Icc_self)) ((isCompact_Icc.prod isCompact_Icc).image cf).isClosed
  rw [← closure_Ioo ab.ne,← closure_Ioo hr.ne,← closure_prod_eq]
  exact image_closure_subset_closure_image cf

variable {X : Set ℂ} {R : Set ℂ}

private theorem planeLocalStructure_aux_face {S : Set ℂ} (conn : IsConnected S)
    (off : ∀ z ∈ S, z ∉ X) : ∃ O, Side X O ∧ liftPlane S ⊆ O := by
  have sub : liftPlane S ⊆ (liftPlane X)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact off _ hz (OnePoint.coe_injective he ▸ hw)
  obtain ⟨x,hx⟩ := conn.1.image (fun z : ℂ ↦ (z : Sphere))
  exact ⟨_,⟨x,sub hx,rfl⟩,(conn.2.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn hx sub⟩

private theorem planeLocalStructure_aux_nearPair (fin : R.Finite) (ne : R ≠ ∅)
    (eq : Metric.ball p r \ X = ⋃₀ sectors p r R)
    {S T : Set ℂ} {O U : Set Sphere} (ho : Side X O) (hu : Side X U)
    (so : liftPlane S ⊆ O) (tu : liftPlane T ⊆ U)
    (hx : x ∈ Metric.ball p r) (xs : x ∈ closure S) (xt : x ∈ closure T)
    (only : ∀ A ∈ sectors p r R, x ∈ closure A → A ⊆ S ∨ A ⊆ T) :
    planeLocalStructure_aux_near X x = {O,U} := by
  apply Set.Subset.antisymm
  · rintro W ⟨hw,hxw⟩
    let B := (fun z : ℂ ↦ (z : Sphere)) ⁻¹' W
    have h : x ∈ closure B :=
      OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage hxw
    let L := {A ∈ sectors p r R | (A ∩ B).Nonempty}
    have finite : L.Finite := (planeLocalStructure_aux_sectors fin ne).1.subset
      (fun _ h ↦ h.1)
    have inL : x ∈ closure (⋃ A ∈ L, A) := by
      apply mem_closure_iff_nhds.mpr
      intro D hd
      obtain ⟨z,⟨hz,hb⟩,hw'⟩ := mem_closure_iff_nhds.mp h _
        (inter_mem hd (Metric.isOpen_ball.mem_nhds hx))
      have off : z ∉ X := by
        obtain ⟨y,_,rfl⟩ := hw
        exact fun m ↦ connectedComponentIn_subset _ _ hw' ⟨z,m,rfl⟩
      obtain ⟨A,ha,hz'⟩ := Set.mem_sUnion.mp (eq.subset ⟨hb,off⟩)
      exact ⟨z,hz,Set.mem_iUnion₂.mpr ⟨A,⟨ha,z,hz',hw'⟩,hz'⟩⟩
    rw [finite.closure_biUnion] at inL
    obtain ⟨A,⟨ha,z,hz,hz'⟩,hx'⟩ := Set.mem_iUnion₂.mp inL
    rcases only A ha hx' with a|a
    · exact .inl (Disk.DrawingFacts.unique hw ho hz' (so ⟨_,a hz,rfl⟩))
    exact .inr (Disk.DrawingFacts.unique hw hu hz' (tu ⟨_,a hz,rfl⟩))
  exact Set.pair_subset_iff.mpr ⟨⟨ho,closure_mono so
    (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_,xs,rfl⟩)⟩,⟨hu,closure_mono tu
    (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_,xt,rfl⟩)⟩⟩

private theorem planeLocalStructure_aux_nextGap {a b c d : ℝ}
    (ab : Consecutive R a b) (cd : Consecutive R c d) (eq : ray a = ray c) :
    sector p r a b ⊆ sector p r c d := by
  have shift (t) : ray (t + (c-a)) = ray t := by
    have h : ray (c-a) = 1 := by
      apply mul_left_cancel₀ (show ray a ≠ 0 from Complex.exp_ne_zero _)
      rw [← Disk.DrawingFacts.ray_add,add_sub_cancel,mul_one,eq]
    rw [Disk.DrawingFacts.ray_add,h,mul_one]
  have lt := ab.1
  have lt' := cd.1
  have bd : b + (c-a) ≤ d := by
    by_contra! h
    exact ab.2.2.2.2 (d-(c-a)) ⟨by linarith,by linarith⟩
      (by rw [← shift (d-(c-a)),sub_add_cancel]; exact cd.2.2.2.1)
  rintro z ⟨t,⟨lo,hi⟩,s,hs,rfl⟩
  exact ⟨t+(c-a),⟨by linarith,by linarith⟩,s,hs,by rw [shift]⟩

private theorem planeLocalStructure_aux_adjacent (fin : R.Finite)
    (eq : Metric.ball p r \ X = ⋃₀ sectors p r R)
    (conn : ∀ S ∈ sectors p r R, IsConnected S) (hr : 0 < r)
    {a t b : ℝ} (at' : Consecutive R a t) (tb : Consecutive R t b) :
    ∃ O U, Side X O ∧ Side X U ∧ liftPlane (sector p r a t) ⊆ O ∧
      liftPlane (sector p r t b) ⊆ U ∧
      (∀ s ∈ Set.Ioo 0 r, planeLocalStructure_aux_near X (p + s • ray t) = {O,U}) ∧
      (sectors p r R = {sector p r a t,sector p r t b} →
        planeLocalStructure_aux_near X p = {O,U}) ∧
      (R.ncard = 1 → sector p r a t = sector p r t b ∧ O = U) := by
  have ne : R ≠ ∅ := Set.Nonempty.ne_empty ⟨_,tb.2.2.1⟩
  have face {A} (h : A ∈ sectors p r R) :=
    planeLocalStructure_aux_face (X := X) (conn A h)
      (fun _ hz ↦ (eq.symm.subset (Set.mem_sUnion.mpr ⟨_,h,hz⟩)).2)
  obtain ⟨O,ho,so⟩ := face (show sector p r a t ∈ sectors p r R by
    rw [sectors,ite_eq_right ne]; exact ⟨_,_,at',rfl⟩)
  obtain ⟨U,hu,tu⟩ := face (show sector p r t b ∈ sectors p r R by
    rw [sectors,ite_eq_right ne]; exact ⟨_,_,tb,rfl⟩)
  have lim (s : ℝ) (hs : s ∈ Set.Icc 0 r) :
      p+s • ray t ∈ closure (sector p r a t) ∧ p+s • ray t ∈ closure (sector p r t b) := by
    rw [planeLocalStructure_aux_sweep at'.1 hr,planeLocalStructure_aux_sweep tb.1 hr]
    exact ⟨⟨(t,s),⟨Set.right_mem_Icc.mpr at'.1.le,hs⟩,rfl⟩,
      ⟨(t,s),⟨Set.left_mem_Icc.mpr tb.1.le,hs⟩,rfl⟩⟩
  refine ⟨O,U,ho,hu,so,tu,?_,?_,?_⟩
  · intro s hs
    have polar := planeLocalStructure_aux_polar (p := p) hs.1 (u := ray t)
      (Complex.norm_exp_ofReal_mul_I t)
    obtain ⟨one,two⟩ := lim s (Set.Ioo_subset_Icc_self hs)
    apply planeLocalStructure_aux_nearPair fin ne eq ho hu so tu
      (Metric.mem_ball.mpr (polar.1.trans_lt hs.2)) one two
    intro A mem hit
    rw [sectors,ite_eq_right ne] at mem
    obtain ⟨u,v,uv,rfl⟩ := mem
    rw [planeLocalStructure_aux_sweep uv.1 hr] at hit
    obtain ⟨⟨w,q⟩,⟨hw,hq⟩,e⟩ := hit
    change p + q • ray w = p + s • ray t at e
    have qs : q = s := by
      simpa only [norm_smul,ray,Real.norm_of_nonneg hq.1,Real.norm_of_nonneg hs.1.le,
        Complex.norm_exp_ofReal_mul_I,mul_one] using congrArg norm (add_left_cancel e)
    subst q
    have same := smul_right_injective ℂ hs.1.ne' (add_left_cancel e)
    rcases hw.1.eq_or_lt with h|l
    · exact .inr (planeLocalStructure_aux_nextGap uv tb ((congrArg ray h).trans same))
    rcases hw.2.eq_or_lt with h|g
    · exact .inl ((Disk.DrawingFacts.gap uv at' ((congrArg ray h.symm).trans same)).2 _ _)
    exact (uv.2.2.2.2 _ ⟨l,g⟩ (same.symm ▸ tb.2.2.1)).elim
  · intro pair
    have both := lim 0 (Set.left_mem_Icc.mpr hr.le)
    simp only [zero_smul,add_zero] at both
    apply planeLocalStructure_aux_nearPair fin ne eq ho hu so tu (Metric.mem_ball_self hr)
      both.1 both.2
    rw [pair]
    rintro _ (rfl|h) _
    · exact .inl Set.Subset.rfl
    exact .inr (Set.mem_singleton_iff.mp h).subset
  intro one
  let _ : Finite ↥R := fin.to_subtype
  have same := Set.ncard_le_one_iff_subsingleton.mp one.le at'.2.2.2.1 tb.2.2.2.1
  have h := Set.Subset.antisymm ((Disk.DrawingFacts.gap at' tb same).2 p r)
    ((Disk.DrawingFacts.gap tb at' same.symm).2 p r)
  obtain ⟨z,hz⟩ := Disk.DrawingFacts.sector (p := p) at'.1 hr
  exact ⟨h,Disk.DrawingFacts.unique ho hu (so ⟨z,hz,rfl⟩) (tu ⟨z,h.subset hz,rfl⟩)⟩

private theorem planeLocalStructure_aux_smooth (com : CommonEnds Ξ)
    {s : Segment} (hs : s ∈ Ξ) (ne : s.1 ≠ s.2) (hp : p ∈ openSegment ℝ s.1 s.2) :
    directions Ξ p = {direction p s.2,-direction p s.2} ∧ (directions Ξ p).ncard = 2 := by
  obtain ⟨a,b,_,eq⟩ := planeLocalStructure_aux_open hp ne
  have mem := openSegment_subset_segment _ _ _ hp
  have h : directions Ξ p = {direction p s.2,-direction p s.2} := by
    rw [← eq]
    refine Set.Subset.antisymm ?_ (Set.pair_subset_iff.mpr
      ⟨⟨(s,s.2),⟨hs,mem,.inr rfl,b⟩,rfl⟩,⟨(s,s.1),⟨hs,mem,.inl rfl,a⟩,rfl⟩⟩)
    rintro _ ⟨⟨t,q⟩,⟨ht,hit,endpt,_⟩,rfl⟩
    have same : s = t := by
      by_contra no
      rcases com s hs t ht no with dis|⟨z,hz,e⟩
      · exact Set.disjoint_left.mp dis mem hit
      obtain rfl : p = z := e.subset ⟨mem,hit⟩
      exact hz.1.elim (fun he ↦ a he.symm) (fun he ↦ b (Eq.symm he))
    subst t
    rcases endpt with h|h
    · exact .inr (congrArg (direction p) h)
    exact .inl (congrArg (direction p) h)
  refine ⟨h,?_⟩
  rw [h,Set.ncard_pair]
  intro e
  have un := planeLocalStructure_aux_unit b
  rw [neg_eq_self.mp e.symm,norm_zero] at un
  exact zero_ne_one un

private theorem planeLocalStructure_aux_index {c : Prop} (simpC : C.Simple c)
    {i j : ℕ} (hi : i ≤ C.n) (hj : j ≤ C.n) (eq : C.w i = C.w j) :
    i = j ∨ c ∧ ((i = 0 ∧ j = C.n) ∨ (j = 0 ∧ i = C.n)) := by
  have ord (i j : ℕ) (lt : i < j) (le : j ≤ C.n) (e : C.w i = C.w j) :
      c ∧ i = 0 ∧ j = C.n := by
    by_cases adj : j = i+1
    · exact (simpC.1 i (by omega) (by rwa [adj] at e)).elim
    have right : C.w i ∈ linePart (C.step (j-1)) := by
      rw [e,linePart,PolygonalPath.step]
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)]
      exact right_mem_segment _ _ _
    rcases simpC.2 i (j-1) (by omega) (by omega) ⟨left_mem_segment ℝ _ _,right⟩ with
      ⟨e',h⟩|⟨hc,first,last,_⟩
    · rw [e'] at h
      exact (simpC.1 i (by omega) h).elim
    exact ⟨hc,first,by omega⟩
  rcases lt_trichotomy i j with lt|e|gt
  · have h := ord i j lt hj eq
    exact .inr ⟨h.1,.inl h.2⟩
  · exact .inl e
  have h := ord j i gt hi eq.symm
  exact .inr ⟨h.1,.inr h.2⟩

private theorem planeLocalStructure_aux_joint {c : Prop} (simpC : C.Simple c)
    (cl : c → C.w C.n = C.w 0) (com : CommonEnds C.parts)
    {i j : ℕ} (hi : i < C.n) (hj : j < C.n) (a : C.w i = p) (b : C.w (j+1) = p) :
    (directions C.parts p).ncard = 2 := by
  have na : C.w (i+1) ≠ p := fun he ↦ simpC.1 i hi (a.trans he.symm)
  have nb : C.w j ≠ p := fun he ↦ simpC.1 j hj (he.trans b.symm)
  let u := (C.step i,C.w (i+1))
  let v := (C.step j,C.w j)
  have pair : radiusEnds C.parts p = {u,v} := by
    apply Set.Subset.antisymm
    · rintro ⟨s,z⟩ ⟨hs,hz,he,nz⟩
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
      replace hk := Finset.mem_range.mp hk
      have bend : p ∈ C.bends := ⟨i,hi.le,a⟩
      have endpt : z = C.w k ∨ z = C.w (k+1) := he
      change z ≠ p at nz
      rcases Disk.DrawingFacts.atEnd simpC hk hz bend cl with h|h
      · have ke := planeLocalStructure_aux_index simpC hk.le hi.le (h.symm.trans a.symm)
        obtain rfl : k = i := by rcases ke with h|⟨_,h⟩ <;> omega
        exact .inl (Prod.ext rfl (endpt.resolve_left (fun e ↦ nz (e.trans h.symm))))
      have ke := planeLocalStructure_aux_index simpC hk hj (h.symm.trans b.symm)
      obtain rfl : k = j := by rcases ke with h|⟨_,h⟩ <;> omega
      exact .inr (Prod.ext rfl (endpt.resolve_right (fun e ↦ nz (e.trans h.symm))))
    apply Set.pair_subset_iff.mpr
    exact ⟨⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,
      by rw [← a]; exact left_mem_segment _ _ _,.inr rfl,na⟩,
      ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,
      by rw [← b]; exact right_mem_segment _ _ _,.inl rfl,nb⟩⟩
  have ne : u ≠ v := fun e ↦ nb ((congrArg (fun w : Segment × ℂ ↦ w.1.1) e).symm.trans a)
  rw [directions,(Set.ncard_image_iff (planeLocalStructure_aux_finite _ _)).mpr (planeLocalStructure_aux_inj com p),pair,
    Set.ncard_pair ne]

private theorem planeLocalStructure_aux_equal {Υ : PolygonalSet}
    (com : CommonEnds Υ) (nd : ∀ s ∈ Υ, s.1 ≠ s.2)
    (le : locus Ξ ⊆ locus Υ) : directions Ξ p ⊆ directions Υ p := by
  obtain ⟨r,hr,h⟩ := planeLocalStructure_aux_radial com nd p
  rintro _ ⟨a,ha,rfl⟩
  let s := min r ‖a.2-p‖
  have ps : 0 < s := lt_min hr (norm_pos_iff.mpr (sub_ne_zero.mpr ha.2.2.2))
  have small := (h s ⟨ps,min_le_left _ _⟩).1
  have mem := le (Set.mem_iUnion₂.mpr ⟨_,ha.1,planeLocalStructure_aux_on ha ps.le (min_le_right _ _)⟩)
  have polar := planeLocalStructure_aux_polar (p := p) ps (planeLocalStructure_aux_unit ha.2.2.2)
  obtain ⟨_,⟨b,hb,rfl⟩,seg⟩ := Set.mem_iUnion₂.mp
    (small.2.2.1.subset ⟨Metric.mem_closedBall.mpr polar.1.le,mem⟩)
  rw [segment_eq_image'] at seg
  obtain ⟨v,hv,he⟩ := seg
  simp only [add_sub_cancel_left,smul_smul] at he
  have vp : 0 < v := hv.1.lt_of_ne (by
    intro e
    rw [← e,zero_mul,zero_smul,add_zero] at he
    have d := polar.1
    rw [← he,dist_self] at d
    exact ps.ne d)
  have eq := (planeLocalStructure_aux_polar (p := p) (mul_pos vp ps)
    (planeLocalStructure_aux_unit hb.2.2.2)).2
  rw [he,polar.2] at eq
  exact ⟨_,hb,eq.symm⟩

private theorem planeLocalStructure_aux_atTwo (hr : 0 < r) (n : (directions Ξ p).ncard = 2)
    (eq : Metric.ball p r \ X = ⋃₀ sectors p r (directions Ξ p))
    (conn : ∀ S ∈ sectors p r (directions Ξ p), IsConnected S)
    {u} (hu : u ∈ directions Ξ p) :
    ∃ S T O U, sectors p r (directions Ξ p) = {S,T} ∧ S ≠ T ∧ Side X O ∧ Side X U ∧
      liftPlane S ⊆ O ∧ liftPlane T ⊆ U ∧ planeLocalStructure_aux_near X p = {O,U} ∧
      ∀ s ∈ Set.Ioo 0 r, planeLocalStructure_aux_near X (p+s • u) = planeLocalStructure_aux_near X p := by
  have unit : ∀ z ∈ directions Ξ p, ∃ u, ray u = z := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,(planeLocalStructure_aux_arg ha.2.2.2).symm⟩
  have fin : (directions Ξ p).Finite := (planeLocalStructure_aux_finite Ξ p).image _
  obtain ⟨t,rfl⟩ := unit _ hu
  obtain ⟨a,b,at',tb⟩ := Disk.DrawingFacts.angles fin hu
  obtain ⟨pair,ne⟩ := planeLocalStructure_aux_twoSectors (p := p) unit n hr at' tb
  obtain ⟨O,U,ho,hu,so,tu,along,center,_⟩ :=
    planeLocalStructure_aux_adjacent fin eq conn hr at' tb
  exact ⟨_,_,_,_,pair,ne,ho,hu,so,tu,center pair,fun s hs ↦ (along s hs).trans (center pair).symm⟩

private theorem planeLocalStructure_aux_curveCount (h : C.Curve) (hp : p ∈ locus C.parts) :
    (directions C.parts p).ncard = 2 := by
  have com := Disk.DrawingFacts.common h.2.2 (fun _ ↦ h.1) (fun _ ↦ h.2.1)
  by_cases bend : p ∈ C.bends
  · obtain ⟨k,hk,rfl⟩ := bend
    change k ≤ C.n at hk
    have hn := h.1
    have start : (directions C.parts (C.w 0)).ncard = 2 :=
      planeLocalStructure_aux_joint h.2.2 (fun _ ↦ h.2.1) com (i := 0) (j := C.n-1)
        (by omega) (by omega) rfl (by rw [Nat.sub_add_cancel (by omega : 1 ≤ C.n),h.2.1])
    by_cases last : k = C.n
    · rwa [last,h.2.1]
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · exact start
    exact planeLocalStructure_aux_joint h.2.2 (fun _ ↦ h.2.1) com (i := k) (j := k-1)
      (by omega) (by omega) rfl (by rw [Nat.sub_add_cancel pos])
  obtain ⟨s,hs,hit⟩ := Set.mem_iUnion₂.mp hp
  apply (planeLocalStructure_aux_smooth com hs (Disk.DrawingFacts.nonzero h.2.2 _ hs)
    (p := p) (mem_openSegment_of_ne_left_right ?_ ?_ hit)).2
  all_goals
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    replace hi := Finset.mem_range.mp hi
  · exact fun e ↦ bend ⟨i,hi.le,e⟩
  exact fun e ↦ bend ⟨i+1,hi,e⟩

private theorem planeLocalStructure_aux_sides (com : CommonEnds Ξ)
    (nd : ∀ s ∈ Ξ, s.1 ≠ s.2) (hr : 0 < r) (rad : Radial Ξ p r)
    (h : C.Curve) (eq : locus C.parts = locus Ξ) (hp : p ∈ locus Ξ) : TwoSides Ξ p r := by
  have he : directions C.parts p = directions Ξ p := Set.Subset.antisymm
    (planeLocalStructure_aux_equal com nd eq.subset)
    (planeLocalStructure_aux_equal (Disk.DrawingFacts.common h.2.2
      (fun _ ↦ h.1) (fun _ ↦ h.2.1)) (Disk.DrawingFacts.nonzero h.2.2) eq.symm.subset)
  have n := planeLocalStructure_aux_curveCount h (eq.symm.subset hp)
  rw [he] at n
  obtain ⟨u,v,_,pair⟩ := Set.ncard_eq_two.mp n
  obtain ⟨S,T,O,U,st,ne,ho,hu,so,tu,near,_⟩ := planeLocalStructure_aux_atTwo hr n
    rad.2.2.2.1 rad.2.2.2.2 (show u ∈ directions Ξ p by rw [pair]; exact .inl rfl)
  refine ⟨n,S,T,O,U,st,ne,ho,hu,?_,so,tu⟩
  have curve := planeLocalStructure_aux_curve h
  rw [eq] at curve
  obtain ⟨size,fr⟩ := Disk.jordanCurves _ curve
  obtain ⟨A,B,ab,e⟩ := Set.ncard_eq_two.mp size
  have touch (W) (hw : W ∈ Disk.components (liftPlane (locus Ξ))ᶜ) :
      W ∈ ({O,U} : Set (Set Sphere)) := by
    rw [← near]
    exact ⟨hw,frontier_subset_closure ((fr W hw).1.symm.subset ⟨p,hp,rfl⟩)⟩
  have ha := touch A (by rw [e]; exact .inl rfl)
  have hb := touch B (by rw [e]; exact .inr rfl)
  rintro rfl
  simp at ha hb
  exact ab (ha.trans hb.symm)

variable {V E : Type} {G : PlaneWall.Graph V E} {v : V → ℂ} {P : E → PolygonalPath}

private def planeLocalStructure_aux_inside (C : PolygonalPath) :=
  locus C.parts \ {C.w 0,C.w C.n}

private theorem planeLocalStructure_aux_conn {c : Prop} (h : C.Simple c) (hn : 1 ≤ C.n)
    (cl : c → C.w C.n = C.w 0) : IsPreconnected (planeLocalStructure_aux_inside C) := by
  obtain ⟨f,hf,he,h₀,h₁,inj,inj'⟩ := planeLocalStructure_aux_chain h hn cl
  have pos : 0 < (C.n : ℝ) := by exact_mod_cast hn
  have eq : f '' Set.Ioo 0 C.n = liftPlane (planeLocalStructure_aux_inside C) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      have mem := Set.Ioo_subset_Icc_self ht
      obtain ⟨z,hz,eq⟩ := he.subset ⟨_,mem,rfl⟩
      have nz : z ≠ C.w 0 := by
        intro e
        apply ht.1.ne
        exact inj (Set.left_mem_Ico.mpr pos) ⟨ht.1.le,ht.2⟩
          (h₀.trans ((congrArg (fun x : ℂ ↦ (x : Sphere)) e.symm).trans eq))
      refine ⟨z,⟨hz,fun a ↦ ?_⟩,eq⟩
      obtain e : z = C.w C.n := a.resolve_left nz
      by_cases hc : c
      · exact nz (e.trans (cl hc))
      exact ht.2.ne (inj' hc mem (Set.right_mem_Icc.mpr pos.le)
        (eq.symm.trans ((congrArg (fun x : ℂ ↦ (x : Sphere)) e).trans h₁.symm)))
    rintro _ ⟨z,⟨hz,nz⟩,rfl⟩
    obtain ⟨t,ht,ht'⟩ := he.symm.subset ⟨_,hz,rfl⟩
    refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,ht'⟩
    · rintro rfl
      exact nz (.inl (OnePoint.coe_injective (ht'.symm.trans h₀)))
    rintro rfl
    exact nz (.inr (OnePoint.coe_injective (ht'.symm.trans h₁)))
  apply OnePoint.isOpenEmbedding_coe.toIsEmbedding.toIsInducing.isPreconnected_image.mp
  change IsPreconnected (liftPlane (planeLocalStructure_aux_inside C))
  rw [← eq]
  exact isPreconnected_Ioo.image _ (hf.mono Set.Ioo_subset_Icc_self)

private theorem planeLocalStructure_aux_strict {c : Prop} (h : C.Simple c)
    (cl : c → C.w C.n = C.w 0) {i : ℕ} (hi : i < C.n)
    (hp : p ∈ openSegment ℝ (C.w i) (C.w (i+1))) : p ∈ planeLocalStructure_aux_inside C := by
  have off := planeLocalStructure_aux_nonbend h cl hi hp
  refine ⟨Disk.DrawingFacts.piece hi (openSegment_subset_segment _ _ _ hp),?_⟩
  rintro (a|b)
  · exact off ⟨0,Nat.zero_le _,a.symm⟩
  exact off ⟨_,Set.mem_Iic.mpr le_rfl,Eq.symm b⟩

variable [Fintype E]

private theorem planeLocalStructure_aux_step (P : E → PolygonalPath) (e : E) {i : ℕ}
    (hi : i < (P e).n) : (P e).step i ∈ drawingParts P :=
  Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩

private theorem planeLocalStructure_aux_locus (P : E → PolygonalPath) (e : E) :
    locus (P e).parts ⊆ locus (drawingParts P) := by
  intro z hz
  obtain ⟨s,hs,h⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨s,Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,hs⟩,h⟩

omit [Fintype E] in
private theorem planeLocalStructure_aux_off (h : Drawing G v P) {e : E}
    (hp : p ∈ planeLocalStructure_aux_inside (P e)) : p ∉ Set.range v := by
  rintro ⟨q,rfl⟩
  obtain ⟨b,rfl⟩ := (h.1.2.1 e q).mp hp.1
  apply hp.2
  cases b
  · exact .inl (h.2 e).1.symm
  exact .inr (h.2 e).2.1.symm

private theorem planeLocalStructure_aux_count (h : Drawing G v P) {e : E}
    (hp : p ∈ planeLocalStructure_aux_inside (P e)) :
    (directions (drawingParts P) p).ncard = 2 := by
  obtain ⟨_,simple,size⟩ := Disk.DrawingFacts.simple h e
  have com := Disk.DrawingFacts.common simple size (Disk.DrawingFacts.closed h e)
  have eq : directions (drawingParts P) p = directions (P e).parts p := by
    apply Set.Subset.antisymm _ (planeLocalStructure_aux_equal (Disk.DrawingFacts.parts h)
      (Disk.DrawingFacts.segments h) (planeLocalStructure_aux_locus P e))
    rintro _ ⟨⟨s,z⟩,⟨hs,hit,endpt,nz⟩,rfl⟩
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hs
    have same : e = f := by
      by_contra ne
      obtain ⟨q,_,he⟩ := h.1.2.2 e f ne ⟨hp.1,Set.mem_iUnion₂.mpr ⟨s,hf,hit⟩⟩
      exact planeLocalStructure_aux_off h hp ⟨_,he⟩
    subst f
    exact ⟨(s,z),⟨hf,hit,endpt,nz⟩,rfl⟩
  rw [eq]
  by_cases bend : p ∈ (P e).bends
  · obtain ⟨i,hi,rfl⟩ := bend
    change i ≤ (P e).n at hi
    have ni : i ≠ 0 := fun e ↦ hp.2 (.inl (congrArg _ e))
    have last : i ≠ (P e).n := fun e ↦ hp.2 (.inr (congrArg _ e))
    exact planeLocalStructure_aux_joint simple (Disk.DrawingFacts.closed h e) com
      (i := i) (j := i-1) (by omega) (by omega) rfl (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)])
  obtain ⟨s,hs,hit⟩ := Set.mem_iUnion₂.mp hp.1
  refine (planeLocalStructure_aux_smooth com hs (Disk.DrawingFacts.nonzero simple _ hs)
    (mem_openSegment_of_ne_left_right ?_ ?_ hit)).2
  all_goals
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    replace hi := Finset.mem_range.mp hi
  · exact fun he ↦ bend ⟨i,hi.le,he⟩
  exact fun he ↦ bend ⟨i+1,hi,he⟩

private theorem planeLocalStructure_aux_ball (h : Drawing G v P) (rad : Radial (drawingParts P) p r)
    (iso : ∀ u, (∀ f b, G f b ≠ u) → r < Dist.dist p (v u)) :
    Metric.ball p r \ (locus (drawingParts P) ∪ Set.range v) =
      ⋃₀ sectors p r (directions (drawingParts P) p) := by
  rw [← rad.2.2.2.1]
  refine Set.Subset.antisymm (Set.sdiff_subset_sdiff_right Set.subset_union_left) ?_
  rintro z ⟨hz,off⟩
  refine ⟨hz,?_⟩
  rintro (a|⟨q,rfl⟩)
  · exact off a
  have he : ∃ f b, G f b = q := by
    by_contra! no
    exact (iso q no).not_ge ((dist_comm _ _).trans_le (Metric.mem_ball.mp hz).le)
  obtain ⟨f,b,hb⟩ := he
  exact off (planeLocalStructure_aux_locus P f ((h.1.2.1 f q).mpr ⟨_,hb⟩))

private theorem planeLocalStructure_aux_const [Fintype V] (h : Drawing G v P) {e : E}
    (hp : p ∈ planeLocalStructure_aux_inside (P e)) (hx : x ∈ planeLocalStructure_aux_inside (P e)) :
    planeLocalStructure_aux_near (locus (drawingParts P) ∪ Set.range v) p =
    planeLocalStructure_aux_near (locus (drawingParts P) ∪ Set.range v) x := by
  let A := planeLocalStructure_aux_inside (P e)
  let X := locus (drawingParts P) ∪ Set.range v
  let F := fun y : A ↦ planeLocalStructure_aux_near X y.val
  have pre := planeLocalStructure_aux_conn (Disk.DrawingFacts.simple h e).2.1
    (Disk.DrawingFacts.simple h e).1 (Disk.DrawingFacts.closed h e)
  let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp pre
  suffices IsLocallyConstant F from this.apply_eq_of_preconnectedSpace ⟨_,hp⟩ ⟨_,hx⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨r,hr,rad⟩ := planeLocalStructure_aux_radial (Disk.DrawingFacts.parts h)
    (Disk.DrawingFacts.segments h) y.val
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Set.finite_range v).isClosed.isOpen_compl.mem_nhds (planeLocalStructure_aux_off h y.property))
  let s := min r δ
  have pos : 0 < s := lt_min hr hδ
  have iso (u) (_ : ∀ f b, G f b ≠ u) : s < Dist.dist y.val (v u) := by
    by_contra! le
    rw [dist_comm] at le
    exact sub (Metric.mem_closedBall.mpr (le.trans (min_le_right _ _))) ⟨u,rfl⟩
  have rad := (rad s ⟨pos,min_le_left _ _⟩).1
  have eq := planeLocalStructure_aux_ball h rad iso
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds y.val pos)] with w hw
  by_cases same : w = y
  · rw [same]
  have mem : w.val ∈ Metric.ball y.val s := hw
  obtain ⟨_,⟨a,ha,rfl⟩,seg⟩ := Set.mem_iUnion₂.mp (rad.2.2.1.subset
    ⟨Metric.ball_subset_closedBall mem,planeLocalStructure_aux_locus _ _ w.property.1⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,along⟩ := planeLocalStructure_aux_atTwo pos
    (planeLocalStructure_aux_count h y.property) eq rad.2.2.2.2
    (show direction y.val a.2 ∈ directions (drawingParts P) y.val from ⟨_,ha,rfl⟩)
  rw [segment_eq_image'] at seg
  obtain ⟨t,ht,he⟩ := seg
  simp only [add_sub_cancel_left,smul_smul] at he
  have pt : 0 < t := ht.1.lt_of_ne (fun et ↦ same (Subtype.ext
    (by simpa [← et] using he.symm)))
  have lt := (planeLocalStructure_aux_polar (p := y.val) (mul_pos pt pos)
    (planeLocalStructure_aux_unit ha.2.2.2)).1
  rw [he] at lt
  change planeLocalStructure_aux_near X w.val = _
  rw [← he]
  exact along _ ⟨mul_pos pt pos,lt.symm.trans_lt (Metric.mem_ball.mp mem)⟩

private def planeLocalStructure_aux_inc (C : PolygonalPath) (b : Bool) : Segment × ℂ :=
  if b then (C.step (C.n-1),C.w (C.n-1)) else (C.step 0,C.w 1)

private theorem planeLocalStructure_aux_end (h : Drawing G v P) {e : E} {b : Bool} {q : V}
    (eq : G e b = q) :
    planeLocalStructure_aux_inc (P e) b ∈ radiusEnds (drawingParts P) (v q) ∧
    direction (v q) (planeLocalStructure_aux_inc (P e) b).2 = endRay (P e) b := by
  subst q
  obtain ⟨hn,simpC,_⟩ := Disk.DrawingFacts.simple h e
  have last : (P e).n-1 < (P e).n := by omega
  cases b
  · rw [← (h.2 e).1]
    exact ⟨⟨planeLocalStructure_aux_step P e hn,left_mem_segment _ _ _,.inr rfl,
      (simpC.1 0 hn).symm⟩,rfl⟩
  rw [← (h.2 e).2.1]
  have n := simpC.1 _ last
  rw [Nat.sub_add_cancel hn] at n
  refine ⟨⟨planeLocalStructure_aux_step P e last,?_,.inl rfl,n⟩,rfl⟩
  simpa only [planeLocalStructure_aux_inc,ite_true,PolygonalPath.step,linePart,Nat.sub_add_cancel hn]
    using right_mem_segment ℝ ((P e).w ((P e).n-1)) ((P e).w (P e).n)

omit [Fintype E] in
private theorem planeLocalStructure_aux_incStep (h : Drawing G v P) (e : E) (b : Bool) :
    ∃ i < (P e).n, (planeLocalStructure_aux_inc (P e) b).1 = (P e).step i := by
  have hn := (Disk.DrawingFacts.simple h e).1
  cases b
  · exact ⟨0,hn,rfl⟩
  exact ⟨(P e).n-1,by omega,rfl⟩

private theorem planeLocalStructure_aux_bij (h : Drawing G v P) (q : V) :
    Set.BijOn (fun eb : E × Bool ↦ endRay (P eb.1) eb.2) {eb | G eb.1 eb.2 = q}
      (directions (drawingParts P) (v q)) := by
  refine ⟨fun eb he ↦ ⟨_,(planeLocalStructure_aux_end h he).1,
    (planeLocalStructure_aux_end h he).2⟩,?_,?_⟩
  · rintro ⟨e,b⟩ he ⟨f,d⟩ hf eq
    change G e b = q at he
    change G f d = q at hf
    obtain ⟨a,a'⟩ := planeLocalStructure_aux_end h he
    obtain ⟨c,c'⟩ := planeLocalStructure_aux_end h hf
    have same := planeLocalStructure_aux_inj (Disk.DrawingFacts.parts h) _ a c
      (a'.trans (eq.trans c'.symm))
    have steps := congrArg Prod.fst same
    obtain ⟨i,hi,ei⟩ := planeLocalStructure_aux_incStep h e b
    obtain ⟨j,hj,fj⟩ := planeLocalStructure_aux_incStep h f d
    rw [ei,fj] at steps
    have ef : e = f := by
      by_contra ne
      have mid := midpoint_mem_openSegment (𝕜 := ℝ) ((P e).w i) ((P e).w (i+1))
      have m : midpoint ℝ ((P e).w i) ((P e).w (i+1)) ∈ linePart ((P e).step i) :=
        openSegment_subset_segment _ _ _ mid
      have inside := planeLocalStructure_aux_strict (Disk.DrawingFacts.simple h e).2.1
        (Disk.DrawingFacts.closed h e) hi mid
      obtain ⟨_,_,eq⟩ := h.1.2.2 e f ne
        ⟨inside.1,Disk.DrawingFacts.piece hj (by rwa [← steps])⟩
      exact planeLocalStructure_aux_off h inside ⟨_,eq⟩
    subst f
    suffices b = d from Prod.ext rfl this
    have no : planeLocalStructure_aux_inc (P e) false ≠ planeLocalStructure_aux_inc (P e) true := by
      intro e'
      have eq := congrArg (fun w : Segment × ℂ ↦ w.1.1) e'
      change (P e).w 0 = (P e).w ((P e).n-1) at eq
      have hn := (Disk.DrawingFacts.simple h e).1
      have endpt := congrArg (fun w : Segment × ℂ ↦ w.2) e'
      change (P e).w 1 = (P e).w ((P e).n-1) at endpt
      exact (Disk.DrawingFacts.simple h e).2.1.1 0 hn (eq.trans endpt.symm)
    cases b <;> cases d <;> first | rfl | exact (no same).elim | exact (no same.symm).elim
  rintro _ ⟨⟨s,z⟩,⟨hs,hit,ends,nz⟩,rfl⟩
  obtain ⟨e,_,hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  replace hi := Finset.mem_range.mp hi
  obtain ⟨hn,simpC,_⟩ := Disk.DrawingFacts.simple h e
  have mem := (h.1.2.1 e q).mp (Disk.DrawingFacts.piece hi hit)
  have bd := Disk.DrawingFacts.bend h e mem
  have endpoint : z = (P e).w i ∨ z = (P e).w (i+1) := ends
  change z ≠ v q at nz
  obtain ⟨k,hk,eq⟩ := bd
  change k ≤ (P e).n at hk
  have ext : v q = (P e).w 0 ∨ v q = (P e).w (P e).n := by
    obtain ⟨b,rfl⟩ := mem
    cases b
    · exact .inl (h.2 e).1.symm
    exact .inr (h.2 e).2.1.symm
  rcases Disk.DrawingFacts.atEnd simpC hi hit ⟨k,hk,eq⟩
    (Disk.DrawingFacts.closed h e) with start|last
  · have first : i = 0 := by
      rcases ext with l|r
      · have := planeLocalStructure_aux_index simpC hi.le (Nat.zero_le _) (start.symm.trans l)
        omega
      have := planeLocalStructure_aux_index simpC hi.le le_rfl (start.symm.trans r)
      omega
    subst i
    have e' := h.1.1 ((h.2 e).1.symm.trans start.symm)
    obtain rfl := endpoint.resolve_left (fun he ↦ nz (he.trans start.symm))
    exact ⟨(e,false),e',(planeLocalStructure_aux_end h e').2.symm⟩
  have final : i+1 = (P e).n := by
    rcases ext with l|r
    · have := planeLocalStructure_aux_index simpC hi (Nat.zero_le _) (last.symm.trans l)
      omega
    have := planeLocalStructure_aux_index simpC hi le_rfl (last.symm.trans r)
    omega
  have e' := h.1.1 ((h.2 e).2.1.symm.trans ((congrArg (P e).w final.symm).trans last.symm))
  obtain rfl := endpoint.resolve_right (fun he ↦ nz (he.trans last.symm))
  refine ⟨(e,true),e',?_⟩
  change endRay (P e) true = direction (v q) ((P e).w i)
  rw [← (planeLocalStructure_aux_end h e').2]
  simp [planeLocalStructure_aux_inc,show (P e).n-1 = i by omega]

private theorem planeLocalStructure_aux_into (h : Drawing G v P) {e : E} {b : Bool} {q : V}
    (eq : G e b = q) (hr : 0 < r) :
    ∃ s ∈ Set.Ioo 0 r, v q + s • endRay (P e) b ∈ planeLocalStructure_aux_inside (P e) := by
  let a := planeLocalStructure_aux_inc (P e) b
  obtain ⟨ha,dir⟩ := planeLocalStructure_aux_end h eq
  obtain ⟨i,hi,step⟩ := planeLocalStructure_aux_incStep h e b
  obtain ⟨s,hs⟩ := exists_between (lt_min hr (norm_pos_iff.mpr (sub_ne_zero.mpr ha.2.2.2)))
  obtain ⟨sr,lim⟩ := lt_min_iff.mp hs.2
  refine ⟨s,⟨hs.1,sr⟩,?_⟩
  rw [← dir]
  have hit := planeLocalStructure_aux_on ha hs.1.le lim.le
  rw [step] at hit
  have dist := (planeLocalStructure_aux_polar (p := v q) hs.1
    (planeLocalStructure_aux_unit ha.2.2.2)).1
  have off {z : ℂ} (hz : z = v q ∨ z = a.2) : z ≠ v q + s • direction (v q) a.2 := by
    intro same
    rw [← same] at dist
    rcases hz with rfl|rfl
    · rw [dist_self] at dist
      exact hs.1.ne dist
    rw [dist_eq_norm] at dist
    exact lim.ne dist.symm
  have ends : (a.1.1 = v q ∨ a.1.1 = a.2) ∧ (a.1.2 = v q ∨ a.1.2 = a.2) := by
    have hn := (Disk.DrawingFacts.simple h e).1
    subst q
    cases b
    · exact ⟨.inl (h.2 e).1,.inr rfl⟩
    exact ⟨.inr rfl,.inl (by simpa [a,planeLocalStructure_aux_inc,PolygonalPath.step,Nat.sub_add_cancel hn] using (h.2 e).2.1)⟩
  change a.1 = _ at step
  rw [step] at ends
  exact planeLocalStructure_aux_strict (Disk.DrawingFacts.simple h e).2.1
    (Disk.DrawingFacts.closed h e) hi (mem_openSegment_of_ne_left_right (off ends.1) (off ends.2) hit)

private theorem planeLocalStructure_aux_drawing [Fintype V] (h : Drawing G v P) :
    ∃ faces, EdgeSides G v P faces ∧ VertexSectors G v P faces := by
  let X := locus (drawingParts P) ∪ Set.range v
  let mid := fun e ↦ midpoint ℝ ((P e).w 0) ((P e).w 1)
  let F := fun e ↦ planeLocalStructure_aux_near X (mid e)
  have face (e) {z} (hz : z ∈ planeLocalStructure_aux_inside (P e)) :
      F e = planeLocalStructure_aux_near X z :=
    planeLocalStructure_aux_const h (planeLocalStructure_aux_strict
      (Disk.DrawingFacts.simple h e).2.1 (Disk.DrawingFacts.closed h e)
      (i := 0) (Disk.DrawingFacts.simple h e).1 (midpoint_mem_openSegment _ _)) hz
  refine ⟨F,?_,?_⟩
  · rintro e p ⟨hp,nb⟩ r hr rad iso
    obtain ⟨s,hs,hit⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    replace hi := Finset.mem_range.mp hi
    have openSeg := mem_openSegment_of_ne_left_right
      (show (P e).w i ≠ p from fun he ↦ nb ⟨i,hi.le,he⟩)
      (show (P e).w (i+1) ≠ p from fun he ↦ nb ⟨i+1,hi,he⟩) hit
    have inside := planeLocalStructure_aux_strict (Disk.DrawingFacts.simple h e).2.1
      (Disk.DrawingFacts.closed h e) hi openSeg
    obtain ⟨pair,n⟩ := planeLocalStructure_aux_smooth (Disk.DrawingFacts.parts h)
      (planeLocalStructure_aux_step P e hi) ((Disk.DrawingFacts.simple h e).2.1.1 i hi) openSeg
    have hu : direction p ((P e).w (i+1)) ∈ directions (drawingParts P) p := by
      rw [pair]; exact .inl rfl
    obtain ⟨S,T,O,U,st,ne,ho,hu,so,tu,nr,_⟩ := planeLocalStructure_aux_atTwo hr n
      (planeLocalStructure_aux_ball h rad iso) rad.2.2.2.2 hu
    exact ⟨S,T,O,U,⟨_,pair⟩,st,ne,ho,hu,so,tu,(face e inside).trans nr⟩
  intro q _
  refine ⟨planeLocalStructure_aux_bij h q,?_⟩
  intro r hr rad iso
  have eq := planeLocalStructure_aux_ball h rad iso
  constructor
  · intro S hs
    exact planeLocalStructure_aux_face (rad.2.2.2.2 S hs)
      fun _ hz ↦ (eq.symm.subset (Set.mem_sUnion.mpr ⟨_,hs,hz⟩)).2
  intro e b he a t c at' tc rayEq
  obtain ⟨O,U,ho,hu,so,tu,near,_,one⟩ :=
    planeLocalStructure_aux_adjacent ((planeLocalStructure_aux_finite _ _).image _) eq
      rad.2.2.2.2 hr at' tc
  obtain ⟨s,hs,inside⟩ := planeLocalStructure_aux_into h he hr
  rw [← rayEq] at inside
  exact ⟨O,U,ho,hu,(face e inside).trans (near s hs),so,tu,one⟩

end

/-- Lemma D.10 (Local structure). In a sufficiently small disk the set consists
of distinct radii, each contained in its incident segment. The intervening sectors
are connected and, for a closed curve, lie on opposite sides. In a drawing the two
faces along an edge are constant as an unordered pair and occur next to each of its ends.

`PolygonalSet` stores endpoint pairs. In `PolygonalPath.parts`, equal consecutive bends
give a singleton segment. Parts (1) and (2) require distinct endpoints explicitly.
For the drawing in (3) and (4), `PolygonalPath.Simple` requires them on each arc or loop. -/
theorem planeLocalStructure :
    (∀ (Ξ : PolygonalSet) (p : ℂ), CommonEnds Ξ → (∀ s ∈ Ξ, s.1 ≠ s.2) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioc 0 r₀, Radial Ξ p r ∧
        (∀ a ∈ radiusEnds Ξ p, p + r • direction p a.2 ∈ linePart a.1) ∧
        ((∃ P : PolygonalPath, P.Curve ∧ locus P.parts = locus Ξ) → p ∈ locus Ξ →
          TwoSides Ξ p r)) ∧
    (∀ {V E : Type} [Fintype V] [Fintype E] (G : PlaneWall.Graph V E) (v : V → ℂ)
      (P : E → PolygonalPath), Drawing G v P →
      ∃ faces, EdgeSides G v P faces ∧ VertexSectors G v P faces) := by
  constructor
  · intro Ξ p com nd
    obtain ⟨r,hr,h⟩ := planeLocalStructure_aux_radial com nd p
    refine ⟨r,hr,fun s hs ↦ ⟨(h _ hs).1,(h _ hs).2,?_⟩⟩
    rintro ⟨C,hC,eq⟩ hp
    exact planeLocalStructure_aux_sides com nd hs.1 (h _ hs).1 hC eq hp
  exact fun _ _ _ h ↦ planeLocalStructure_aux_drawing h

end GroupOptimization.DeltaModularIP
end
