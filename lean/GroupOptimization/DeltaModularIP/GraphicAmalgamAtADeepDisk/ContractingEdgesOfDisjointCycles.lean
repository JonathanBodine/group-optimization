import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ContractingEdgesOfDisjointCyclesHelpers
import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ThickeningArcsHelpers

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
local notation "σ₀" => contractingEdgesOfDisjointCycles_aux_slide

private theorem contractingEdgesOfDisjointCycles_aux_touch {r x y : ℝ} (hr : 0 < r)
    (move : σ₀ r y x ≠ x) :
    -1 < r*x ∧ x < 1 ∧ 2*(r*|y|) < 1 ∧ r*|y| / 2 < 1-x := by
  have h : x < σ₀ r y x := lt_of_le_of_ne (le_max_left x _) (Ne.symm move)
  unfold contractingEdgesOfDisjointCycles_aux_slide at h
  rw [lt_max_iff,lt_min_iff,lt_min_iff] at h
  obtain ⟨⟨a,b⟩,c⟩ := h.resolve_left (lt_irrefl _)
  have nn := mul_nonneg hr.le (abs_nonneg y)
  have one : x < 1 := by
    by_contra! bad
    nlinarith
  exact ⟨by linarith,one,by linarith,by nlinarith⟩

private theorem contractingEdgesOfDisjointCycles_aux_slideEq {r y x z : ℝ} (hr : 0 < r)
    (eq : σ₀ r y x = σ₀ r y z) (ne : x ≠ z) :
    y = 0 ∧ x ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : y = 0 := by
    by_contra ny
    have pos := mul_pos hr (abs_pos.mpr ny)
    have strict : StrictMono (σ₀ r y) := by
      intro a b lt
      unfold contractingEdgesOfDisjointCycles_aux_slide
      exact max_lt_max lt (min_lt_min (min_lt_min (by nlinarith) (by linarith))
        (by nlinarith))
    exact ne (strict.injective eq)
  subst y
  have order (a b : ℝ) (lt : a < b) (e : σ₀ r 0 a = σ₀ r 0 b) :
      0 ≤ a ∧ b ≤ 1 := by
    simp only [contractingEdgesOfDisjointCycles_aux_slide,abs_zero,mul_zero,zero_mul,
      sub_zero,add_zero] at e
    constructor
    · by_contra! neg
      have h : min (a+1+r*a) (a+1) < (1 : ℝ) :=
        (min_le_right ..).trans_lt (by linarith)
      exact (max_lt_max lt (min_lt_min_left_iff.mpr ⟨
        min_lt_min (show a+1+r*a < b+1+r*b by nlinarith)
          (show a+1 < b+1 by linarith),h⟩)).ne e
    by_contra! large
    have le : min (min (a+1+r*a) (a+1)) 1 < b := (min_le_right ..).trans_lt large
    exact (lt_of_lt_of_le (max_lt lt le) (le_max_left ..)).ne e
  refine ⟨rfl,?_⟩
  rcases lt_or_gt_of_ne ne with h | h
  · obtain ⟨l,u⟩ := order x z h eq
    exact ⟨⟨l,h.le.trans u⟩,l.trans h.le,u⟩
  obtain ⟨l,u⟩ := order z x h eq.symm
  exact ⟨⟨l.trans h.le,u⟩,l,h.le.trans u⟩

private theorem contractingEdgesOfDisjointCycles_aux_slideOn {r x : ℝ} (hr : 0 < r)
    (mem : x ∈ Set.Icc (0 : ℝ) 1) : σ₀ r 0 x = 1 := by
  simp only [contractingEdgesOfDisjointCycles_aux_slide,abs_zero,mul_zero,zero_mul,
    sub_zero,add_zero]
  rw [min_eq_right (le_min (by nlinarith [mem.1]) (by linarith [mem.1])),max_eq_right mem.2]

private theorem contractingEdgesOfDisjointCycles_aux_slideOnto {r : ℝ} (hr : 0 < r)
    (x y : ℝ) : ∃ a : ℝ, σ₀ r y a = x := by
  have low : σ₀ r y (x-1) ≤ x := by
    apply max_le (by linarith)
    exact (min_le_left ..).trans ((min_le_right ..).trans
      (by linarith [mul_nonneg hr.le (abs_nonneg y)]))
  have c : Continuous (σ₀ r y) := by
    unfold contractingEdgesOfDisjointCycles_aux_slide
    fun_prop
  obtain ⟨a,_,h⟩ := intermediate_value_Icc (by linarith : x-1 ≤ x) c.continuousOn
    (show x ∈ Set.Icc _ _ from ⟨low,show x ≤ σ₀ r y x from le_max_left ..⟩)
  exact ⟨a,h⟩

open Filter
local notation "μ₀" => contractingEdgesOfDisjointCycles_aux_move

private theorem contractingEdgesOfDisjointCycles_aux_moveEq (g : Plane ≃ᵃ[ℝ] Plane)
    {r : ℝ} (z : Plane) : μ₀ g r z = z ↔ σ₀ r (g z).2 (g z).1 = (g z).1 := by
  rw [contractingEdgesOfDisjointCycles_aux_move,g.symm_apply_eq]
  exact ⟨congrArg Prod.fst,fun h ↦ Prod.ext h rfl⟩

private theorem contractingEdgesOfDisjointCycles_aux_cont (g : Plane ≃ᵃ[ℝ] Plane)
    {r : ℝ} (hr : 1 ≤ r) : Continuous (OnePoint.map (μ₀ g r)) := by
  have cg : Continuous g := (AffineEquiv.toContinuousAffineEquiv g).continuous
  have cs : Continuous g.symm := (AffineEquiv.toContinuousAffineEquiv g.symm).continuous
  have cf : Continuous (μ₀ g r) := by
    unfold contractingEdgesOfDisjointCycles_aux_move contractingEdgesOfDisjointCycles_aux_slide
    fun_prop
  rw [continuous_iff_continuousAt,OnePoint.forall]
  refine ⟨?_,fun z ↦ OnePoint.continuousAt_coe.mpr (OnePoint.continuous_coe.comp cf).continuousAt⟩
  let B := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have closed : IsClosed (ιₚ '' (g.symm '' B)) :=
    ((hB.image cs).image OnePoint.continuous_coe).isClosed
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [closed.isOpen_compl.mem_nhds (show (OnePoint.infty : Sphere) ∈ (ιₚ '' (g.symm '' B))ᶜ from
    OnePoint.infty_notMem_image_coe)] with z hz
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have eq : μ₀ g r z = z := by
      rw [contractingEdgesOfDisjointCycles_aux_moveEq]
      by_contra h
      obtain ⟨l,u,b,_⟩ := contractingEdgesOfDisjointCycles_aux_touch (by linarith : 0 < r) h
      have a := abs_nonneg (g z).2
      apply hz
      refine ⟨_,⟨g z,⟨⟨?_,u.le⟩,?_⟩,g.symm_apply_apply _⟩,rfl⟩
      · by_contra! bad
        nlinarith
      exact abs_le.mp (by nlinarith)
    simp [eq]

private theorem contractingEdgesOfDisjointCycles_aux_near (g : Plane ≃ᵃ[ℝ] Plane)
    {p q : Plane} (hp : g p = 0) (hq : g q = e₁)
    {U : Set Sphere} (hu : IsOpen U) (sub : straight p q ⊆ U) :
    ∀ᶠ r : ℝ in atTop, ∀ x ∉ U, OnePoint.map (μ₀ g r) x = x := by
  let T (z : Plane) := ιₚ (g.symm z)
  have ct : Continuous T := OnePoint.continuous_coe.comp
    (AffineEquiv.toContinuousAffineEquiv g.symm).continuous
  have hits : Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ T ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨hx,(hy : y = 0)⟩
    subst y
    apply sub
    refine ⟨g.symm (x,0),?_,rfl⟩
    apply g.injective.mem_set_image.mp
    rw [g.apply_symm_apply]
    change _ ∈ g.toAffineMap '' segment ℝ p q
    rw [image_segment]
    change _ ∈ segment ℝ (g p) (g q)
    rw [hp,hq,thickeningArcs_aux_segments.1]
    exact ⟨hx.1,hx.2,rfl⟩
  obtain ⟨L,W,ol,ow,il,iw,hw⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hu.preimage ct) hits
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp (ol.inter ow) 0 ⟨il (by simp),iw rfl⟩
  filter_upwards [eventually_gt_atTop (1/ε)] with r hr
  have rp : 0 < r := lt_trans (by positivity) hr
  have large : 1 < r*ε := (div_lt_iff₀ pos).mp hr
  intro z hz
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have eq : μ₀ g r z = z := by
      rw [contractingEdgesOfDisjointCycles_aux_moveEq]
      by_contra h
      obtain ⟨l,u,b,_⟩ := contractingEdgesOfDisjointCycles_aux_touch rp h
      have h₁ : (g z).1 ∈ L := by
        rcases le_total 0 (g z).1 with h | h
        · exact il ⟨h,u.le⟩
        apply fun h ↦ (ball h).1
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos h]
        exact lt_of_mul_lt_mul_left (by linarith : r * (-(g z).1) < r * ε) rp.le
      have h₂ : (g z).2 ∈ W := by
        apply fun h ↦ (ball h).2
        rw [Metric.mem_ball,Real.dist_eq,sub_zero]
        exact lt_of_mul_lt_mul_left (by linarith : r * |(g z).2| < r * ε) rp.le
      have he : T (g z) ∈ U := @hw (g z) ⟨h₁,h₂⟩
      exact hz (by simpa [T] using he)
    simp [eq]

private theorem contractingEdgesOfDisjointCycles_aux_radial {x y r d t : ℝ}
    (pos : 0 < r) (small : 2*x ≤ r*|y|) (hd : d = max (-(r*x)) (2*(r*|y|)))
    (ht : 0 ≤ t) :
    σ₀ r (t*y) (t*x) = max (t*x) (t*x+1-t*d) := by
  let a := t*x
  let b := r*|t*y|
  have nn : 0 ≤ b := mul_nonneg pos.le (abs_nonneg _)
  have upper : 2*a ≤ b := by
    unfold a b
    rw [abs_mul,abs_of_nonneg ht,mul_left_comm r t]
    linarith [mul_le_mul_of_nonneg_left small ht]
  have eq : min (a+1+r*a) (a+1-2*b) = a+1-t*d := by
    have rev : Antitone (fun z : ℝ ↦ a+1-z) := fun _ _ h ↦ sub_le_sub_left h _
    rw [hd,mul_max_of_nonneg _ _ ht, show ∀ u v, a+1-max u v = min (a+1-u) (a+1-v) from fun _ _ ↦ rev.map_max]
    unfold a b
    rw [abs_mul,abs_of_nonneg ht]
    congr 1 <;> ring
  change max a (min (min (a+1+r*a) (a+1-2*b)) (1+b*(a-1-1/2))) = max a (a+1-t*d)
  rw [eq]
  have h : a+1-t*d ≤ a+1-2*b := eq ▸ min_le_right _ _
  rcases le_total (a+1-t*d) a with le | ge
  · rw [max_eq_left le,max_eq_left ((min_le_left ..).trans le)]
  have le : a+1-t*d ≤ 1+b*(a-1-1/2) := by
    have hb : 0 ≤ 1-b := by linarith
    nlinarith [mul_le_mul_of_nonneg_right upper hb]
  rw [min_eq_left le]

private theorem contractingEdgesOfDisjointCycles_aux_affineRay {p q u : Plane}
    {g : Plane ≃ᵃ[ℝ] Plane} (hp : g p = 0) (hq : g q = e₁)
    {r d : ℝ} (pos : 0 < r) (small : 2*(g u).1 ≤ r*|(g u).2|)
    (hd : d = max (-(r*(g u).1)) (2*(r*|(g u).2|))) (large : 1 ≤ d) :
    let b := AffineMap.lineMap p u d⁻¹
    (μ₀ g r) '' segment ℝ p u = segment ℝ q b ∪ segment ℝ b u := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p u
  let b := f d⁻¹
  have dp : 0 < d := by linarith
  have loc : d⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ large⟩
  have val (t : ℝ) : g (f t) = (t*(g u).1,t*(g u).2) := by
    rw [show f = _ from (rfl : f = AffineMap.lineMap p u),AffineEquiv.apply_lineMap,hp]
    simp [AffineMap.lineMap_apply_module,Prod.ext_iff]
  have map (t : ℝ) (ht : 0 ≤ t) :
      g (μ₀ g r (f t)) =
        (max (t*(g u).1) (t*(g u).1+1-t*d),t*(g u).2) := by
    rw [contractingEdgesOfDisjointCycles_aux_move,g.apply_symm_apply,val]
    exact Prod.ext (contractingEdgesOfDisjointCycles_aux_radial pos small hd ht) rfl
  have before (t : ℝ) (ht : t ∈ Set.Icc 0 d⁻¹) :
      μ₀ g r (f t) = AffineMap.lineMap q b (t*d) := by
    have le : t*d ≤ 1 := by simpa [dp.ne'] using mul_le_mul_of_nonneg_right ht.2 dp.le
    apply g.injective
    rw [map t ht.1,max_eq_right (by linarith),AffineEquiv.apply_lineMap,hq,
      show g b = _ from val d⁻¹,AffineMap.lineMap_apply_module]
    ext <;> simp <;> field_simp
    ring
  have after (t : ℝ) (ht : t ∈ Set.Icc d⁻¹ 1) : μ₀ g r (f t) = f t := by
    have ge : 1 ≤ t*d := by simpa [dp.ne'] using mul_le_mul_of_nonneg_right ht.1 dp.le
    apply g.injective
    rw [map t (loc.1.trans ht.1),max_eq_left (by linarith),val]
  have left : (μ₀ g r ∘ f) '' Set.Icc 0 d⁻¹ = segment ℝ q b := by
    rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t*d,⟨mul_nonneg ht.1 dp.le,by
        simpa [dp.ne'] using mul_le_mul_of_nonneg_right ht.2 dp.le⟩,(before t ht).symm⟩
    rintro ⟨t,ht,rfl⟩
    have mem : t*d⁻¹ ∈ Set.Icc (0 : ℝ) d⁻¹ := ⟨mul_nonneg ht.1 loc.1,by
      simpa using mul_le_mul_of_nonneg_right ht.2 loc.1⟩
    exact ⟨_,mem,(before _ mem).trans (by rw [mul_assoc,inv_mul_cancel₀ dp.ne',mul_one])⟩
  have right : (μ₀ g r ∘ f) '' Set.Icc d⁻¹ 1 = segment ℝ b u := by
    have he : Set.EqOn (μ₀ g r ∘ f) f (Set.Icc d⁻¹ 1) := after
    rw [Set.image_congr he,← segment_eq_Icc loc.2,image_segment]
    simp [b,f]
  change _ = segment ℝ q b ∪ segment ℝ b u
  rw [segment_eq_image_lineMap,← Set.image_comp,← Set.Icc_union_Icc_eq_Icc loc.1 loc.2,
    Set.image_union,left,right]

local notation "Flat" => contractingEdgesOfDisjointCycles_aux_flat

private theorem contractingEdgesOfDisjointCycles_aux_finite {I : Type} (M : I → Set Sphere)
    {J : Set I} (fin : J.Finite) (h : ∀ i ∈ J, Flat (M i)) : Flat (⋃ i ∈ J, M i) := by
  induction J,fin using Set.Finite.induction_on with
  | empty => rw [Set.biUnion_empty]; exact .empty
  | @insert a S _ _ ih =>
    rw [Set.biUnion_insert]
    exact .union (h a (.inl rfl)) (ih (fun i hi ↦ h i (.inr hi)))

private theorem contractingEdgesOfDisjointCycles_aux_all {I : Type} [Finite I]
    (M : I → Set Sphere) (h : ∀ i, Flat (M i)) : Flat (⋃ i, M i) := by
  simpa using contractingEdgesOfDisjointCycles_aux_finite M Set.finite_univ (fun i _ ↦ h i)

private theorem contractingEdgesOfDisjointCycles_aux_edges (δ : Drawing Γ) (e : E) :
    Flat (δ.edge e) := by
  have shape := δ.shape e
  split at shape
  · obtain ⟨_,_,_,he,_⟩ := shape.1
    rw [he]
    exact contractingEdgesOfDisjointCycles_aux_all _ (fun _ ↦ .line ..)
  obtain ⟨_,_,_,_,_,he,_⟩ := shape
  rw [he]
  exact contractingEdgesOfDisjointCycles_aux_all _ (fun _ ↦ .line ..)

private theorem contractingEdgesOfDisjointCycles_aux_end {p q u : Plane}
    {g : Plane ≃ᵃ[ℝ] Plane} (hp : g p = 0) (hq : g q = e₁)
    (meet : straight p q ∩ straight q u ⊆ {↑q}) :
    ∀ᶠ r : ℝ in atTop, ∀ x ∈ straight q u, OnePoint.map (μ₀ g r) x = x := by
  have bound : ∀ᶠ r : ℝ in atTop, 2*(1-(g u).1) ≤ r*|(g u).2| := by
    by_cases h : (g u).2 = 0
    · have ge : 1 ≤ (g u).1 := by
        by_contra! bad
        let k := max 0 (g u).1
        have l : k < 1 := max_lt zero_lt_one bad
        have h₁ : (k,0) ∈ segment ℝ (g p) (g q) := by
          rw [hp,hq,thickeningArcs_aux_segments.1]
          exact ⟨le_max_left ..,l.le,rfl⟩
        have h₂ : (k,0) ∈ segment ℝ (g q) (g u) := by
          let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap 0 e₁
          have val (t : ℝ) : f t = (t,0) := by simp [f,AffineMap.lineMap_apply_module]
          have aux : (k,0) ∈ f '' segment ℝ 1 (g u).1 := by
            rw [segment_symm,segment_eq_Icc bad.le]
            exact ⟨k,⟨le_max_right ..,l.le⟩,val k⟩
          rw [image_segment,val,val,show ((g u).1,(0:ℝ)) = g u from Prod.ext rfl h.symm] at aux
          rw [hq]
          exact aux
        have back (a b : Plane) (he : (k,0) ∈ segment ℝ (g a) (g b)) :
            ιₚ (g.symm (k,0)) ∈ straight a b := by
          refine ⟨_,g.injective.mem_set_image.mp ?_,rfl⟩
          rw [g.apply_symm_apply]
          exact (image_segment ℝ g.toAffineMap a b).symm.subset he
        have eq : g.symm (k,0) = q := OnePoint.coe_injective
          (Set.mem_singleton_iff.mp (meet ⟨back p q h₁,back q u h₂⟩))
        exact l.ne (congrArg Prod.fst ((g.symm_apply_eq.mp eq).trans hq))
      exact Eventually.of_forall fun r ↦ by rw [h,abs_zero,mul_zero];linarith
    filter_upwards [eventually_ge_atTop (2*(1-(g u).1)/|(g u).2|)] with r hr
    exact (div_le_iff₀ (abs_pos.mpr h)).mp hr
  filter_upwards [bound,eventually_gt_atTop 0] with r h hr
  rw [straight,segment_eq_image_lineMap]
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  apply congrArg ιₚ
  rw [contractingEdgesOfDisjointCycles_aux_moveEq,g.apply_lineMap,hq]
  by_contra moved
  have lt := (contractingEdgesOfDisjointCycles_aux_touch hr moved).2.2.2
  simp [AffineMap.lineMap_apply_module,abs_mul,abs_of_nonneg ht.1] at lt
  nlinarith [mul_le_mul_of_nonneg_left h ht.1]

private theorem contractingEdgesOfDisjointCycles_aux_start {p q u : Plane}
    {g : Plane ≃ᵃ[ℝ] Plane} (hp : g p = 0) (hq : g q = e₁)
    (ne : u ≠ p) (meet : straight p q ∩ straight p u ⊆ {↑p}) :
    ∀ᶠ r : ℝ in atTop, Flat (OnePoint.map (μ₀ g r) '' straight p u) := by
  have b : ∀ᶠ r : ℝ in atTop, 2*(g u).1 ≤ r*|(g u).2| ∧
      1 ≤ max (-(r*(g u).1)) (2*(r*|(g u).2|)) := by
    by_cases h : (g u).2 = 0
    · rw [show straight p q = straight q p by unfold straight; rw [segment_symm]] at meet
      have neg := thickeningArcs_aux_left g hp hq meet Set.Subset.rfl h ne
      filter_upwards [eventually_ge_atTop (1/(-(g u).1))] with r hr
      have b := (div_le_iff₀ (neg_pos.mpr neg)).mp hr
      rw [h,abs_zero,mul_zero]
      exact ⟨by linarith,le_max_of_le_left (by linarith)⟩
    filter_upwards [eventually_ge_atTop (max (2*(g u).1) 1/|(g u).2|)] with r hr
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((div_le_iff₀ (abs_pos.mpr h)).mp hr)
    exact ⟨h₁,le_max_of_le_right (by linarith)⟩
  filter_upwards [b,eventually_gt_atTop 0] with r h hr
  have eq := contractingEdgesOfDisjointCycles_aux_affineRay hp hq hr h.1 rfl h.2
  have he : OnePoint.map (μ₀ g r) '' straight p u = ιₚ '' ((μ₀ g r) '' segment ℝ p u) := by
    rw [straight,← Set.image_comp,← Set.image_comp]
    rfl
  rw [he,eq,Set.image_union]
  exact .union (.line ..) (.line ..)

private theorem contractingEdgesOfDisjointCycles_aux_change {p q : Plane}
    {g : Plane ≃ᵃ[ℝ] Plane} (hp : g p = 0) (hq : g q = e₁) (ne : p ≠ q)
    {T : Set Sphere} (flat : Flat T)
    (meet : straight p q ∩ T ⊆ {↑p,↑q}) :
    ∀ᶠ r : ℝ in atTop, Flat (OnePoint.map (μ₀ g r) '' T) ∧
      ((p : Sphere) ∉ T → ∀ z ∈ T, OnePoint.map (μ₀ g r) z = z) := by
  induction flat with
  | empty => simp; exact ⟨0,fun _ _ ↦ .empty⟩
  | @union A B _ _ ih jh =>
    filter_upwards [ih (fun _ h ↦ meet ⟨h.1,.inl h.2⟩),jh (fun _ h ↦ meet ⟨h.1,.inr h.2⟩)]
      with r a b
    rw [Set.image_union]
    refine ⟨.union a.1 b.1,?_⟩
    rintro h z (hz | hz)
    · exact a.2 (fun e ↦ h (.inl e)) z hz
    exact b.2 (fun e ↦ h (.inr e)) z hz
  | line u v =>
    have splitAt (a : Plane) (ha : (a : Sphere) ∈ straight u v) :
        straight u v = straight a u ∪ straight a v := by
      rw [straight,thickeningArcs_aux_splitSegment (OnePoint.coe_injective.mem_set_image.mp ha),
        Set.image_union]
      rfl
    by_cases h : (p : Sphere) ∈ straight u v
    · have miss : (q : Sphere) ∉ straight u v := by
        intro e
        let m := AffineMap.lineMap p q (1/2 : ℝ)
        have hm : m ∈ segment ℝ p q := lineMap_mem_segment ℝ _ _ (by norm_num)
        have hm' := (convex_segment u v (𝕜 := ℝ)).segment_subset
          (OnePoint.coe_injective.mem_set_image.mp h) (OnePoint.coe_injective.mem_set_image.mp e) hm
        rcases meet ⟨⟨m,hm,rfl⟩,⟨m,hm',rfl⟩⟩ with he | he
        · have : (1/2 : ℝ) = 0 := AffineMap.lineMap_injective ℝ ne
            ((OnePoint.coe_injective he).trans (AffineMap.lineMap_apply_zero _ _).symm)
          norm_num at this
        have : (1/2 : ℝ) = 1 := AffineMap.lineMap_injective ℝ ne
          ((OnePoint.coe_injective (Set.mem_singleton_iff.mp he)).trans
            (AffineMap.lineMap_apply_one _ _).symm)
        norm_num at this
      have move (a : Plane) (ha : straight p a ⊆ straight u v) :
          ∀ᶠ r : ℝ in atTop, Flat (OnePoint.map (μ₀ g r) '' straight p a) := by
        by_cases he : a = p
        · subst a
          apply Eventually.of_forall
          intro r
          simpa [straight] using
            (contractingEdgesOfDisjointCycles_aux_flat.line (μ₀ g r p) (μ₀ g r p))
        apply contractingEdgesOfDisjointCycles_aux_start hp hq he
        intro z hz
        exact (meet ⟨hz.1,ha hz.2⟩).resolve_right fun e ↦ miss
          ((Set.mem_singleton_iff.mp e) ▸ ha hz.2)
      have eq := splitAt p h
      filter_upwards [move u (Set.subset_union_left.trans eq.symm.subset),
        move v (Set.subset_union_right.trans eq.symm.subset)] with r a b
      exact ⟨by rw [eq,Set.image_union];exact .union a b,fun out ↦ (out h).elim⟩
    have fixed : ∀ᶠ r : ℝ in atTop, ∀ z ∈ straight u v, OnePoint.map (μ₀ g r) z = z := by
      by_cases e : (q : Sphere) ∈ straight u v
      · have eq := splitAt q e
        have fix (a : Plane) (ha : straight q a ⊆ straight u v) :=
          contractingEdgesOfDisjointCycles_aux_end (u := a) hp hq
            (fun _ hz ↦ (meet ⟨hz.1,ha hz.2⟩).resolve_left fun he ↦ h (he ▸ ha hz.2))
        filter_upwards [fix u (Set.subset_union_left.trans eq.symm.subset),
          fix v (Set.subset_union_right.trans eq.symm.subset)] with r a b z hz
        exact (eq.subset hz).elim (a z) (b z)
      exact (contractingEdgesOfDisjointCycles_aux_near g hp hq
        (thickeningArcs_aux_straightClosed u v).isOpen_compl (by
          intro z hz hz'
          rcases meet ⟨hz,hz'⟩ with rfl | eq
          · exact h hz'
          exact e ((Set.mem_singleton_iff.mp eq) ▸ hz'))).mono
        fun r hr z hz ↦ hr z (fun ho ↦ ho hz)
    filter_upwards [fixed] with r hr
    refine ⟨?_,fun _ ↦ hr⟩
    rw [Set.image_congr (show Set.EqOn (OnePoint.map (μ₀ g r)) id (straight u v) from hr),
      Set.image_id]
    exact .line ..

local notation "Shrink" => contractingEdgesOfDisjointCycles_aux_shrink

private theorem contractingEdgesOfDisjointCycles_aux_slideMap {p q : Plane}
    {g : Plane ≃ᵃ[ℝ] Plane} (hp : g p = 0) (hq : g q = e₁)
    {N : Set Sphere} (nb : straight p q ⊆ interior N) :
    ∀ᶠ r : ℝ in atTop, Shrink (straight p q) N ↑q (OnePoint.map (μ₀ g r)) := by
  have mem (a : Plane) : ιₚ a ∈ straight p q ↔
      0 ≤ (g a).1 ∧ (g a).1 ≤ 1 ∧ (g a).2 = 0 := by
    rw [straight,OnePoint.coe_injective.mem_set_image,
      ← g.injective.mem_set_image]
    change g a ∈ g.toAffineMap '' segment ℝ p q ↔ _
    rw [image_segment]
    change g a ∈ segment ℝ (g p) (g q) ↔ _
    rw [hp,hq,thickeningArcs_aux_segments.1]
    rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    contractingEdgesOfDisjointCycles_aux_near g hp hq isOpen_interior nb] with r hr fix
  have pos : 0 < r := by linarith
  refine ⟨contractingEdgesOfDisjointCycles_aux_cont g hr,?_,
    fun z hz ↦ fix z (fun h ↦ hz (interior_subset h)),?_,?_⟩
  · intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty,rfl⟩
    | coe a =>
      obtain ⟨x,e⟩ := contractingEdgesOfDisjointCycles_aux_slideOnto pos (g a).1 (g a).2
      refine ⟨↑(g.symm (x,(g a).2)),?_⟩
      simp [contractingEdgesOfDisjointCycles_aux_move,e]
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨l,u,e⟩ := (mem z).mp ⟨z,hz,rfl⟩
    apply congrArg ιₚ
    rw [contractingEdgesOfDisjointCycles_aux_move,g.symm_apply_eq,hq,e]
    exact Prod.ext (contractingEdgesOfDisjointCycles_aux_slideOn pos ⟨l,u⟩) rfl
  intro z w he
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;>
    simp only [OnePoint.map_infty,OnePoint.map_some,OnePoint.coe_eq_coe] at he
  · exact .inl rfl
  · contradiction
  · contradiction
  rename_i a b
  by_cases eq : a = b
  · exact .inl (congrArg ιₚ eq)
  have e := g.symm.injective he
  have y := congrArg Prod.snd e
  change (g a).2 = (g b).2 at y
  have x : σ₀ r (g a).2 (g a).1 = σ₀ r (g a).2 (g b).1 :=
    (congrArg Prod.fst e).trans (by rw [y])
  obtain ⟨zero,h₁,h₂⟩ := contractingEdgesOfDisjointCycles_aux_slideEq pos x
    (fun ex ↦ eq (g.injective (Prod.ext ex y)))
  exact .inr ⟨(mem a).mpr ⟨h₁.1,h₁.2,zero⟩,(mem b).mpr ⟨h₂.1,h₂.2,y.symm.trans zero⟩⟩

local notation "Sweep" => contractingEdgesOfDisjointCycles_aux_sweep

private theorem contractingEdgesOfDisjointCycles_aux_sweepLine {p q : Plane} (ne : p ≠ q) :
    Sweep (straight p q) ↑p ↑q := by
  refine ⟨OnePoint.coe_injective.ne ne,⟨_,left_mem_segment ..,rfl⟩,
    ⟨_,right_mem_segment ..,rfl⟩,.line ..,?_⟩
  intro N nb M fin cond
  obtain ⟨g,hp,hq⟩ := thickeningArcs_aux_normalize ne.symm
  have h : ∀ᶠ r : ℝ in atTop, ∀ K ∈ M, Flat (OnePoint.map (μ₀ g r) '' K) ∧
      ((p : Sphere) ∉ K → ∀ z ∈ K, OnePoint.map (μ₀ g r) z = z) :=
    (eventually_all_finite fin).mpr fun K hk ↦
      contractingEdgesOfDisjointCycles_aux_change hp hq ne (cond K hk).1 (cond K hk).2
  obtain ⟨r,sh,b⟩ := ((contractingEdgesOfDisjointCycles_aux_slideMap hp hq nb).and h).exists
  exact ⟨_,sh,b⟩

private theorem contractingEdgesOfDisjointCycles_aux_sweepJoin {S T : Set Sphere}
    {p u q : Sphere} (s : Sweep S p u) (t : Sweep T u q) (ne : p ≠ q) (meet : S ∩ T ⊆ {u}) :
    Sweep (S ∪ T) p q := by
  obtain ⟨pu,ps,us,fs,s⟩ := s
  obtain ⟨uq,ut,qt,ft,t⟩ := t
  refine ⟨ne,.inl ps,.inr qt,.union fs ft,?_⟩
  intro N nb M fin cond
  have miss (K) (hk : K ∈ M) : u ∉ K := by
    intro h
    exact ((cond K hk).2 ⟨.inl us,h⟩).elim pu.symm uq
  have pre (K) (hk : K ∈ M) : S ∩ K ⊆ {p,u} := by
    rintro z ⟨hz,k⟩
    rcases (cond K hk).2 ⟨.inl hz,k⟩ with e | e
    · exact .inl e
    rw [Set.mem_singleton_iff.mp e] at hz
    exact (uq.symm (meet ⟨hz,qt⟩)).elim
  obtain ⟨f,hf,F⟩ := s N (Set.subset_union_left.trans nb) (insert T M) (fin.insert T) (by
    rintro K (rfl | h)
    · exact ⟨ft,fun _ h ↦ .inr (meet h)⟩
    exact ⟨(cond K h).1,pre K h⟩)
  have fixT := (F T (.inl rfl)).2 (fun h ↦ pu (meet ⟨ps,h⟩))
  have post (K) (hk : K ∈ M) : T ∩ f '' K ⊆ {u,q} := by
    rintro _ ⟨hz,w,hw,rfl⟩
    rcases hf.fibers _ _ (fixT _ hz).symm with eq | h
    · have wt : w ∈ T := eq ▸ hz
      rcases (cond K hk).2 ⟨.inr wt,hw⟩ with e | e
      · exact (pu (meet ⟨ps,e ▸ wt⟩)).elim
      exact .inr (eq.symm.trans (Set.mem_singleton_iff.mp e))
    exact .inl (hf.collapse _ h.1)
  obtain ⟨g,hg,G⟩ := t N (Set.subset_union_right.trans nb) (Set.image f '' M)
    (fin.image _) (by
      rintro _ ⟨K,hk,rfl⟩
      exact ⟨(F _ (.inr hk)).1,post K hk⟩)
  refine ⟨g ∘ f,⟨hg.cont.comp hf.cont,hg.onto.comp hf.onto,?_,?_,?_⟩,?_⟩
  · intro z hz
    rw [Function.comp_apply,hf.fix z hz,hg.fix z hz]
  · rintro z (hz | hz)
    · rw [Function.comp_apply,hf.collapse z hz,hg.collapse u ut]
    rw [Function.comp_apply,fixT z hz,hg.collapse z hz]
  · intro z w he
    have back (x) (h : f x ∈ T) : x ∈ S ∪ T := by
      rcases hf.fibers _ _ (fixT _ h) with eq | s
      · exact .inr (eq ▸ h)
      exact .inl s.2
    rcases hg.fibers _ _ he with a | b
    · exact (hf.fibers _ _ a).imp_right fun h ↦ ⟨.inl h.1,.inl h.2⟩
    exact .inr ⟨back _ b.1,back _ b.2⟩
  intro K hk
  rw [Set.image_comp]
  have ho := G _ (Set.mem_image_of_mem _ hk)
  refine ⟨ho.1,?_⟩
  intro h z hz
  have eq := (F K (.inr hk)).2 h
  exact (ho.2 (by
    rintro ⟨x,hx,he⟩
    exact miss K hk (((eq _ hx).symm.trans he) ▸ hx)) _ (Set.mem_image_of_mem f hz)).trans
      (eq z hz)

private theorem contractingEdgesOfDisjointCycles_aux_sweepArc {A : Set Sphere} {p q : Plane}
    (h : PolygonalArc A p q) : Sweep A ↑p ↑q := by
  obtain ⟨m,v,pos,rfl,rfl,rfl,meet⟩ := h
  exact thickeningArcs_aux_chainGen _ (fun s t ↦ contractingEdgesOfDisjointCycles_aux_sweepJoin s t)
    (ιₚ ∘ v) (fun i ↦ straight (v i.castSucc) (v i.succ))
    pos (OnePoint.coe_injective.comp v.injective)
    (fun i ↦ contractingEdgesOfDisjointCycles_aux_sweepLine
      (v.injective.ne Fin.castSucc_lt_succ.ne)) meet

private theorem contractingEdgesOfDisjointCycles_aux_cuts {A : Set Sphere} (h : Flat A)
    (p q : Plane) : (closure (A \ straight p q) ∩ straight p q).Finite := by
  induction h with
  | empty => simp
  | @union S T s t ih jh =>
    rw [Set.union_sdiff_distrib,closure_union,Set.union_inter_distrib_right]
    exact ih.union jh
  | line u v =>
    let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap u v
    let f := ιₚ ∘ L
    let Y := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' straight p q
    have c : Continuous f := OnePoint.continuous_coe.comp (by
      change Continuous (fun t : ℝ ↦ AffineMap.lineMap u v t)
      simp only [AffineMap.lineMap_apply_module]
      fun_prop)
    have hc : IsCompact Y := isCompact_Icc.inter_right
      ((thickeningArcs_aux_straightClosed p q).preimage c)
    have eq : straight u v = f '' Set.Icc 0 1 := by
      rw [straight,segment_eq_image_lineMap,← Set.image_comp]
    have pre : f ⁻¹' straight p q = L ⁻¹' segment ℝ p q := by
      ext t
      exact OnePoint.coe_injective.mem_set_image
    have cv : Convex ℝ Y := by
      unfold Y
      rw [pre]
      exact (convex_Icc ..).inter (Convex.affine_preimage L (convex_segment ..))
    by_cases live : Y.Nonempty
    · obtain ⟨a,ha,lo⟩ := hc.exists_isLeast live
      obtain ⟨b,hb,hi⟩ := hc.exists_isGreatest live
      have sub : closure (straight u v \ straight p q) ⊆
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
    have mem := closure_minimal Set.sdiff_subset (thickeningArcs_aux_straightClosed u v) hz.1
    obtain ⟨t,ht,rfl⟩ := eq.subset mem
    exact (live ⟨t,ht,hz.2⟩).elim

private theorem contractingEdgesOfDisjointCycles_aux_marks {A : Set Sphere} (h : Flat A) :
    ∃ Z : Set Sphere, Z.Finite ∧ ∀ T : Set Sphere, T ⊆ A → IsConnected T →
      Disjoint T Z → ∃ a b, T ⊆ straight a b := by
  have aux (B : Set Sphere) (b : Flat B) :
      ∃ Z : Set Sphere, Z.Finite ∧ ∀ T : Set Sphere, T ⊆ A → IsConnected T →
        Disjoint T Z → ∀ z ∈ T ∩ B, ∃ a b, T ⊆ straight a b := by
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
      refine ⟨_,contractingEdgesOfDisjointCycles_aux_cuts h p q,?_⟩
      intro T sub c dis z hz
      refine ⟨p,q,?_⟩
      by_contra miss
      obtain ⟨w,hw,out⟩ := Set.not_subset.mp miss
      have cover : T ⊆ closure (A \ straight p q) ∪ straight p q := by
        intro t ht
        by_cases a : t ∈ straight p q
        · exact .inr a
        exact .inl (subset_closure ⟨sub ht,a⟩)
      obtain ⟨x,hx,bad⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _
        isClosed_closure (thickeningArcs_aux_straightClosed p q) cover
        ⟨w,hw,subset_closure ⟨sub hw,out⟩⟩ ⟨z,hz⟩
      exact Set.disjoint_left.mp dis hx bad
  obtain ⟨Z,hz,all⟩ := aux A h
  refine ⟨Z,hz,fun T sub c dis ↦ ?_⟩
  obtain ⟨z,m⟩ := c.nonempty
  exact all T sub c dis z ⟨m,sub m⟩

local notation "Ω" => PlaneWall.Sphere
local notation "ϕ" => testsAtLinkedBoundary_aux_sphere
local notation "π₀" => gluingDisks_aux_point

private theorem contractingEdgesOfDisjointCycles_aux_times {A : Set Sphere} (h : Flat A)
    {f : ℝ → Ω} (hc : Continuous f) (hi : Set.InjOn f (Set.Ico 0 2))
    (he : f '' Set.Icc 0 2 = ϕ '' A) :
    ∃ (k : ℕ) (l : Fin (k+1) → ℝ), 3 ≤ k ∧ StrictMono l ∧ l 0 = 0 ∧
      l (Fin.last k) = 2 ∧ ∀ i : Fin k, ∃ u w,
        f '' Set.Icc (l i.castSucc) (l i.succ) ⊆ ϕ '' straight u w := by
  obtain ⟨Z,fin,marks⟩ := contractingEdgesOfDisjointCycles_aux_marks h
  obtain ⟨k,l,hk,mono,start,stop,gap⟩ := Disk.DrawingFacts.times hi (fin.image ϕ)
  refine ⟨k,l,hk,mono,start,stop,?_⟩
  intro i
  let T := Set.Ioo (l i.castSucc) (l i.succ)
  have sub : T ⊆ Set.Icc 0 2 := fun _ h ↦
    ⟨(start.symm.le.trans (mono.monotone (Fin.zero_le _))).trans h.1.le,
      h.2.le.trans ((mono.monotone (Fin.le_last _)).trans_eq stop)⟩
  let g := (ϕ).symm ∘ f
  have lt := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have con : IsConnected (g '' T) := (isConnected_Ioo lt).image _ ((ϕ).symm.continuous.comp hc).continuousOn
  obtain ⟨u,w,piece⟩ := marks _ (by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨x,hx,ex⟩ := he.subset (Set.mem_image_of_mem f (sub ht))
    simpa [g,← ex] using hx) con (by
      apply Set.disjoint_left.mpr
      rintro _ ⟨t,ht,rfl⟩ hz
      exact (gap i t ht).2 ⟨g t,hz,(ϕ).apply_symm_apply _⟩)
  refine ⟨u,w,?_⟩
  rw [← closure_Ioo lt.ne]
  apply (image_closure_subset_closure_image hc).trans
  apply closure_minimal _ (gluingDisks_aux_closed ..)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨g t,piece ⟨t,ht,rfl⟩,(ϕ).apply_symm_apply _⟩

private theorem contractingEdgesOfDisjointCycles_aux_arc {A : Set Sphere} (h : Flat A)
    {p q : Plane} (arc : Disk.Arc (ϕ '' A) (π₀ p) (π₀ q)) : PolygonalArc A p q := by
  obtain ⟨g,cg,ig,gp,gq,eg⟩ := Disk.DrawingFacts.param arc
  let f (t : ℝ) := g (t/2)
  have hc : Continuous f := cg.comp (continuous_id.div_const _)
  have half (t) (ht : t ∈ Set.Icc (0 : ℝ) 2) : t/2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hi : Set.InjOn f (Set.Icc 0 2) := by
    intro t ht s hs e
    linarith [ig (half _ ht) (half _ hs) e]
  have he : f '' Set.Icc 0 2 = ϕ '' A := by
    rw [← eg]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,half t ht,rfl⟩
    rintro ⟨s,hs,rfl⟩
    exact ⟨2*s,⟨by linarith [hs.1],by linarith [hs.2]⟩,by simp [f]⟩
  obtain ⟨k,l,hk,mono,start,stop,pieces⟩ := contractingEdgesOfDisjointCycles_aux_times
    h hc (hi.mono Set.Ico_subset_Icc_self) he
  have loc (i) : l i ∈ Set.Icc 0 2 :=
    ⟨start.symm.le.trans (mono.monotone (Fin.zero_le i)), (mono.monotone (Fin.le_last i)).trans_eq stop⟩
  have lt (i : Fin k) : l i.castSucc < l i.succ := mono Fin.castSucc_lt_succ
  have sub (i : Fin k) : Set.Icc (l i.castSucc) (l i.succ) ⊆ Set.Icc 0 2 :=
    Set.Icc_subset_Icc (loc _).1 (loc _).2
  have finite (i : Fin (k+1)) : ∃ x, π₀ x = f (l i) := by
    have get (j : Fin k) (a : l i ∈ Set.Icc (l j.castSucc) (l j.succ)) :
        ∃ x, π₀ x = f (l i) := by
      obtain ⟨_,_,s⟩ := pieces j
      obtain ⟨_,⟨x,_,rfl⟩,e⟩ := s (Set.mem_image_of_mem f a)
      exact ⟨x,e⟩
    cases i using Fin.lastCases with
    | cast i => exact get i (Set.left_mem_Icc.mpr (lt i).le)
    | last =>
      let j : Fin k := ⟨k-1,by omega⟩
      have eq : Fin.last k = j.succ := Fin.ext (by simp [j];omega)
      exact get j (eq.symm ▸ Set.right_mem_Icc.mpr (lt j).le)
  choose x hx using finite
  let v : Fin (k+1) ↪ Plane := ⟨x,fun i j e ↦ mono.injective
    (hi (loc i) (loc j) ((hx i).symm.trans ((congrArg π₀ e).trans (hx j))))⟩
  have bend (i) : π₀ (v i) = f (l i) := hx i
  have pi : Injective π₀ := (ϕ).injective.comp OnePoint.coe_injective
  let S (i : Fin k) := straight (v i.castSucc) (v i.succ)
  have eq (i : Fin k) : ϕ '' S i = f '' Set.Icc (l i.castSucc) (l i.succ) := by
    obtain ⟨a,b,s⟩ := pieces i
    apply Eq.symm
    apply gluingDisks_aux_linear (u := a) (v := b) _ s
    rw [bend,bend]
    exact Disk.DrawingFacts.arcOfInterval f (lt i) hc.continuousOn (hi.mono (sub i))
  refine ⟨k,v,by omega,pi (by rw [bend,start];simp [f,gp]),
    pi (by rw [bend,stop];norm_num [f,gq]),?_,?_⟩
  · apply Set.image_injective.mpr (ϕ).injective
    change ϕ '' A = ϕ '' ⋃ i, S i
    rw [← he,Set.image_iUnion]
    simp_rw [eq]
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨t,ht,rfl⟩
      let J := Finset.univ.filter (fun j ↦ l j ≤ t)
      have live : J.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,start.le.trans ht.1⟩⟩
      let j := J.max' live
      have hj : l j ≤ t := (Finset.mem_filter.mp (J.max'_mem live)).2
      by_cases last : j = Fin.last k
      · let i : Fin k := ⟨k-1,by omega⟩
        have ij : i.succ = j := by rw [last];ext;simp [i];omega
        exact ⟨i,t,⟨(lt i).le.trans (ij.symm ▸ hj),by rw [ij,last,stop];exact ht.2⟩,rfl⟩
      let i := j.castPred last
      have ij : i.castSucc = j := Fin.castSucc_castPred _ _
      refine ⟨i,t,⟨by rwa [ij],?_⟩,rfl⟩
      by_contra! bad
      have h' : i.succ ≤ j := Finset.le_max' J i.succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad.le⟩)
      rw [← ij] at h'
      exact Fin.castSucc_lt_succ.not_ge h'
    rintro ⟨i,t,ht,rfl⟩
    exact ⟨_,sub i ht,rfl⟩
  have endpoint (i j : Fin k) (n : i ≠ j) (z) (a : z ∈ S i) (b : z ∈ S j) :
      z ∈ ({↑(v i.castSucc),↑(v i.succ)} : Set Sphere) := by
    obtain ⟨t,ht,et⟩ := (eq i).subset (Set.mem_image_of_mem ϕ a)
    obtain ⟨s,hs,es⟩ := (eq j).subset (Set.mem_image_of_mem ϕ b)
    have e := hi (sub i ht) (sub j hs) (et.trans es.symm)
    subst s
    rcases lt_or_gt_of_ne n with lt | lt
    · have le : l i.succ ≤ l j.castSucc := mono.monotone lt
      exact .inr ((ϕ).injective (et.symm.trans
        ((congrArg f (le_antisymm ht.2 (le.trans hs.1))).trans (bend _).symm)))
    have le : l j.succ ≤ l i.castSucc := mono.monotone lt
    exact .inl ((ϕ).injective (et.symm.trans
      ((congrArg f (le_antisymm (hs.2.trans le) ht.1)).trans (bend _).symm)))
  exact fun i j n z e ↦ ⟨endpoint i j n z e.1 e.2,endpoint j i n.symm z e.2 e.1⟩

private theorem contractingEdgesOfDisjointCycles_aux_pre {A N : Set Sphere} {q : Sphere}
    {f : Sphere → Sphere} (sh : Shrink A N q f) (conn : IsPreconnected A)
    {T : Set Sphere} (ct : IsPreconnected T) : IsPreconnected (f ⁻¹' T) := by
  rw [isPreconnected_closed_iff]
  intro U V hu hv cover a b
  have sub : T ⊆ f '' U ∪ f '' V := by
    intro x hx
    obtain ⟨y,rfl⟩ := sh.onto x
    exact (cover (show y ∈ f ⁻¹' T from hx)).imp (Set.mem_image_of_mem f) (Set.mem_image_of_mem f)
  obtain ⟨x,hx,xu⟩ := a
  obtain ⟨y,hy,yv⟩ := b
  obtain ⟨_,ht,⟨u,hu',rfl⟩,v,hv',eq⟩ := isPreconnected_closed_iff.mp ct _ _
    (sh.cont.isClosedMap U hu) (sh.cont.isClosedMap V hv) sub
    ⟨_,hx,Set.mem_image_of_mem _ xu⟩ ⟨_,hy,Set.mem_image_of_mem _ yv⟩
  rcases sh.fibers _ _ eq with rfl | ⟨av,au⟩
  · exact ⟨v,ht,hu',hv'⟩
  have all : A ⊆ f ⁻¹' T := fun z hz ↦
    show f z ∈ T from ((sh.collapse _ au).trans (sh.collapse _ hz).symm) ▸ ht
  obtain ⟨z,hz,h⟩ := isPreconnected_closed_iff.mp conn _ _ hu hv (all.trans cover)
    ⟨u,au,hu'⟩ ⟨v,av,hv'⟩
  exact ⟨z,all hz,h⟩

private theorem contractingEdgesOfDisjointCycles_aux_closedCurve {B : Set Sphere} (h : Flat B)
    {f : ℝ → Ω} (hc : Continuous f) (hi : Set.InjOn f (Set.Ico 0 2))
    (he : f '' Set.Icc 0 2 = ϕ '' B) (per : f 0 = f 2) : PolygonalCurve B := by
  obtain ⟨k,l,hk,mono,start,stop,pieces⟩ := contractingEdgesOfDisjointCycles_aux_times h hc hi he
  obtain ⟨C,c,eq⟩ := gluingDisks_aux_partition hc per hi hk l mono start stop pieces
  exact Set.image_injective.mpr (ϕ).injective (eq.trans he) ▸ c

private theorem contractingEdgesOfDisjointCycles_aux_arcImage {A : Set Sphere}
    {p q : Plane} (h : PolygonalArc A p q) {f : Sphere → Sphere}
    (hc : Continuous f) (hf : Flat (f '' A)) (sep : ∀ a ∈ A, ∀ b ∈ A,
      f a = f b → a = b ∨ (a = ↑p ∧ b = ↑q) ∨ (a = ↑q ∧ b = ↑p))
    {u v : Plane} (l : f ↑p = ↑u) (r : f ↑q = ↑v) :
    (u ≠ v → PolygonalArc (f '' A) u v) ∧ (u = v → PolygonalCurve (f '' A)) := by
  obtain ⟨g,cg,ig,gp,gq,eg⟩ := Disk.DrawingFacts.param (testsAtLinkedBoundary_aux_arc h).1
  let k (t : ℝ) := (ϕ).symm (g (t/2))
  let a (t : ℝ) := ϕ (f (k t))
  have ca : Continuous a := (ϕ).continuous.comp (hc.comp ((ϕ).symm.continuous.comp
    (cg.comp (continuous_id.div_const _))))
  have kp : k 0 = ↑p := by simp [k,gp]
  have kq : k 2 = ↑q := by norm_num [k,gq,gluingDisks_aux_point]
  have half (t) (ht : t ∈ Set.Icc (0 : ℝ) 2) : t/2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ik : Set.InjOn k (Set.Icc 0 2) := by
    intro s hs t ht e
    linarith [ig (half _ hs) (half _ ht) ((ϕ).symm.injective e)]
  have ek : k '' Set.Icc 0 2 = A := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨w,hw,e⟩ := eg.subset (Set.mem_image_of_mem g (half t ht))
      simpa [k,← e] using hw
    intro hz
    obtain ⟨t,ht,e⟩ := eg.symm.subset (Set.mem_image_of_mem ϕ hz)
    exact ⟨2*t,⟨by linarith [ht.1],by linarith [ht.2]⟩,by simp [k,e]⟩
  have eq : a '' Set.Icc 0 2 = ϕ '' (f '' A) := by
    rw [← ek,← Set.image_comp,← Set.image_comp]
    rfl
  have first : a 0 = π₀ u := by unfold a; rw [kp,l];rfl
  have last : a 2 = π₀ v := by unfold a; rw [kq,r];rfl
  have mem (t) (ht : t ∈ Set.Icc (0 : ℝ) 2) : k t ∈ A := ek.subset ⟨_,ht,rfl⟩
  constructor
  · intro ne
    have inj : Set.InjOn a (Set.Icc 0 2) := by
      intro s hs t ht e
      have fe := (ϕ).injective e
      change f (k s) = f (k t) at fe
      rcases sep _ (mem s hs) _ (mem t ht) fe with h | ⟨h,h'⟩ | ⟨h,h'⟩
      · exact ik hs ht h
      · rw [h,h',l,r] at fe
        exact (ne (OnePoint.coe_injective fe)).elim
      rw [h,h',l,r] at fe
      exact (ne.symm (OnePoint.coe_injective fe)).elim
    apply contractingEdgesOfDisjointCycles_aux_arc hf
    rw [← first,← last,← eq]
    exact Disk.DrawingFacts.arcOfInterval a (by norm_num) ca.continuousOn inj
  intro e
  apply contractingEdgesOfDisjointCycles_aux_closedCurve hf ca _ eq (by rw [first,last,e])
  intro s hs t ht ee
  have ms := Set.Ico_subset_Icc_self hs
  have mt := Set.Ico_subset_Icc_self ht
  rcases sep _ (mem s ms) _ (mem t mt) ((ϕ).injective ee) with h | ⟨_,h⟩ | ⟨h,_⟩
  · exact ik ms mt h
  · exact (ht.2.ne (ik mt (by norm_num : (2:ℝ) ∈ Set.Icc 0 2) (h.trans kq.symm))).elim
  exact (hs.2.ne (ik ms (by norm_num : (2:ℝ) ∈ Set.Icc 0 2) (h.trans kq.symm))).elim

private theorem contractingEdgesOfDisjointCycles_aux_loopImage {A : Set Sphere}
    (h : PolygonalCurve A) {f : Sphere → Sphere} (hc : Continuous f)
    (hf : Flat (f '' A)) (inj : Set.InjOn f A) : PolygonalCurve (f '' A) := by
  obtain ⟨n,v,tr⟩ := h
  obtain ⟨_,g,cg,ig,eg,_⟩ := testsAtLinkedBoundary_aux_loop tr
  let p : ℝ := n
  have hp : 0 < p := by unfold p; exact_mod_cast (show 0 < n by have := tr.1;omega)
  let _ : Fact (0 < p) := ⟨hp⟩
  let k (t : AddCircle p) := (ϕ).symm (g t)
  have ck : Continuous k := (ϕ).symm.continuous.comp cg
  have m (t) : k t ∈ A := by
    obtain ⟨x,hx,e⟩ := eg.subset (Set.mem_range_self t)
    simpa [k,← e] using hx
  let a (s : ℝ) := ϕ (f (k ↑(s * p / 2)))
  have ca : Continuous a := (ϕ).continuous.comp (hc.comp (ck.comp
    ((AddCircle.continuous_mk' p).comp ((continuous_id.mul continuous_const).div_const _))))
  apply contractingEdgesOfDisjointCycles_aux_closedCurve hf ca
  · intro s hs t ht he
    have eq := ig ((ϕ).symm.injective (inj (m _) (m _) ((ϕ).injective he)))
    have mem (r) (hr : r ∈ Set.Ico (0 : ℝ) 2) : r * p / 2 ∈ Set.Ico 0 (0+p) :=
      ⟨by nlinarith [hr.1],by nlinarith [hr.2]⟩
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem s hs) (mem t ht)).mp eq
    exact mul_right_cancel₀ hp.ne' (by linarith : s*p = t*p)
  · ext z
    constructor
    · rintro ⟨s,_,rfl⟩
      exact ⟨_,⟨_,m _,rfl⟩,rfl⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨u,hu⟩ := eg.symm.subset (Set.mem_image_of_mem ϕ hx)
    let s := (AddCircle.equivIco p 0 u).val
    have hs : s ∈ Set.Ico 0 (0+p) := (AddCircle.equivIco p 0 u).property
    have e : ((s : ℝ) : AddCircle p) = u := AddCircle.coe_equivIco
    refine ⟨2*s/p,⟨div_nonneg (by linarith [hs.1]) hp.le,
      (div_le_iff₀ hp).mpr (by linarith [hs.2])⟩,?_⟩
    simp [a,k,div_mul_cancel₀ _ hp.ne',e,hu]
  have e : ((p : ℝ) : AddCircle p) = 0 := AddCircle.coe_period p
  simp [a,e]

private theorem contractingEdgesOfDisjointCycles_aux_points (δ : Drawing Γ) :
    Injective δ.point := OnePoint.coe_injective.comp δ.pos.injective

private theorem contractingEdgesOfDisjointCycles_aux_ends (δ : Drawing Γ) (e : E) :
    δ.point (Γ.left e) ∈ δ.edge e ∧ δ.point (Γ.right e) ∈ δ.edge e :=
  ⟨(δ.vertices _ e).mpr (.inl rfl),(δ.vertices _ e).mpr (.inr rfl)⟩

private theorem contractingEdgesOfDisjointCycles_aux_joined {e : E} {u v : V}
    (h : Γ.Joins e u v) (x : V) :
    x = Γ.left e ∨ x = Γ.right e ↔ x = u ∨ x = v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact or_comm

private structure contractingEdgesOfDisjointCycles_aux_map (δ : Drawing Γ)
    (A : Set E) (N : Set Sphere) (f : Sphere → Sphere) : Prop where
  cont : Continuous f
  onto : Surjective f
  fix : ∀ x ∉ N, f x = x
  inside : ∀ x ∈ N, f x ∈ N
  pre : ∀ T, IsPreconnected T → IsPreconnected (f ⁻¹' T)
  collapse : ∀ e ∈ A, ∀ x ∈ δ.edge e, f x = f (δ.point (Γ.left e))
  respects : ∀ P : Sphere → Prop,
    (∀ e ∈ A, ∀ x ∈ δ.edge e, ∀ y ∈ δ.edge e, P x → P y) →
    ∀ x y, f x = f y → P x → P y
  flat : ∀ e ∉ A, Flat (f '' δ.edge e)
  keep : ∀ e, Γ.left e ∉ Γ.ends A → Γ.right e ∉ Γ.ends A → ∀ x ∈ δ.edge e, f x = x

local notation "Contracts" => contractingEdgesOfDisjointCycles_aux_map

private theorem contractingEdgesOfDisjointCycles_aux_vert {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f)
    (u v : V) : f (δ.point u) = f (δ.point v) ↔ Γ.imageVertex A u = Γ.imageVertex A v := by
  constructor
  · intro he
    let d (a : V) := Γ.imageVertex A u = Γ.imageVertex A a
    let P (z : Sphere) := (∃ a, d a ∧ z = δ.point a) ∨
      ∃ e ∈ A, d (Γ.left e) ∧ z ∈ δ.edge e
    have ends (e) (ha : e ∈ A) (a : V) (m : δ.point a ∈ δ.edge e) :
        d a ↔ d (Γ.left e) := by
      have eq : Γ.imageVertex A a = Γ.imageVertex A (Γ.left e) := by
        rcases (δ.vertices _ _).mp m with rfl | rfl
        · rfl
        exact Quot.sound (show ∃ j ∈ A, Γ.Joins j (Γ.right e) (Γ.left e) from
          ⟨e,ha,.inr ⟨rfl,rfl⟩⟩)
      unfold d
      rw [eq]
    have point (a : V) (ha : P (δ.point a)) : d a := by
      rcases ha with ⟨b,hb,eq⟩ | ⟨e,m,hb,hit⟩
      · exact (contractingEdgesOfDisjointCycles_aux_points δ eq).symm ▸ hb
      exact (ends e m a hit).mpr hb
    have label (e) (ha : e ∈ A) (z) (hz : z ∈ δ.edge e) (m : P z) : d (Γ.left e) := by
      by_cases vertex : ∃ a, z = δ.point a
      · obtain ⟨a,rfl⟩ := vertex
        exact (ends e ha a hz).mp (point a m)
      rcases m with ⟨a,_,eq⟩ | ⟨j,hj,dj,zj⟩
      · exact (vertex ⟨a,eq⟩).elim
      by_cases eq : e = j
      · exact eq.symm ▸ dj
      rcases δ.meet e j eq ⟨hz,zj⟩ with eq | eq
      · exact (vertex ⟨_,eq⟩).elim
      exact (vertex ⟨Γ.right e,eq⟩).elim
    exact point v (h.respects P (fun e ha x hx y hy px ↦
      .inr ⟨e,ha,label e ha x hx px,hy⟩) _ _ he (.inl ⟨u,rfl,rfl⟩))
  intro he
  let k : Quot (fun a b ↦ ∃ e ∈ A, Γ.Joins e a b) → Sphere :=
    Quot.lift (f ∘ δ.point) (by
      rintro a b ⟨e,ha,hj⟩
      have hr := h.collapse e ha _ (contractingEdgesOfDisjointCycles_aux_ends δ e).2
      rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr.symm
      exact hr)
  exact congrArg k he

private theorem contractingEdgesOfDisjointCycles_aux_incidence {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f) {e : E} (he : e ∉ A)
    {x y : Sphere} (hx : x ∈ δ.edge e) (eq : f x = f y) :
    x = y ∨ x = δ.point (Γ.left e) ∨ x = δ.point (Γ.right e) := by
  by_cases m : x = δ.point (Γ.left e) ∨ x = δ.point (Γ.right e)
  · exact .inr m
  left
  apply h.respects (fun z ↦ x = z) _ x y eq rfl
  intro j hj z hz w hw ex
  subst z
  exact (m (δ.meet _ _ (show e ≠ j from fun a ↦ he (a ▸ hj)) ⟨hx,hz⟩)).elim

private theorem contractingEdgesOfDisjointCycles_aux_off {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f) {u : V} (hu : u ∉ Γ.ends A)
    {x : Sphere} (eq : f (δ.point u) = f x) : x = δ.point u := by
  apply h.respects (fun z ↦ z = δ.point u) _ _ _ eq rfl
  intro j hj z hz w _ ez
  subst z
  rcases (δ.vertices _ _).mp hz with e | e
  · exact (hu (.inl ⟨j,hj,e.symm⟩)).elim
  exact (hu (.inr ⟨j,hj,e.symm⟩)).elim

private theorem contractingEdgesOfDisjointCycles_aux_inter {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f) {e j : E} (he : e ∉ A)
    (ne : e ≠ j) : f '' δ.edge e ∩ f '' δ.edge j ⊆
      {f (δ.point (Γ.left e)), f (δ.point (Γ.right e))} := by
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,eq⟩
  have m : x = δ.point (Γ.left e) ∨ x = δ.point (Γ.right e) := by
    rcases contractingEdgesOfDisjointCycles_aux_incidence h he hx eq.symm with rfl | m
    · exact δ.meet _ _ ne ⟨hx,hy⟩
    exact m
  exact m.imp (congrArg f) (congrArg f)

private theorem contractingEdgesOfDisjointCycles_aux_image {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f) {e : E} (he : e ∉ A)
    {u v : Plane} (left : f (δ.point (Γ.left e)) = ιₚ u) (right : f (δ.point (Γ.right e)) = ιₚ v) :
    (u ≠ v → PolygonalArc (f '' δ.edge e) u v) ∧ (u = v → PolygonalCurve (f '' δ.edge e)) := by
  have sh := δ.shape e
  split at sh
  · next eq =>
    rw [eq] at left
    have same := OnePoint.coe_injective (left.symm.trans right)
    refine ⟨fun ne ↦ (ne same).elim,fun _ ↦
      contractingEdgesOfDisjointCycles_aux_loopImage sh.1 h.cont (h.flat e he) ?_⟩
    intro x hx y hy e'
    have a := contractingEdgesOfDisjointCycles_aux_incidence h he hx e'
    have b := contractingEdgesOfDisjointCycles_aux_incidence h he hy e'.symm
    rw [eq] at a b
    exact a.elim id fun s ↦ b.elim Eq.symm fun t ↦ (or_self_iff.mp s).trans (or_self_iff.mp t).symm
  refine contractingEdgesOfDisjointCycles_aux_arcImage sh h.cont (h.flat e he) ?_ left right
  intro a ha b hb eq
  have x := contractingEdgesOfDisjointCycles_aux_incidence h he ha eq
  have y := contractingEdgesOfDisjointCycles_aux_incidence h he hb eq.symm
  change a = b ∨ (a = δ.point (Γ.left e) ∧ b = δ.point (Γ.right e)) ∨
    (a = δ.point (Γ.right e) ∧ b = δ.point (Γ.left e))
  grind

private theorem contractingEdgesOfDisjointCycles_aux_pos {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f)
    (out : OnePoint.infty ∉ N) :
    ∃ pos : Quot (fun u v ↦ ∃ e ∈ A, Γ.Joins e u v) ↪ Plane,
      ∀ u, ιₚ (pos (Γ.imageVertex A u)) = f (δ.point u) := by
  have mem (u) : ∃ p, ιₚ p = f (δ.point u) := by
    have ne : f (δ.point u) ≠ OnePoint.infty := by
      by_cases m : δ.point u ∈ N
      · exact fun e ↦ out (e ▸ h.inside _ m)
      rw [h.fix _ m]
      exact OnePoint.coe_ne_infty _
    generalize f (δ.point u) = z at ne ⊢
    induction z using OnePoint.rec with
    | infty => exact (ne rfl).elim
    | coe p => exact ⟨p,rfl⟩
  choose g hg using mem
  let k : Quot (fun a b ↦ ∃ e ∈ A, Γ.Joins e a b) → Plane := Quot.lift g (by
    intro u v eq
    exact OnePoint.coe_injective ((hg u).trans
      (((contractingEdgesOfDisjointCycles_aux_vert h u v).mpr (Quot.sound eq)).trans (hg v).symm)))
  refine ⟨⟨k,?_⟩,hg⟩
  rintro ⟨u⟩ ⟨v⟩ (e : g u = g v)
  exact (contractingEdgesOfDisjointCycles_aux_vert h u v).mp
    ((hg u).symm.trans ((congrArg ιₚ e).trans (hg v)))

private theorem contractingEdgesOfDisjointCycles_aux_add {δ : Drawing Γ} [Fintype E]
    {A : Set E} {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f)
    (op : IsOpen N) (out : OnePoint.infty ∉ N) {e : E} (he : e ∉ A)
    (sub : δ.edge e ⊆ N)
    (sep : Γ.imageVertex A (Γ.left e) ≠ Γ.imageVertex A (Γ.right e)) :
    ∃ g, Contracts δ (insert e A) N g := by
  obtain ⟨p,hp⟩ := contractingEdgesOfDisjointCycles_aux_pos h out
  have sh := (contractingEdgesOfDisjointCycles_aux_image h he
    (hp (Γ.left e)).symm (hp (Γ.right e)).symm).1 (p.injective.ne sep)
  let B := f '' δ.edge e
  have b : B ⊆ N := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.inside x (sub hx)
  have con : IsPreconnected B := by
    have pre := (Disk.DrawingFacts.arcFacts (testsAtLinkedBoundary_aux_arc sh).1).2.2.2.2.1
    have eq : (ϕ).symm '' (ϕ '' B) = B := by rw [← Set.image_comp];simp
    rw [← eq]
    exact pre.image _ (ϕ).symm.continuous.continuousOn
  let M := (fun j ↦ f '' δ.edge j) '' (insert e A)ᶜ
  obtain ⟨g,sg,images⟩ := (contractingEdgesOfDisjointCycles_aux_sweepArc sh).2.2.2.2 N
    (by rw [op.interior_eq];exact b) M ((Set.toFinite _).image _) (by
      rintro _ ⟨j,hj,rfl⟩
      rw [hp,hp]
      exact ⟨h.flat j (fun a ↦ hj (.inr a)),
        contractingEdgesOfDisjointCycles_aux_inter h he (fun a ↦ hj (.inl a.symm))⟩)
  have keep (j) (hj : j ∉ insert e A) := images _ (Set.mem_image_of_mem _ hj)
  refine ⟨g ∘ f,⟨sg.cont.comp h.cont,sg.onto.comp h.onto,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [Function.comp_apply,h.fix x hx,sg.fix _ hx]
  · intro x hx
    have mem := h.inside x hx
    by_contra miss
    change g (f x) ∉ N at miss
    rcases sg.fibers (f x) _ (sg.fix _ miss).symm with eq | m
    · exact miss (eq ▸ mem)
    exact miss (b m.2)
  · intro T hc
    exact h.pre _ (contractingEdgesOfDisjointCycles_aux_pre sg con hc)
  · rintro j (rfl | hj) x hx
    · exact (sg.collapse _ (Set.mem_image_of_mem f hx)).trans
        (sg.collapse _ (Set.mem_image_of_mem f (contractingEdgesOfDisjointCycles_aux_ends δ _).1)).symm
    exact congrArg g (h.collapse j hj x hx)
  · intro P H x y eq px
    have old := h.respects P (fun j hj ↦ H j (.inr hj))
    rcases sg.fibers (f x) (f y) eq with eq | ⟨⟨u,hu,eu⟩,v,hv,ev⟩
    · exact old x y eq px
    exact old v y ev (H e (.inl rfl) u hu v hv (old x u eu.symm px))
  · intro j hj
    rw [Set.image_comp]
    exact (keep j hj).1
  intro j jl jr x hx
  have old : Γ.ends A ⊆ Γ.ends (insert e A) :=
    Set.union_subset_union (Set.image_mono (Set.subset_insert ..)) (Set.image_mono (Set.subset_insert ..))
  have hj : j ∉ insert e A := fun a ↦ jl (.inl ⟨j,a,rfl⟩)
  have free (u : V) (hu : u ∉ Γ.ends (insert e A)) :
      f (δ.point (Γ.left e)) ≠ f (δ.point u) := by
    intro eq
    have heq := contractingEdgesOfDisjointCycles_aux_off h (fun a ↦ hu (old a)) eq.symm
    exact hu (.inl ⟨e,.inl rfl,contractingEdgesOfDisjointCycles_aux_points δ heq⟩)
  have miss : ιₚ (p (Γ.imageVertex A (Γ.left e))) ∉ f '' δ.edge j := by
    rw [hp]
    rintro ⟨z,hz,eq⟩
    rcases contractingEdgesOfDisjointCycles_aux_incidence h (e := j)
      (fun a ↦ hj (.inr a)) hz eq with a | a | a
    · rw [a] at hz
      rcases (δ.vertices _ _).mp hz with a | a
      · exact jl (.inl ⟨e,.inl rfl,a⟩)
      exact jr (.inl ⟨e,.inl rfl,a⟩)
    · exact free _ jl (eq.symm.trans (congrArg f a))
    exact free _ jr (eq.symm.trans (congrArg f a))
  exact ((keep j hj).2 miss _ (Set.mem_image_of_mem f hx)).trans
    (h.keep j (fun a ↦ jl (old a)) (fun a ↦ jr (old a)) x hx)

private theorem contractingEdgesOfDisjointCycles_aux_drawing {δ : Drawing Γ} {A : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f)
    (out : OnePoint.infty ∉ N) :
    ∃ δ' : Drawing (Γ.contract A), (∀ u, δ'.point (Γ.imageVertex A u) = f (δ.point u)) ∧
      ∀ e : ↥(Aᶜ), δ'.edge e = f '' δ.edge e := by
  obtain ⟨pos,hp⟩ := contractingEdgesOfDisjointCycles_aux_pos h out
  let edge (j : ↥(Aᶜ)) := f '' δ.edge j.val
  have shape (j : ↥(Aᶜ)) : if (Γ.contract A).left j = (Γ.contract A).right j then
      PolygonalCurve (edge j) ∧ ιₚ (pos ((Γ.contract A).left j)) ∈ edge j
    else PolygonalArc (edge j) (pos ((Γ.contract A).left j)) (pos ((Γ.contract A).right j)) := by
    have b := contractingEdgesOfDisjointCycles_aux_image h (e := j.val) j.property
      (hp _).symm (hp _).symm
    split
    · next eq =>
      refine ⟨b.2 (congrArg pos eq),?_⟩
      exact ⟨_,(contractingEdgesOfDisjointCycles_aux_ends δ j.val).1,(hp _).symm⟩
    next ne => exact b.1 (pos.injective.ne ne)
  have vertices (z) (j : ↥(Aᶜ)) : ιₚ (pos z) ∈ edge j ↔
      z = (Γ.contract A).left j ∨ z = (Γ.contract A).right j := by
    induction z using Quot.inductionOn with
    | h u =>
      change ιₚ (pos (Γ.imageVertex A u)) ∈ edge j ↔ _
      rw [hp]
      constructor
      · rintro ⟨x,hx,eq⟩
        rcases contractingEdgesOfDisjointCycles_aux_incidence h j.property hx eq with he | he | he
        · rw [he] at hx
          exact ((δ.vertices _ _).mp hx).imp (congrArg (Γ.imageVertex A)) (congrArg (Γ.imageVertex A))
        · exact .inl ((contractingEdgesOfDisjointCycles_aux_vert h _ _).mp
            (eq.symm.trans (congrArg f he)))
        exact .inr ((contractingEdgesOfDisjointCycles_aux_vert h _ _).mp
          (eq.symm.trans (congrArg f he)))
      rintro (e | e)
      · exact ⟨_,(contractingEdgesOfDisjointCycles_aux_ends δ _).1,
          ((contractingEdgesOfDisjointCycles_aux_vert h _ _).mpr e).symm⟩
      exact ⟨_,(contractingEdgesOfDisjointCycles_aux_ends δ _).2,
        ((contractingEdgesOfDisjointCycles_aux_vert h _ _).mpr e).symm⟩
  have meet (i j : ↥(Aᶜ)) (ne : i ≠ j) :
      edge i ∩ edge j ⊆ ({ιₚ (pos ((Γ.contract A).left i)),ιₚ (pos ((Γ.contract A).right i))} :
        Set Sphere) := by
    change edge i ∩ edge j ⊆ ({ιₚ (pos (Γ.imageVertex A (Γ.left i))), ιₚ (pos (Γ.imageVertex A (Γ.right i)))} : Set Sphere)
    rw [hp,hp]
    exact contractingEdgesOfDisjointCycles_aux_inter h i.property (fun e ↦ ne (Subtype.ext e))
  exact ⟨⟨pos,edge,shape,vertices,meet⟩,hp,fun _ ↦ rfl⟩

private theorem contractingEdgesOfDisjointCycles_aux_agrees {δ : Drawing Γ} {A : Set E}
    {N Nb : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ A N f) (sub : N ⊆ Nb)
    {δ' : Drawing (Γ.contract A)} (hp : ∀ u, δ'.point (Γ.imageVertex A u) = f (δ.point u))
    (he : ∀ e : ↥(Aᶜ), δ'.edge e = f '' δ.edge e) : AgreesOff δ A δ' Nb := by
  have eq (S : Set Sphere) : f '' S \ Nb = S \ Nb := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,miss⟩
      have fix := h.fix x (fun m ↦ miss (sub (h.inside _ m)))
      exact ⟨fix.symm ▸ hx,miss⟩
    exact fun hz ↦ ⟨⟨_,hz.1,h.fix _ (fun m ↦ hz.2 (sub m))⟩,hz.2⟩
  refine ⟨fun v ↦ ?_,fun j ↦ by rw [he,eq],?_⟩
  · rw [hp,← Set.image_singleton,eq]
  intro j jl jr
  rw [he,Set.image_congr (show Set.EqOn f id (δ.edge j) from h.keep _ jl jr),Set.image_id]

variable {q : ℕ}

private theorem contractingEdgesOfDisjointCycles_aux_zone {n : ℕ} (a b : Fin n) (ne : a ≠ b) :
    ∃ Z : Fin n → Prop, ¬ Z a ∧ Z b ∧ Z (finRotate n a) ∧
      ∀ j, j ≠ a → j ≠ b → (Z j ↔ Z (finRotate n j)) := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have step (j : Fin (n+1)) : (finRotate _ j).val = j.val+1 ∨
        (j.val = n ∧ (finRotate _ j).val = 0) := by
      rw [coe_finRotate]
      split
      · next e => exact .inr ⟨congrArg Fin.val e,rfl⟩
      exact .inl rfl
    rcases lt_or_gt_of_ne ne with h | h
    · refine ⟨fun j ↦ a < j ∧ j ≤ b,by simp,⟨h,le_rfl⟩,?_,?_⟩
      · have := step a
        omega
      intro j ja jb
      have := step j
      omega
    refine ⟨fun j ↦ a < j ∨ j ≤ b,by simp [h.not_ge],Or.inr le_rfl,?_,?_⟩
    · have := step a
      omega
    intro j ja jb
    have := step j
    omega

private theorem contractingEdgesOfDisjointCycles_aux_separate
    (C : Fin q → Γ.Cycle)
    (dis : Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex))
    (A : Set E) (sub : A ⊆ ⋃ i, range (C i).edge) (i : Fin q)
    (a b : Fin (C i).length) (ne : a ≠ b) (ha : (C i).edge a ∉ A) (hb : (C i).edge b ∉ A) :
    Γ.imageVertex A ((C i).vertex a) ≠ Γ.imageVertex A ((C i).vertex b) ∧
      Γ.imageVertex A ((C i).vertex a) ≠
        Γ.imageVertex A ((C i).vertex (finRotate _ a)) := by
  obtain ⟨Z,za,zb,zn,agree⟩ := contractingEdgesOfDisjointCycles_aux_zone a b ne
  let P (x : V) := ∃ j, (C i).vertex j = x ∧ Z j
  have eq (j) : P ((C i).vertex j) ↔ Z j := by
    constructor
    · rintro ⟨k,he,hk⟩
      exact (C i).vertex.injective he ▸ hk
    exact fun hz ↦ ⟨_,rfl,hz⟩
  have stable (e : E) (mem : e ∈ A) : P (Γ.left e) = P (Γ.right e) := by
    obtain ⟨k,j,rfl⟩ := Set.mem_iUnion.mp (sub mem)
    have same : P ((C k).vertex j) = P ((C k).vertex (finRotate _ j)) := by
      by_cases ki : k = i
      · subst k
        exact propext ((eq j).trans ((agree _ (fun h ↦ ha (h ▸ mem))
          (fun h ↦ hb (h ▸ mem))).trans (eq _).symm))
      have out (u) : ¬ P ((C k).vertex u) := by
        rintro ⟨v,ev,_⟩
        exact Set.disjoint_left.mp (dis ki) (Set.mem_range_self u) ⟨v,ev⟩
      exact propext (iff_of_false (out _) (out _))
    rcases contractingEdgesOfDisjointCycles_aux_step (C k) j with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r]
    · exact same
    exact same.symm
  let D : Quot (fun u v ↦ ∃ e ∈ A, Γ.Joins e u v) → Prop :=
    Quot.lift P (by
      rintro u v ⟨e,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact stable e h
      exact (stable e h).symm)
  have sep (j) (hj : Z j) :
      Γ.imageVertex A ((C i).vertex a) ≠ Γ.imageVertex A ((C i).vertex j) := by
    intro e
    have he : P ((C i).vertex a) = P ((C i).vertex j) := congrArg D e
    exact za ((eq a).mp (he.symm ▸ (eq j).mpr hj))
  exact ⟨sep _ zb,sep _ zn⟩

private theorem contractingEdgesOfDisjointCycles_aux_induct [Fintype E] (δ : Drawing Γ)
    (C : Fin q → Γ.Cycle)
    (dis : Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex))
    (F : Set E) (sub : F ⊆ ⋃ i, range (C i).edge) (proper : ∀ i, ¬ range (C i).edge ⊆ F)
    (N : Set Sphere) (op : IsOpen N) (out : OnePoint.infty ∉ N)
    (nb : δ.edges F ⊆ N) : ∃ f, Contracts δ F N f := by
  have fin := Set.toFinite F
  induction F,fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨id,continuous_id,surjective_id,fun _ _ ↦ rfl,fun _ hx ↦ hx,fun _ h ↦ h,
      fun _ h ↦ h.elim,fun _ _ x y eq h ↦ (show x = y from eq) ▸ h,
      fun e _ ↦ by rw [Set.image_id]; exact contractingEdgesOfDisjointCycles_aux_edges δ e,
      fun _ _ _ _ _ ↦ rfl⟩
  | @insert e F fresh _ ih =>
    have small := (Set.subset_insert e F).trans sub
    obtain ⟨f,h⟩ := ih small (fun i hi ↦ proper i (hi.trans (Set.subset_insert ..))) (by
      intro z hz
      obtain ⟨j,hj,m⟩ := Set.mem_iUnion₂.mp hz
      exact nb (Set.mem_iUnion₂.mpr ⟨j,.inr hj,m⟩))
    apply contractingEdgesOfDisjointCycles_aux_add h op out fresh
      (fun z hz ↦ nb (Set.mem_iUnion₂.mpr ⟨e,.inl rfl,hz⟩))
    obtain ⟨i,a,ea⟩ := Set.mem_iUnion.mp (sub (Set.mem_insert e F))
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := Set.not_subset.mp (proper i)
    have ne : a ≠ b := by rintro rfl; exact hb (.inl ea)
    have sep := (contractingEdgesOfDisjointCycles_aux_separate C dis F small i a b ne
      (ea.symm ▸ fresh) (fun h ↦ hb (.inr h))).2
    rw [← ea]
    rcases contractingEdgesOfDisjointCycles_aux_step (C i) a with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r]
    · exact sep
    exact sep.symm

private theorem contractingEdgesOfDisjointCycles_aux_skip {n m : ℕ} {X : Type}
    (j : Fin m → Fin n) (mono : StrictMono j) (v : Fin n → X)
    (step : ∀ i ∉ range j, v i = v (finRotate n i)) (i : Fin m) :
    v (finRotate n (j i)) = v (j (finRotate m i)) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
  cases n with
  | zero => exact (j i).elim0
  | succ n =>
  have along (a b : Fin (n+1)) (le : a ≤ b)
      (skip : ∀ z, a ≤ z → z < b → z ∉ range j) : v a = v b := by
    induction b using Fin.induction with
    | zero => rw [le_antisymm le (Fin.zero_le _)]
    | succ b ih =>
      rcases le.eq_or_lt with e | h
      · rw [e]
      have ab : a ≤ b.castSucc := Nat.le_of_lt_succ h
      have ne := skip b.castSucc ab Fin.castSucc_lt_succ
      have adj : finRotate (n+1) b.castSucc = b.succ := finRotate_of_lt b.isLt
      rw [ih ab (fun z hz ht ↦ skip _ hz (ht.trans Fin.castSucc_lt_succ)),step _ ne,adj]
  have next (a : Fin (n+1)) (ne : a ≠ Fin.last n) :
      (finRotate (n+1) a).val = a.val + 1 := coe_finRotate_of_ne_last ne
  cases i using Fin.lastCases with
  | cast i =>
    have adj : finRotate (m+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [adj]
    have lt := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have e := next _ (show j i.castSucc ≠ Fin.last n from (lt.trans_le (Fin.le_last _)).ne)
    apply along _ _ (by omega)
    rintro z h h' ⟨k,rfl⟩
    have h₁ : i.castSucc < k := mono.lt_iff_lt.mp (by omega)
    have h₂ : k < i.succ := mono.lt_iff_lt.mp h'
    exact h₁.not_ge (Nat.le_of_lt_succ h₂)
  | last =>
    rw [finRotate_last]
    have lo : v 0 = v (j 0) := by
      apply along _ _ (Fin.zero_le _)
      rintro z _ hz ⟨k,rfl⟩
      exact hz.not_ge (mono.monotone (Fin.zero_le k))
    rw [← lo]
    by_cases e : j (Fin.last m) = Fin.last n
    · rw [e,finRotate_last]
    have lt : j (Fin.last m) < finRotate _ (j (Fin.last m)) :=
      (lt_finRotate_iff_ne_last _).mpr e
    have skip (z) (hz : finRotate _ (j (Fin.last m)) ≤ z) : z ∉ range j := by
      rintro ⟨k,rfl⟩
      exact lt.not_ge (hz.trans (mono.monotone (Fin.le_last k)))
    rw [along _ (Fin.last n) (Fin.le_last _) (fun z hz _ ↦ skip z hz),
      step _ (skip _ (Fin.le_last _)),finRotate_last]

private theorem contractingEdgesOfDisjointCycles_aux_cycle (C : Fin q → Γ.Cycle)
    (dis : Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex))
    (F : Set E) (sub : F ⊆ ⋃ i, range (C i).edge) (i : Fin q)
    (proper : ¬ range (C i).edge ⊆ F) :
    ∃ D : (Γ.contract F).Cycle, range D.edge = {e | e.val ∈ range (C i).edge} := by
  let S := Finset.univ.filter (fun a ↦ (C i).edge a ∉ F)
  have mem (a) : a ∈ S ↔ (C i).edge a ∉ F := by simp [S]
  have pos : 0 < S.card := by
    obtain ⟨_,⟨a,rfl⟩,h⟩ := Set.not_subset.mp proper
    exact Finset.card_pos.mpr ⟨a,(mem a).mpr h⟩
  let e := S.orderIsoOfFin rfl
  let j := fun a ↦ (e a).val
  have mono : StrictMono j := fun _ _ h ↦ e.strictMono h
  have good (a) : (C i).edge (j a) ∉ F := (mem _).mp (e a).property
  have all (a) (h : (C i).edge a ∉ F) : a ∈ range j :=
    ⟨e.symm ⟨a,(mem _).mpr h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let v := Γ.imageVertex F ∘ (C i).vertex
  have skip := contractingEdgesOfDisjointCycles_aux_skip j mono v (by
    intro a miss
    have h : (C i).edge a ∈ F := by_contra fun ha ↦ miss (all _ ha)
    exact Quot.sound (show ∃ t ∈ F, Γ.Joins t ((C i).vertex a)
      ((C i).vertex (finRotate _ a)) from ⟨_,h,(C i).follows a⟩))
  have inj : Injective (v ∘ j) := by
    intro a b h
    by_contra n
    exact (contractingEdgesOfDisjointCycles_aux_separate C dis F sub i _ _
      (mono.injective.ne n) (good a) (good b)).1 h
  let l : Fin S.card ↪ ↥(Fᶜ) :=
    ⟨fun a ↦ ⟨(C i).edge (j a),good a⟩,fun _ _ h ↦
      mono.injective ((C i).edge.injective (congrArg Subtype.val h))⟩
  have follows (a) :
      (Γ.contract F).Joins (l a) (v (j a)) (v (j (finRotate _ a))) := by
    rw [← skip]
    rcases (C i).follows (j a) with ⟨s,t⟩ | ⟨s,t⟩
    · exact .inl ⟨congrArg (Γ.imageVertex F) s,congrArg (Γ.imageVertex F) t⟩
    exact .inr ⟨congrArg (Γ.imageVertex F) s,congrArg (Γ.imageVertex F) t⟩
  refine ⟨⟨_,pos,⟨_,inj⟩,l,follows⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨j a,rfl⟩
  rintro y ⟨a,ha⟩
  obtain ⟨b,rfl⟩ := all a (ha.symm ▸ y.property)
  exact ⟨b,Subtype.ext ha⟩

private theorem contractingEdgesOfDisjointCycles_aux_arcJoin {A B : Set Ω} {x y z : Ω}
    (hA : Disk.Arc A x y) (hB : Disk.Arc B y z) (meet : A ∩ B ⊆ {y}) :
    Disk.Arc (A ∪ B) x z := by
  obtain ⟨g,cg,ig,gx,gy,eg⟩ := Disk.DrawingFacts.param hA
  obtain ⟨k,ck,ik,ky,kz,ek⟩ := Disk.DrawingFacts.param hB
  let f (t : ℝ) := if t ≤ 1 then g t else k (t-1)
  have left (t) (le : t ≤ 1) : f t = g t := ite_eq_left le
  have right (t : ℝ) (le : 1 ≤ t) : f t = k (t-1) := by
    rcases le.eq_or_lt with rfl | h
    · simp [f,gy,ky]
    exact ite_eq_right h.not_ge
  have shift (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 2) : t - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr lo, by linarith⟩
  have across {t u : ℝ} (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Ioc 1 2) (he : f t = f u) :
      False := by
    rw [left _ ht.2, right _ hu.1.le] at he
    have ku := shift _ hu.1.le hu.2
    have eq : k (u-1) = y := meet ⟨eg ▸ ⟨t,ht,he⟩,ek ▸ Set.mem_image_of_mem k ku⟩
    have := ik ku (show 0 ∈ Set.Icc (0 : ℝ) 1 by simp) (eq.trans ky.symm)
    linarith [hu.1]
  have cf : Continuous f := by
    apply cg.if_le (ck.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    intro t ht
    change t = 1 at ht
    simp [ht,gy,ky]
  have inj : Set.InjOn f (Set.Icc 0 2) := by
    intro t ht u hu he
    rcases le_or_gt t 1 with h | h <;> rcases le_or_gt u 1 with j | j
    · rw [left _ h, left _ j] at he
      exact ig ⟨ht.1,h⟩ ⟨hu.1,j⟩ he
    · exact (across ⟨ht.1,h⟩ ⟨j,hu.2⟩ he).elim
    · exact (across ⟨hu.1,j⟩ ⟨h,ht.2⟩ he.symm).elim
    rw [right _ h.le, right _ j.le] at he
    exact sub_left_inj.mp (ik (shift _ h.le ht.2) (shift _ j.le hu.2) he)
  have a : f '' Set.Icc 0 1 = A :=
    (Set.image_congr (fun t (ht : t ∈ Set.Icc 0 1) ↦ left t ht.2)).trans eg
  have b : f '' Set.Icc 1 2 = B := by
    rw [← ek]
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,shift t ht.1 ht.2,(right _ ht.1).symm⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨t+1, ⟨by linarith [ht.1],by linarith [ht.2]⟩, by
      rw [right _ (by linarith [ht.1]),add_sub_cancel_right]⟩
  have h := Disk.DrawingFacts.arcOfInterval f (by norm_num) cf.continuousOn inj
  rw [← Set.Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1:ℝ) ≤ 2),
    Set.image_union,a,b,left _ (by norm_num),right _ (by norm_num),gx] at h
  norm_num [kz] at h
  exact h

private theorem contractingEdgesOfDisjointCycles_aux_ring {n : ℕ}
    (x : Fin n → Sphere) (A : Fin n → Set Sphere) (pos : 2 ≤ n) (inj : Injective x)
    (flat : Flat (⋃ i, A i))
    (arc : ∀ i, Disk.Arc (ϕ '' A i) (ϕ (x i)) (ϕ (x (finRotate n i))))
    (meet : ∀ i j, i ≠ j → A i ∩ A j ⊆
      ({x i,x (finRotate n i)} ∩ {x j,x (finRotate n j)} : Set Sphere)) :
    PolygonalCurve (⋃ i, A i) := by
  cases n with
  | zero => omega
  | succ n =>
  have next (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  let B := ⋃ i : Fin n, A i.castSucc
  let j := Fin.last n
  have eq : (⋃ i, A i) = B ∪ A j := by
    ext z
    simp only [B,Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.lastCases with
      | last => exact .inr hi
      | cast i => exact .inl ⟨i,hi⟩
    rintro (⟨i,hi⟩ | h)
    · exact ⟨_,hi⟩
    exact ⟨_,h⟩
  have chain : Disk.Arc (ϕ '' B) (ϕ (x 0)) (ϕ (x j)) := by
    apply thickeningArcs_aux_chainGen (fun S p q ↦ Disk.Arc (ϕ '' S) (ϕ p) (ϕ q))
      _ x (fun i ↦ A i.castSucc) (by omega) inj
    · intro i
      simpa only [next] using arc i.castSucc
    · intro i k ne
      simpa only [next] using meet i.castSucc k.castSucc ((Fin.castSucc_injective _).ne ne)
    intro S T p r q a b _ hm
    rw [Set.image_union]
    apply contractingEdgesOfDisjointCycles_aux_arcJoin a b
    rw [← Set.image_inter (ϕ).injective, ← Set.image_singleton]
    exact Set.image_mono hm
  have last := Disk.DrawingFacts.reverse (arc (Fin.last n))
  rw [finRotate_last] at last
  have cross : (ϕ '' B) ∩ (ϕ '' A j) = {ϕ (x 0),ϕ (x j)} := by
    apply Set.Subset.antisymm
    · rw [← Set.image_inter (ϕ).injective]
      rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      have e := (meet i.castSucc (Fin.last n) (Fin.castSucc_ne_last i) ⟨hi,hz'⟩).2
      rw [finRotate_last] at e
      rcases e with e | e
      · exact .inr (congrArg ϕ e)
      exact .inl (congrArg ϕ (Set.mem_singleton_iff.mp e))
    obtain ⟨_,a,b,_⟩ := Disk.DrawingFacts.arcFacts chain
    obtain ⟨_,c,d,_⟩ := Disk.DrawingFacts.arcFacts last
    exact Set.insert_subset ⟨a,c⟩ (Set.singleton_subset_iff.mpr ⟨b,d⟩)
  obtain ⟨f,hc,per,hi,h₁,h₂⟩ := gluingDisks_aux_concat chain last cross
  apply contractingEdgesOfDisjointCycles_aux_closedCurve flat hc hi _ per
  rw [eq,Set.image_union,← h₁,← h₂,← Set.image_union,
    Set.Icc_union_Icc_eq_Icc zero_le_one (by norm_num)]

private theorem contractingEdgesOfDisjointCycles_aux_polygon (δ : Drawing Γ) (C : Γ.Cycle) :
    PolygonalCurve (δ.curve C) := by
  let A i := δ.edge (C.edge i)
  have eq : δ.curve C = ⋃ i, A i := by
    ext z
    simp [Drawing.curve, Drawing.edges, A]
  rw [eq]
  by_cases pos : 2 ≤ C.length
  · have ne (i) : C.vertex i ≠ C.vertex (finRotate C.length i) := by
      apply C.vertex.injective.ne
      exact Ne.symm (Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le pos]; simp))
    apply contractingEdgesOfDisjointCycles_aux_ring (δ.point ∘ C.vertex) A pos
      ((contractingEdgesOfDisjointCycles_aux_points δ).comp C.vertex.injective)
      (contractingEdgesOfDisjointCycles_aux_all _ fun _ ↦
        contractingEdgesOfDisjointCycles_aux_edges δ _)
    · intro i
      have h := δ.shape (C.edge i)
      have diff : Γ.left (C.edge i) ≠ Γ.right (C.edge i) := by
        rcases contractingEdgesOfDisjointCycles_aux_step C i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
        · exact ne i
        exact (ne i).symm
      rw [ite_eq_right diff] at h
      rcases contractingEdgesOfDisjointCycles_aux_step C i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at h
      · exact (testsAtLinkedBoundary_aux_arc h).1
      exact Disk.DrawingFacts.reverse (testsAtLinkedBoundary_aux_arc h).1
    intro i j ij z hz
    have ends (k) := (thickeningArcs_aux_edge δ (ne k) (C.follows k)).2
    exact ⟨(ends i).subset (δ.meet _ _ (C.edge.injective.ne ij) hz),
      (ends j).subset (δ.meet _ _ (C.edge.injective.ne ij.symm) ⟨hz.2,hz.1⟩)⟩
  let i : Fin C.length := ⟨0,C.positive⟩
  have all (j : Fin C.length) : j = i := Fin.ext (by dsimp [i]; omega)
  have union : (⋃ j, A j) = A i := by
    apply Set.Subset.antisymm _ (Set.subset_iUnion _ i)
    exact Set.iUnion_subset fun j ↦ (congrArg A (all j)).subset
  have h := C.follows i
  rw [all (finRotate _ i)] at h
  have loop : Γ.left (C.edge i) = Γ.right (C.edge i) := by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> exact a.trans b.symm
  rw [union]
  have sh := δ.shape (C.edge i)
  rw [ite_eq_left loop] at sh
  exact sh.1

private theorem contractingEdgesOfDisjointCycles_aux_around {n : ℕ} (P : Fin n → Prop)
    (step : ∀ a, P a → P (finRotate n a)) (a : Fin n) (ha : P a) : ∀ b, P b := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
  have along (i : Fin (n+1)) (hi : P i) (j : Fin (n+1)) (le : i ≤ j) : P j := by
    induction j using Fin.induction with
    | zero => exact le_antisymm le (Fin.zero_le _) ▸ hi
    | succ j ih =>
      rcases le.eq_or_lt with e | h
      · exact e ▸ hi
      have next : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [← next]
      exact step _ (ih (Nat.le_of_lt_succ h))
  have atZero := step _ (along a ha (Fin.last n) (Fin.le_last _))
  rw [finRotate_last] at atZero
  exact fun b ↦ along 0 atZero b (Fin.zero_le b)

private theorem contractingEdgesOfDisjointCycles_aux_curveImage {δ : Drawing Γ} {F : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ F N f)
    {δ' : Drawing (Γ.contract F)} (he : ∀ e : ↥(Fᶜ), δ'.edge e = f '' δ.edge e)
    {C : Γ.Cycle} {D : (Γ.contract F).Cycle}
    (hd : range D.edge = {e | e.val ∈ range C.edge}) :
    δ'.curve D = f '' δ.curve C := by
  have alive (a) (surv : C.edge a ∉ F) : f '' δ.edge (C.edge a) ⊆ δ'.curve D := by
    let e : ↥(Fᶜ) := ⟨_,surv⟩
    have mem : e ∈ range D.edge := hd.symm.subset (Set.mem_range_self a)
    exact fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨e,mem,(he e).symm.subset hz⟩
  have vertex (a) : δ.point (C.vertex a) ∈ δ.edge (C.edge a) :=
    (δ.vertices _ _).mpr ((contractingEdgesOfDisjointCycles_aux_joined
      (C.follows a) _).mpr (.inl rfl))
  let Miss (a) := f (δ.point (C.vertex a)) ∉ δ'.curve D
  have step (a) (ha : Miss a) : Miss (finRotate _ a) := by
    have contracted : C.edge a ∈ F := by_contra fun n ↦
      ha (alive a n (Set.mem_image_of_mem f (vertex a)))
    have next : δ.point (C.vertex (finRotate _ a)) ∈ δ.edge (C.edge a) :=
      (δ.vertices _ _).mpr ((contractingEdgesOfDisjointCycles_aux_joined
        (C.follows a) _).mpr (.inr rfl))
    unfold Miss at *
    rwa [h.collapse _ contracted _ next,← h.collapse _ contracted _ (vertex a)]
  have onCurve (a) : f (δ.point (C.vertex a)) ∈ δ'.curve D := by
    by_contra miss
    let b : Fin D.length := ⟨0,D.positive⟩
    obtain ⟨k,eq⟩ := (show (D.edge b).val ∈ range C.edge from
      hd.subset (Set.mem_range_self b))
    have surv : C.edge k ∉ F := eq.symm ▸ (D.edge b).property
    exact contractingEdgesOfDisjointCycles_aux_around Miss step a miss k
      (alive _ surv (Set.mem_image_of_mem f (vertex k)))
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨e,mem,hit⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨z,hz,rfl⟩ := (he e).subset hit
    exact ⟨_,Set.mem_iUnion₂.mpr ⟨e.val,hd.subset mem,hz⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨_,⟨a,rfl⟩,hit⟩ := Set.mem_iUnion₂.mp hz
  by_cases mem : C.edge a ∈ F
  · rw [h.collapse _ mem _ hit,← h.collapse _ mem _ (vertex a)]
    exact onCurve _
  exact alive _ mem (Set.mem_image_of_mem f hit)

private theorem contractingEdgesOfDisjointCycles_aux_saturated {δ : Drawing Γ} {F : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ F N f)
    (C : Fin q → Γ.Cycle)
    (dis : Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex))
    (sub : F ⊆ ⋃ i, range (C i).edge) (i : Fin q) (x : Sphere) :
    f x ∈ f '' δ.curve (C i) ↔ x ∈ δ.curve (C i) := by
  refine ⟨?_, Set.mem_image_of_mem f⟩
  rintro ⟨z,hz,eq⟩
  refine h.respects (· ∈ δ.curve (C i)) ?_ z x eq hz
  intro e he a ha b hb mem
  obtain ⟨j,ej⟩ := Set.mem_iUnion.mp (sub he)
  by_cases ji : j = i
  · exact Set.mem_iUnion₂.mpr ⟨e,ji ▸ ej,hb⟩
  obtain ⟨g,gi,hg⟩ := Set.mem_iUnion₂.mp mem
  by_cases ge : g = e
  · exact Set.mem_iUnion₂.mpr ⟨e,ge ▸ gi,hb⟩
  have ends (k) (l) (hl : l ∈ range (C k).edge) (u) (hu : δ.point u ∈ δ.edge l) :
      u ∈ range (C k).vertex := by
    obtain ⟨t,rfl⟩ := hl
    rcases (contractingEdgesOfDisjointCycles_aux_joined ((C k).follows t) u).mp
      ((δ.vertices u _).mp hu) with rfl | rfl <;> exact Set.mem_range_self _
  have no (u : V) (eau : a = δ.point u) : False :=
    Set.disjoint_left.mp (dis ji) (ends _ e ej u (eau ▸ ha)) (ends _ g gi u (eau ▸ hg))
  rcases δ.meet _ _ (Ne.symm ge) ⟨ha,hg⟩ with l | r
  · exact (no _ l).elim
  exact (no _ r).elim

private theorem contractingEdgesOfDisjointCycles_aux_closure {A : Set Sphere}
    (ha : PolygonalCurve A) {x : Sphere} (hx : x ∉ A) :
    closure (connectedComponentIn Aᶜ x) = connectedComponentIn Aᶜ x ∪ A := by
  apply Set.image_injective.mpr (ϕ).injective
  rw [Homeomorph.image_closure, Set.image_union]
  exact Disk.DrawingFacts.componentClosure (testsAtLinkedBoundary_aux_curve ha).1
    (testsAtLinkedBoundary_aux_side ⟨x,hx,rfl⟩)

/-- Each closed side pulls back to the corresponding closed side, including
the contracted portions of the boundary. -/
private theorem contractingEdgesOfDisjointCycles_aux_sides {δ : Drawing Γ} {F : Set E}
    {N : Set Sphere} {f : Sphere → Sphere} (h : Contracts δ F N f)
    {A B : Set Sphere} (ha : PolygonalCurve A) (hb : PolygonalCurve B)
    (sat : ∀ z, f z ∈ B ↔ z ∈ A) {x : Sphere} (hx : x ∉ A) :
    f ⁻¹' closure (connectedComponentIn Bᶜ (f x)) = closure (connectedComponentIn Aᶜ x) := by
  let S := connectedComponentIn Aᶜ x
  let T := connectedComponentIn Bᶜ (f x)
  have out : f x ∉ B := (sat _).not.mpr hx
  have src : x ∈ S := mem_connectedComponentIn hx
  have tgt : f x ∈ T := mem_connectedComponentIn out
  have back : f ⁻¹' T ⊆ S := by
    apply (h.pre T isPreconnected_connectedComponentIn).subset_connectedComponentIn
      (show x ∈ f ⁻¹' T from tgt)
    exact fun z hz ↦ (sat z).not.mp (connectedComponentIn_subset _ _ hz)
  have forth : f '' S ⊆ T := by
    have pre : IsPreconnected S := isPreconnected_connectedComponentIn
    apply (pre.image f h.cont.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem f src)
    rintro _ ⟨z,hz,rfl⟩
    exact (sat z).not.mpr (connectedComponentIn_subset _ _ hz)
  apply Set.Subset.antisymm
  · rw [contractingEdgesOfDisjointCycles_aux_closure hb out,
      contractingEdgesOfDisjointCycles_aux_closure ha hx]
    rintro z (hz | hz)
    · exact Or.inl (back hz)
    exact Or.inr ((sat _).mp hz)
  exact closure_minimal (fun z hz ↦ subset_closure (forth (Set.mem_image_of_mem f hz)))
    (isClosed_closure.preimage h.cont)

private theorem contractingEdgesOfDisjointCycles_aux_plane {A : Set Sphere} (h : Flat A) :
    OnePoint.infty ∉ A := by
  induction h with
  | empty => simp
  | line a b =>
    rintro ⟨z,_,eq⟩
    exact OnePoint.coe_ne_infty _ eq
  | union _ _ s t => exact fun h ↦ h.elim s t

/-- Lemma D.55 (Contracting edges of disjoint cycles). Contracting no whole
cycle allows a polygonal drawing fixed off the given neighborhood and on
unaffected edges. Each cycle survives, possibly as a loop, preserving sides. -/
theorem contractingEdgesOfDisjointCycles [Fintype V] [Fintype E] (Γ : Multigraph V E)
    (δ : Drawing Γ) (q : ℕ) (C : Fin q → Γ.Cycle)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex))
    (F : Set E) (hF : F ⊆ ⋃ i, range (C i).edge) (hproper : ∀ i, ¬ range (C i).edge ⊆ F)
    (Nb : Set Sphere) (hNb : δ.edges F ⊆ interior Nb) :
    ∃ δ' : Drawing (Γ.contract F), AgreesOff δ F δ' Nb ∧
      ∀ i, PreservesCycle δ F δ' Nb (C i) := by
  let N := interior Nb ∩ ({OnePoint.infty} : Set Sphere)ᶜ
  have op : IsOpen N := isOpen_interior.inter isClosed_singleton.isOpen_compl
  have out : OnePoint.infty ∉ N := fun m ↦ m.2 rfl
  have sub : N ⊆ Nb := fun _ h ↦ interior_subset h.1
  have nb : δ.edges F ⊆ N := by
    intro z hz
    refine ⟨hNb hz,?_⟩
    rintro (rfl : z = OnePoint.infty)
    obtain ⟨e,_,hit⟩ := Set.mem_iUnion₂.mp hz
    exact contractingEdgesOfDisjointCycles_aux_plane
      (contractingEdgesOfDisjointCycles_aux_edges δ e) hit
  obtain ⟨f,h⟩ := contractingEdgesOfDisjointCycles_aux_induct δ C hdisjoint F hF hproper N op out nb
  obtain ⟨δ',hp,he⟩ := contractingEdgesOfDisjointCycles_aux_drawing h out
  refine ⟨δ',contractingEdgesOfDisjointCycles_aux_agrees h sub hp he,fun i ↦ ?_⟩
  obtain ⟨D,hd⟩ := contractingEdgesOfDisjointCycles_aux_cycle C hdisjoint F hF i (hproper i)
  have ha := contractingEdgesOfDisjointCycles_aux_polygon δ (C i)
  have hb := contractingEdgesOfDisjointCycles_aux_polygon δ' D
  have sat (z) : f z ∈ δ'.curve D ↔ z ∈ δ.curve (C i) := by
    rw [contractingEdgesOfDisjointCycles_aux_curveImage h he hd]
    exact contractingEdgesOfDisjointCycles_aux_saturated h C hdisjoint hF i z
  refine ⟨D,hd,hb,?_⟩
  intro x hx y hy
  have fx := h.fix x (fun m ↦ hx (Or.inl (sub m)))
  have fy := h.fix y (fun m ↦ hy (Or.inl (sub m)))
  have xo : x ∉ δ.curve (C i) := fun m ↦ hx (Or.inr m)
  have yo : y ∉ δ.curve (C i) := fun m ↦ hy (Or.inr m)
  have xo' := (sat x).not.mpr xo
  have yo' := (sat y).not.mpr yo
  have eq := contractingEdgesOfDisjointCycles_aux_sides h ha hb sat xo
  have same := Set.ext_iff.mp eq y
  rw [Set.mem_preimage,contractingEdgesOfDisjointCycles_aux_closure hb xo',
    contractingEdgesOfDisjointCycles_aux_closure ha xo,Set.mem_union,Set.mem_union,
    or_iff_left yo',or_iff_left yo,fx,fy] at same
  rw [fx] at xo'
  exact ⟨fun hit ↦ ⟨xo,same.mp hit.2⟩, fun hit ↦ ⟨xo',same.mpr hit.2⟩⟩

end
end GroupOptimization.DeltaModularIP.DiskAmalgam
end
