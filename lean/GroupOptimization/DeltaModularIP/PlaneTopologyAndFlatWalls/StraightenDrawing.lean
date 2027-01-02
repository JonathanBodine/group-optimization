import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PolygonalPaths

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Metric Filter
open scoped Topology

private theorem straightenDrawing_aux_separate {I : Type} [Finite I] (K : I → Set ℂ)
    (compact : ∀ i, IsCompact (K i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, Disjoint (K i) (K j) →
      Disjoint (cthickening r (K i)) (cthickening r (K j)) := by
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, Disjoint (K i) (K j) →
      Disjoint (cthickening r (K i)) (cthickening r (K j)) := by
    apply (eventually_all_finite (Set.finite_univ (α := I))).mpr _ |>.mono
      (fun _ h i ↦ h i trivial)
    intro i _
    apply (eventually_all_finite (Set.finite_univ (α := I))).mpr _ |>.mono
      (fun _ h j ↦ h j trivial)
    intro j _
    by_cases dis : Disjoint (K i) (K j)
    · obtain ⟨d,hd,h⟩ := dis.exists_cthickenings (compact i) (compact j).isClosed
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr _
      exact h.mono (cthickening_mono hr.le _) (cthickening_mono hr.le _)
    exact Eventually.of_forall fun _ h ↦ (dis h).elim
  exact (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin) ev).exists

-- Cut the edge between its last visit to the initial disk and its next
-- visit to the final disk. The compact middle includes both exit points.
private theorem straightenDrawing_aux_exit (f : ℝ → ℂ) (ct : Continuous f) (a b : ℂ)
    (h₀ : f 0 = a) (h₁ : f 1 = b) {r : ℝ} (hr : 0 < r)
    (dis : Disjoint (closedBall a r) (closedBall b r)) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ Dist.dist (f s) a = r ∧ Dist.dist (f t) b = r ∧
      ∀ u ∈ Set.Icc s t, r ≤ Dist.dist (f u) a ∧ r ≤ Dist.dist (f u) b := by
  have hit₀ : f 0 ∈ closedBall a r := by rw [h₀]; exact mem_closedBall_self hr.le
  have hit₁ : f 1 ∈ closedBall b r := by rw [h₁]; exact mem_closedBall_self hr.le
  obtain ⟨s,⟨hs,sa⟩,last⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right
    ((isClosed_closedBall (x := a) (ε := r)).preimage ct)).exists_isGreatest
    ⟨0,⟨le_rfl,zero_le_one⟩,hit₀⟩
  obtain ⟨t,⟨ht,tb⟩,first⟩ := ((isCompact_Icc (a := s) (b := 1)).inter_right
    ((isClosed_closedBall (x := b) (ε := r)).preimage ct)).exists_isLeast
    ⟨1,⟨hs.2,le_rfl⟩,hit₁⟩
  have lt : s < t := ht.1.lt_of_ne (fun e ↦ Set.disjoint_left.mp dis
    (show f s ∈ closedBall a r from sa) (e.symm ▸ (show f t ∈ closedBall b r from tb)))
  have left : Dist.dist (f s) a = r := by
    apply (mem_closedBall.mp sa).eq_of_not_lt
    intro h
    obtain ⟨δ,hd,sub⟩ := Metric.isOpen_iff.mp
      ((isOpen_ball (x := a) (ε := r)).preimage ct) s h
    obtain ⟨w,sw,hw⟩ := exists_between (lt_min lt (lt_add_of_pos_right s hd))
    have mem : w ∈ ball s δ := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr sw)]
      linarith [(lt_min_iff.mp hw).2]
    exact sw.not_ge (last ⟨⟨hs.1.trans sw.le,(lt_min_iff.mp hw).1.le.trans ht.2⟩,
      show f w ∈ closedBall a r from ball_subset_closedBall (sub mem)⟩)
  have right : Dist.dist (f t) b = r := by
    apply (mem_closedBall.mp tb).eq_of_not_lt
    intro h
    obtain ⟨δ,hd,sub⟩ := Metric.isOpen_iff.mp
      ((isOpen_ball (x := b) (ε := r)).preimage ct) t h
    obtain ⟨w,hw,wt⟩ := exists_between (max_lt lt (sub_lt_self t hd))
    have mem : w ∈ ball t δ := by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr wt)]
      linarith [(max_lt_iff.mp hw).2]
    exact wt.not_ge (first ⟨⟨(max_lt_iff.mp hw).1.le,wt.le.trans ht.2⟩,
      show f w ∈ closedBall b r from ball_subset_closedBall (sub mem)⟩)
  refine ⟨s,t,hs.1,lt,ht.2,left,right,fun u hu ↦ ⟨?_,?_⟩⟩
  · by_contra! h
    have le : u ≤ s := last ⟨⟨hs.1.trans hu.1,hu.2.trans ht.2⟩,h.le⟩
    exact h.ne (le.antisymm hu.1 ▸ left)
  by_contra! h
  have le : t ≤ u := first ⟨⟨hu.1,hu.2.trans ht.2⟩,h.le⟩
  exact h.ne (le.antisymm hu.2 ▸ right)

private theorem straightenDrawing_aux_radius {a x z : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : Dist.dist x a = r) (hz : z ∈ segment ℝ a x) :
    z ∈ closedBall a r ∧ (r ≤ Dist.dist z a → z = x) ∧
      (z ≠ a → x - a = (Dist.dist z a / r)⁻¹ • (z - a)) := by
  rw [segment_eq_image'] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  dsimp only
  have eq : Dist.dist (a + u • (x - a)) a = u*r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,
      ← dist_eq_norm,hx]
  refine ⟨mem_closedBall.mpr (eq.le.trans (mul_le_of_le_one_left hr.le hu.2)),?_,?_⟩
  · intro h
    have : u = 1 := hu.2.antisymm (le_of_mul_le_mul_right (by rw [one_mul,← eq]; exact h) hr)
    simp [this]
  intro ne
  rw [eq,mul_div_cancel_right₀ _ hr.ne',add_sub_cancel_left,inv_smul_smul₀]
  exact fun h ↦ ne (by simp [h])

variable {V E : Type} {G : PlaneWall.Graph V E} {v : V → ℂ} {C : E → Set ℂ}

private theorem straightenDrawing_aux_middle [Fintype V] [Fintype E]
    (inc : Incidences G v C) (diff : ∀ e, G e false ≠ G e true)
    (paths : ∀ e, ∃ f : ℝ → ℂ, Continuous f ∧ f 0 = v (G e false) ∧ f 1 = v (G e true) ∧
      f '' Set.Icc 0 1 = C e) :
    ∃ (r : ℝ) (M : E → Set ℂ) (p : E → Bool → ℂ), 0 < r ∧
      (∀ i j, i ≠ j → Disjoint (closedBall (v i) r) (closedBall (v j) r)) ∧
      (∀ e, IsCompact (M e) ∧ IsConnected (M e) ∧ M e ⊆ C e) ∧
      (∀ e b, p e b ∈ M e ∧ Dist.dist (p e b) (v (G e b)) = r) ∧
      ∀ e, ∀ z ∈ M e, ∀ i, r ≤ Dist.dist z (v i) := by
  choose f ct h₀ h₁ cover using paths
  let K : V ⊕ E → Set ℂ := Sum.elim (fun u ↦ {v u}) C
  have comp (i) : IsCompact (K i) := by
    cases i with
    | inl u => exact isCompact_singleton
    | inr e =>
      change IsCompact (C e)
      rw [← cover]
      exact isCompact_Icc.image (ct e)
  obtain ⟨r,hr,sep⟩ := straightenDrawing_aux_separate K comp
  have dis (i j) (ne : i ≠ j) : Disjoint (closedBall (v i) r) (closedBall (v j) r) :=
    (sep (.inl i) (.inl j) (Set.disjoint_singleton.mpr (inc.1.ne ne))).mono
      (closedBall_subset_cthickening_singleton _ _) (closedBall_subset_cthickening_singleton _ _)
  choose s t hs lt ht left right away using fun e ↦
    straightenDrawing_aux_exit _ (ct e) _ _ (h₀ e) (h₁ e) hr (dis _ _ (diff e))
  let M (e : E) := f e '' Set.Icc (s e) (t e)
  have sub (e) : M e ⊆ C e := by
    rw [← cover]; exact Set.image_mono (Set.Icc_subset_Icc (hs e) (ht e))
  refine ⟨r,M,fun e b ↦ if b then f e (t e) else f e (s e),hr,dis,
    fun e ↦ ⟨isCompact_Icc.image (ct e),(isConnected_Icc (lt e).le).image _ (ct e).continuousOn,
      sub e⟩,?_,?_⟩
  · intro e b
    cases b
    · exact ⟨⟨_,Set.left_mem_Icc.mpr (lt e).le,rfl⟩,left e⟩
    exact ⟨⟨_,Set.right_mem_Icc.mpr (lt e).le,rfl⟩,right e⟩
  rintro e _ ⟨u,hu,rfl⟩ i
  by_cases h : v i ∈ C e
  · obtain ⟨b,rfl⟩ := (inc.2.1 e i).mp h
    cases b
    · exact (away e u hu).1
    exact (away e u hu).2
  have dv := sep (.inl i) (.inr e) (Set.disjoint_singleton_left.mpr h)
  by_contra! h'
  exact Set.disjoint_left.mp dv (closedBall_subset_cthickening_singleton (v i) r h'.le)
    (self_subset_cthickening _ (sub e ⟨u,hu,rfl⟩))

private theorem straightenDrawing_aux_neighborhoods [Fintype V] [Fintype E]
    (inc : Incidences G v C) {r : ℝ} (M : E → Set ℂ) (p : E → Bool → ℂ) (hr : 0 < r)
    (comp : ∀ e, IsCompact (M e) ∧ IsConnected (M e) ∧ M e ⊆ C e)
    (ends : ∀ e b, p e b ∈ M e ∧ Dist.dist (p e b) (v (G e b)) = r)
    (away : ∀ e, ∀ z ∈ M e, ∀ i, r ≤ Dist.dist z (v i)) :
    ∃ U : E → Set ℂ, (∀ e, IsOpen (U e) ∧ M e ⊆ U e) ∧
      (∀ e i, v i ∉ U e) ∧ Pairwise (fun e f ↦ Disjoint (U e) (U f)) ∧
      ∀ e f, e ≠ f → ∀ b, Disjoint (U e) (segment ℝ (v (G f b)) (p f b)) := by
  have miss (e i) : v i ∉ M e := fun h ↦ (hr.not_ge (by simpa using away e _ h i))
  have pair : Pairwise (fun e f ↦ Disjoint (M e) (M f)) := by
    intro e f ne
    apply Set.disjoint_left.mpr
    intro z he hf
    obtain ⟨i,_,rfl⟩ := inc.2.2 e f ne ⟨(comp e).2.2 he,(comp f).2.2 hf⟩
    exact miss _ _ he
  let K : E ⊕ V ⊕ (E × Bool) → Set ℂ := Sum.elim M (Sum.elim (fun i ↦ {v i})
    fun j ↦ segment ℝ (v (G j.1 j.2)) (p j.1 j.2))
  have compact (i) : IsCompact (K i) := by
    rcases i with e | i | ⟨e,b⟩
    · exact (comp e).1
    · exact isCompact_singleton
    change IsCompact (segment ℝ _ _)
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ε,he,sep⟩ := straightenDrawing_aux_separate K compact
  let U (e : E) := thickening ε (M e)
  have avoid (e i) (d : Disjoint (M e) (K i)) : Disjoint (U e) (K i) :=
    (sep (.inl e) i d).mono (thickening_subset_cthickening _ _) (self_subset_cthickening _)
  refine ⟨U,fun _ ↦ ⟨isOpen_thickening,self_subset_thickening he _⟩,?_,?_,?_⟩
  · exact fun e i ↦ Set.disjoint_singleton_right.mp
      (avoid e (.inr (.inl i)) (Set.disjoint_singleton_right.mpr (miss e i)))
  · intro e f ne
    exact (sep (.inl e) (.inl f) (pair ne)).mono
      (thickening_subset_cthickening _ _) (thickening_subset_cthickening _ _)
  intro e f ne b
  apply avoid e (.inr (.inr (f,b)))
  apply Set.disjoint_left.mpr
  intro z hz onSeg
  have eq := (straightenDrawing_aux_radius hr (ends f b).2 onSeg).2.1 (away e z hz _)
  exact Set.disjoint_left.mp (pair ne) hz (eq.symm ▸ (ends f b).1)

private theorem straightenDrawing_aux_edge {a b x y : ℂ} {U M : Set ℂ} (ne : a ≠ b)
    (op : IsOpen U) (sub : M ⊆ U) (conn : IsConnected M) (hx : x ∈ M) (hy : y ∈ M)
    {T : Set ℂ} (start : segment ℝ a x ⊆ T) (finish : segment ℝ b y ⊆ T) (inc : U ⊆ T) :
    ∃ P : PolygonalPath, P.Arc a b ∧ locus P.parts ⊆ T := by
  have walk : polygonalPaths_aux_walk T x y := by
    by_cases eq : x = y
    · exact ⟨⟨0,fun _ ↦ x⟩,rfl,eq,by simp [PolygonalPath.parts,locus]⟩
    let O := connectedComponentIn U x
    have ox : x ∈ O := mem_connectedComponentIn (sub hx)
    have oy : y ∈ O := conn.2.subset_connectedComponentIn hx sub hy
    have oc : IsConnected O := isConnected_connectedComponentIn_iff.mpr (sub hx)
    have oo : IsOpen O := op.connectedComponentIn
    obtain ⟨Q,hq,keep,_⟩ := polygonalPaths.2.1 (liftPlane O) ∅ x y (OnePoint.isOpen_image_coe.mpr oo)
      (oc.image _ OnePoint.continuous_coe.continuousOn) eq ⟨x,ox,rfl⟩ ⟨y,oy,rfl⟩
      (by simp [locus]) (by simp [locus])
    refine ⟨Q,hq.2.1,hq.2.2.1,fun z hz ↦ ?_⟩
    obtain ⟨w,hw,he⟩ := keep ⟨z,hz,rfl⟩
    exact inc (connectedComponentIn_subset U x (OnePoint.coe_injective he ▸ hw))
  obtain ⟨Q,h₁,h₂,hQ⟩ := polygonalPaths_aux_rev (polygonalPaths_aux_front
    (polygonalPaths_aux_rev (polygonalPaths_aux_front walk start)) finish)
  obtain ⟨P,hp,le,_⟩ := polygonalPaths.1 Q (by rwa [h₁,h₂])
  rw [h₁,h₂] at hp
  exact ⟨P,hp,le.trans hQ⟩

private theorem straightenDrawing_aux_loopless [Fintype V] [Fintype E]
    (inc : Incidences G v C) (diff : ∀ e, G e false ≠ G e true)
    (paths : ∀ e, ∃ f : ℝ → ℂ, Continuous f ∧ f 0 = v (G e false) ∧ f 1 = v (G e true) ∧
      f '' Set.Icc 0 1 = C e) :
    ∃ P : E → PolygonalPath, Incidences G v (fun e ↦ locus (P e).parts) ∧
      ∀ e, (P e).Arc (v (G e false)) (v (G e true)) := by
  obtain ⟨r,M,p,hr,dis,comp,ends,away⟩ := straightenDrawing_aux_middle inc diff paths
  obtain ⟨U,near,miss,apart,avoid⟩ := straightenDrawing_aux_neighborhoods inc M p hr comp ends away
  let ray (e : E) (b : Bool) := segment ℝ (v (G e b)) (p e b)
  let T (e : E) := U e ∪ ⋃ b, ray e b
  have edge (e) : ∃ P : PolygonalPath, P.Arc (v (G e false)) (v (G e true)) ∧ locus P.parts ⊆ T e :=
    straightenDrawing_aux_edge (inc.1.ne (diff e)) (near e).1 (near e).2 (comp e).2.1
      (ends e false).1 (ends e true).1 (fun _ h ↦ .inr (Set.mem_iUnion.mpr ⟨false,h⟩))
      (fun _ h ↦ .inr (Set.mem_iUnion.mpr ⟨true,h⟩)) Set.subset_union_left
  choose P arc sub using edge
  refine ⟨P,⟨inc.1,?_,?_⟩,arc⟩
  · intro e i
    constructor
    · intro hi
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp ((sub e hi).resolve_left (miss e i))
      refine ⟨b,?_⟩
      by_contra ne
      exact Set.disjoint_left.mp (dis _ _ ne) (straightenDrawing_aux_radius hr (ends e b).2 hb).1
        (mem_closedBall_self hr.le)
    rintro ⟨(_|_),rfl⟩
    · rw [← (arc e).2.1]
      exact Disk.DrawingFacts.piece (i := 0) (arc e).1 (left_mem_segment ℝ _ _)
    rw [← (arc e).2.2.1]
    have pos := (arc e).1
    refine polygonalPaths_aux_locus.mpr ⟨(P e).n-1,by omega,?_⟩
    rw [Nat.sub_add_cancel pos]
    exact right_mem_segment ℝ _ _
  intro e f ne z hz
  rcases sub e hz.1 with he|he <;> rcases sub f hz.2 with hf|hf
  · exact (Set.disjoint_left.mp (apart ne) he hf).elim
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hf
    exact (Set.disjoint_left.mp (avoid _ _ ne b) he hb).elim
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp he
    exact (Set.disjoint_left.mp (avoid _ _ ne.symm b) hf hb).elim
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp he
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hf
  obtain ⟨ball₁,_,dir₁⟩ := straightenDrawing_aux_radius hr (ends e b).2 hb
  obtain ⟨ball₂,_,dir₂⟩ := straightenDrawing_aux_radius hr (ends f c).2 hc
  have eq : G e b = G f c := by
    by_contra h
    exact Set.disjoint_left.mp (dis _ _ h) ball₁ ball₂
  refine ⟨G e b,⟨⟨b,rfl⟩,⟨c,eq.symm⟩⟩,?_⟩
  by_contra h
  rw [← eq] at dir₂
  have same : p e b = p f c := sub_left_injective ((dir₁ (Ne.symm h)).trans (dir₂ (Ne.symm h)).symm)
  exact Set.disjoint_left.mp (apart ne) ((near e).2 (ends e b).1)
    (same.symm ▸ (near f).2 (ends f c).1)

private theorem straightenDrawing_aux_end {P : PolygonalPath} {a b : ℂ} (hp : P.Arc a b)
    {i} (hi : i < P.n) :
    (a ∈ linePart (P.step i) → i = 0) ∧ (b ∈ linePart (P.step i) → i+1 = P.n) := by
  constructor
  · intro h
    by_contra no
    rw [← hp.2.1] at h
    rcases hp.2.2.2.2.2 0 i (by omega) hi ⟨left_mem_segment ℝ _ _,h⟩ with ⟨eq,he⟩|⟨bad,_⟩
    · exact hp.2.2.2.2.1 0 hp.1 (eq ▸ he)
    exact bad
  intro h
  by_contra no
  rw [← hp.2.2.1] at h
  have last : P.w P.n ∈ linePart (P.step (P.n-1)) := by
    simp only [linePart,PolygonalPath.step,Nat.sub_add_cancel hp.1]
    exact right_mem_segment ℝ _ _
  rcases hp.2.2.2.2.2 i (P.n-1) (by omega) (by omega) ⟨h,last⟩ with ⟨_,he⟩|⟨bad,_⟩
  · apply hp.2.2.2.2.1 (P.n-1) (by omega)
    rw [Nat.sub_add_cancel hp.1]
    exact he.symm
  exact bad

private theorem straightenDrawing_aux_merge {P Q : PolygonalPath} {a b m : ℂ}
    (hp : P.Arc a m) (hq : Q.Arc b m)
    (meet : ∀ z ∈ locus P.parts ∩ locus Q.parts, z = m ∨ (a = b ∧ z = a)) :
    ∃ R : PolygonalPath, R.w 0 = a ∧ R.w R.n = b ∧
      (if a = b then R.Curve else R.Arc a b) ∧
      locus R.parts ⊆ locus P.parts ∪ locus Q.parts := by
  let n := P.n+Q.n
  let R : PolygonalPath := ⟨n,fun i ↦ if i ≤ P.n then P.w i else Q.w (n-i)⟩
  have pos := hp.1
  have pos' := hq.1
  have left (i) (hi : i ≤ P.n) : R.w i = P.w i := ite_eq_left hi
  have right (i) (hi : P.n ≤ i) : R.w i = Q.w (n-i) := by
    rcases hi.eq_or_lt with rfl|h
    · rw [left _ le_rfl,hp.2.2.1,show n-P.n = Q.n by unfold n; omega,hq.2.2.1]
    exact ite_eq_right h.not_ge
  have start := (left _ (Nat.zero_le _)).trans hp.2.1
  have finish : R.w R.n = b := by
    change R.w n = b
    rw [right n (Nat.le_add_right _ _),Nat.sub_self,hq.2.1]
  have lseg (i) (hi : i < P.n) : linePart (R.step i) = linePart (P.step i) := by
    simp only [linePart,PolygonalPath.step,left i hi.le,left (i+1) hi]
  have rseg (i) (hi : P.n ≤ i) (lt : i < n) :
      linePart (R.step i) = linePart (Q.step (n-(i+1))) := by
    simp only [linePart,PolygonalPath.step,right i hi,right (i+1) (by omega),
      show n-(i+1)+1 = n-i by omega]
    exact segment_symm ℝ _ _
  have simpR : R.Simple (a = b) := by
    constructor
    · intro i hi
      change i < n at hi
      by_cases h : i < P.n
      · rw [left i h.le,left (i+1) h]; exact hp.2.2.2.2.1 _ h
      rw [right i (by omega),right (i+1) (by omega)]
      have k := hq.2.2.2.2.1 (n-(i+1)) (by unfold n at *; omega)
      rw [show n-(i+1)+1 = n-i by omega] at k
      exact k.symm
    intro i j ij hj z hz
    change j < n at hj
    have ndef : n = P.n+Q.n := rfl
    by_cases jP : j < P.n
    · rw [lseg j jP,lseg i (ij.trans jP)] at hz
      rcases hp.2.2.2.2.2 i j ij jP hz with ⟨eq,h⟩|⟨bad,_⟩
      · exact .inl ⟨eq,(left j jP.le).symm ▸ h⟩
      exact bad.elim
    have jQ : n-(j+1) < Q.n := by omega
    rw [rseg j (by omega) hj] at hz
    by_cases iP : i < P.n
    · rw [lseg i iP] at hz
      rcases meet z ⟨Disk.DrawingFacts.piece iP hz.1,Disk.DrawingFacts.piece jQ hz.2⟩ with
        rfl | ⟨eq,rfl⟩
      · have h := (straightenDrawing_aux_end hp iP).2 hz.1
        have k := (straightenDrawing_aux_end hq jQ).2 hz.2
        exact .inl ⟨by omega,by rw [show j = P.n by omega,left _ le_rfl,hp.2.2.1]⟩
      have h := (straightenDrawing_aux_end hp iP).1 hz.1
      have k := (straightenDrawing_aux_end hq jQ).1 (eq ▸ hz.2)
      exact .inr ⟨eq,h,show j+1 = n by omega,start.symm⟩
    rw [rseg i (by omega) (ij.trans hj)] at hz
    rcases hq.2.2.2.2.2 (n-(j+1)) (n-(i+1)) (by omega) (by omega)
        ⟨hz.2,hz.1⟩ with ⟨eq,h⟩|⟨bad,_⟩
    · exact .inl ⟨by omega,by rw [right _ (by omega),show n-j = n-(i+1) by omega]; exact h⟩
    exact bad.elim
  refine ⟨R,start,finish,?_,?_⟩
  · split
    · rename_i eq
      refine ⟨?_,finish.trans (eq.symm.trans start.symm),by simpa [eq] using simpR⟩
      change 3 ≤ P.n + Q.n
      by_contra! no
      have hp1 : P.n = 1 := by omega
      have hq1 : Q.n = 1 := by omega
      obtain ⟨z,hz,hza,hzm⟩ : ∃ z ∈ segment ℝ a m, z ≠ a ∧ z ≠ m :=
        ⟨midpoint ℝ a m,midpoint_mem_segment ..,fun h ↦ hp.2.2.2.1 ((midpoint_eq_left_iff ℝ).mp h),
          fun h ↦ hp.2.2.2.1 ((midpoint_eq_right_iff ℝ).mp h)⟩
      have onP : z ∈ locus P.parts := by
        refine polygonalPaths_aux_locus.mpr ⟨0,pos,?_⟩
        rw [hp.2.1,show 0+1 = P.n from hp1.symm,hp.2.2.1]
        exact hz
      have onQ : z ∈ locus Q.parts := by
        refine polygonalPaths_aux_locus.mpr ⟨0,pos',?_⟩
        rw [hq.2.1,show 0+1 = Q.n from hq1.symm,hq.2.2.1,← eq]
        exact hz
      exact (meet z ⟨onP,onQ⟩).elim hzm (fun h ↦ hza h.2)
    rename_i ne
    exact polygonalPaths_aux_arc (by simpa [ne] using simpR) start finish ne
  intro z hz
  obtain ⟨i,hi,h⟩ := polygonalPaths_aux_locus.mp hz
  change i < n at hi
  change z ∈ linePart (R.step i) at h
  by_cases lt : i < P.n
  · exact .inl (Disk.DrawingFacts.piece lt ((lseg i lt).subset h))
  exact .inr (Disk.DrawingFacts.piece (i := n-(i+1)) (by unfold n at *; omega)
    ((rseg i (by omega) hi).subset h))

open Real in
private theorem straightenDrawing_aux_parameter {X : Type} [TopologicalSpace X]
    {v : V → X} {C : E → Set X} (draw : TopDrawing G v C) (e : E) :
    ∃ f : ℝ → X, Continuous f ∧ f 0 = v (G e false) ∧ f 1 = v (G e true) ∧
      (∀ t, f t ∈ C e) ∧ ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, f s = f t → s = t := by
  have edge := draw.2 e
  split at edge
  · rename_i eq
    obtain ⟨h⟩ := edge
    let w : C e := ⟨v (G e false),(draw.1.2.1 e _).mpr ⟨false,rfl⟩⟩
    let H : Circle ≃ₜ C e := h
    obtain ⟨a,ha⟩ := Circle.exp_surjective (H.symm w)
    let f := fun t : ℝ ↦ Circle.exp (a + t * (2*π))
    have ct : Continuous f := Circle.exp.continuous.comp (by fun_prop : Continuous
      (fun t : ℝ ↦ a + t * (2*π)))
    have zero : f 0 = H.symm w := by simp only [f,zero_mul,add_zero,ha]
    have one : f 1 = H.symm w := by simp only [f,one_mul,Circle.exp_add_two_pi,ha]
    refine ⟨fun t ↦ (H (f t)).val,continuous_subtype_val.comp (H.continuous.comp ct),
      ?_,?_,fun t ↦ (H (f t)).property,?_⟩
    · dsimp only; rw [zero,H.apply_symm_apply]
    · dsimp only; rw [one,H.apply_symm_apply,← eq]
    intro s hs t ht he
    have same := H.injective (Subtype.ext he)
    have pos : 0 < 2*π := by positivity
    have low := mul_pos hs.1 pos
    have high := mul_lt_of_lt_one_left pos hs.2
    have key {u} (hu : u ∈ Set.Ico (0:ℝ) 1) (heq : f s = f u) : s = u := by
      have lo := mul_nonneg hu.1 pos.le
      have hi := mul_lt_of_lt_one_left pos hu.2
      have eq' := Circle.exp_injOn_Ico (by linarith : a + 2*π - a ≤ 2*π)
        (show a + s * (2*π) ∈ Set.Ico a (a+2*π) from ⟨by linarith,by linarith⟩)
        (show a + u * (2*π) ∈ Set.Ico a (a+2*π) from ⟨by linarith,by linarith⟩) heq
      exact mul_right_cancel₀ pos.ne' (add_left_cancel eq')
    rcases ht.2.eq_or_lt with rfl|lt
    · exact (hs.1.ne' (key ⟨le_rfl,zero_lt_one⟩ (same.trans (one.trans zero.symm)))).elim
    exact key ⟨ht.1,lt⟩ same
  obtain ⟨h,h₀,h₁⟩ := edge
  let f := Set.projIcc (0:ℝ) 1 zero_le_one
  refine ⟨fun t ↦ (h (f t)).val,continuous_subtype_val.comp (h.continuous.comp continuous_projIcc),
    ?_,?_,fun t ↦ (h (f t)).property,?_⟩
  · dsimp only [f]; rw [Set.projIcc_left]; exact h₀
  · dsimp only [f]; rw [Set.projIcc_right]; exact h₁
  intro s hs t ht he
  have eq : f s = f t := h.injective (Subtype.ext he)
  rw [show f s = _ from Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hs),
      show f t = _ from Set.projIcc_of_mem _ ht] at eq
  exact congrArg Subtype.val eq

private def straightenDrawing_aux_split (G : PlaneWall.Graph V E) :
    PlaneWall.Graph (V ⊕ E) (E × Bool) :=
  fun i b ↦ if b then .inr i.1 else .inl (G i.1 i.2)

private def straightenDrawing_aux_time (b : Bool) (t : ℝ) := if b then 1-t/2 else t/2

private theorem straightenDrawing_aux_halves {X : Type} [TopologicalSpace X]
    {v : V → X} {C : E → Set X} (draw : TopDrawing G v C)
    (h : X → ℂ) (ch : Continuous h) (inj : Injective h) :
    ∃ (w : V ⊕ E → ℂ) (D : E × Bool → Set ℂ),
      (∀ i, w (.inl i) = h (v i)) ∧ Incidences (straightenDrawing_aux_split G) w D ∧
      ∀ i, ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = w (.inl (G i.1 i.2)) ∧
        g 1 = w (.inr i.1) ∧ g '' Set.Icc 0 1 = D i := by
  choose f ct f₀ f₁ mem unique using straightenDrawing_aux_parameter draw
  let w : V ⊕ E → ℂ := Sum.elim (h ∘ v) (fun e ↦ h (f e (1/2)))
  let τ := straightenDrawing_aux_time
  let g (i : E × Bool) (t : ℝ) := h (f i.1 (τ i.2 t))
  let D (i) := g i '' Set.Icc 0 1
  let H := straightenDrawing_aux_split G
  have avoids (e) {t} (ht : t ∈ Set.Ioo (0:ℝ) 1) (u) : f e t ≠ v u := by
    intro eq
    obtain ⟨b,rfl⟩ := (draw.1.2.1 e u).mp (eq ▸ mem e t)
    cases b
    · exact ht.1.ne' (unique e t ht 0 ⟨le_rfl,zero_le_one⟩ (eq.trans (f₀ e).symm))
    exact ht.2.ne (unique e t ht 1 ⟨zero_le_one,le_rfl⟩ (eq.trans (f₁ e).symm))
  have privatePoint {e e' : E} {s t : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
      (ht : t ∈ Set.Icc (0:ℝ) 1) (eq : h (f e s) = h (f e' t)) : e = e' ∧ s = t := by
    have same := inj eq
    by_cases ne : e ≠ e'
    · obtain ⟨u,_,he⟩ := draw.1.2.2 e e' ne ⟨mem e s,same.symm ▸ mem e' t⟩
      exact (avoids e hs u he.symm).elim
    obtain rfl := not_ne_iff.mp ne
    exact ⟨rfl,unique e s hs t ht same⟩
  have mid : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have wi : Injective w := by
    rintro (u|e) (u'|e') eq
    · exact congrArg Sum.inl (draw.1.1 (inj eq))
    · exact (avoids e' mid u (inj eq.symm)).elim
    · exact (avoids e mid u' (inj eq)).elim
    exact congrArg Sum.inr (privatePoint mid (Set.Ioo_subset_Icc_self mid) eq).1
  have start (i) : g i 0 = w (H i false) := by
    rcases i with ⟨e,b⟩
    cases b <;> simp [g,w,τ,straightenDrawing_aux_time,H,straightenDrawing_aux_split,f₀,f₁]
  have finish (i) : g i 1 = w (H i true) := by
    rcases i with ⟨e,b⟩
    cases b <;> norm_num [g,w,τ,straightenDrawing_aux_time,H,straightenDrawing_aux_split]
  have bounds (b) {s} (hs : s ∈ Set.Icc (0:ℝ) 1) : τ b s ∈ Set.Icc (0:ℝ) 1 := by
    rcases hs with ⟨lo,hi⟩
    cases b <;> simp [τ,straightenDrawing_aux_time] <;> constructor <;> linarith
  have localPoint (i : E × Bool) {s} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
      (∀ u, g i s ≠ w u) ∧ ∀ j t, t ∈ Set.Icc (0:ℝ) 1 → g i s = g j t → i = j := by
    have hs' : τ i.2 s ∈ Set.Ioo (0:ℝ) 1 ∧ τ i.2 s ≠ 1/2 := by
      rcases hs with ⟨lo,hi⟩
      cases hb : i.2 <;> simp only [τ,straightenDrawing_aux_time,Bool.false_eq_true,ite_false,
        ite_true,Set.mem_Ioo] <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
    constructor
    · rintro (u|e) eq
      · exact avoids i.1 hs'.1 u (inj eq)
      exact hs'.2 (privatePoint (e := i.1) (e' := e) hs'.1 (Set.Ioo_subset_Icc_self mid) eq).2
    intro j t ht eq
    obtain ⟨a,b⟩ := privatePoint (e := i.1) (e' := j.1) hs'.1 (bounds j.2 ht) eq
    refine Prod.ext a ?_
    rcases hs with ⟨lo,hi⟩
    rcases ht with ⟨lo',hi'⟩
    cases hb : i.2 <;> cases hb' : j.2 <;> first | rfl | (simp [hb,hb',τ,straightenDrawing_aux_time] at b; linarith)
  have endOr (i) {z} (hz : z ∈ D i) :
      (∃ b, z = w (H i b)) ∨ ((∀ u, z ≠ w u) ∧ ∀ j, z ∈ D j → i = j) := by
    obtain ⟨t,ht,rfl⟩ := hz
    rcases ht.1.eq_or_lt with rfl|lo
    · exact .inl ⟨false,start i⟩
    rcases ht.2.eq_or_lt with rfl|hi
    · exact .inl ⟨true,finish i⟩
    have local' := localPoint i ⟨lo,hi⟩
    exact .inr ⟨local'.1,by rintro j ⟨s,hs,he⟩; exact local'.2 _ _ hs he.symm⟩
  have vertices (i u) : w u ∈ D i ↔ u ∈ Set.range (H i) := by
    constructor
    · intro hz
      obtain ⟨b,he⟩ := (endOr i hz).resolve_right (fun h ↦ h.1 u rfl)
      exact ⟨b,wi he.symm⟩
    rintro ⟨(_|_),rfl⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,start i⟩
    exact ⟨1,⟨zero_le_one,le_rfl⟩,finish i⟩
  refine ⟨w,D,fun _ ↦ rfl,⟨wi,vertices,?_⟩,fun i ↦ ⟨g i,?_,start i,finish i,rfl⟩⟩
  · intro i j ne z hz
    obtain ⟨b,he⟩ := (endOr i hz.1).resolve_right (fun h ↦ ne (h.2 j hz.2))
    exact ⟨H i b,⟨⟨b,rfl⟩,(vertices j _).mp (he ▸ hz.2)⟩,he.symm⟩
  exact ch.comp ((ct i.1).comp (show Continuous (τ i.2) by
    cases hb : i.2 <;> unfold τ straightenDrawing_aux_time <;> simp <;> fun_prop))

private theorem straightenDrawing_aux_glue {w : V ⊕ E → ℂ} {P : E × Bool → PolygonalPath}
    (inc : Incidences (straightenDrawing_aux_split G) w (fun i ↦ locus (P i).parts))
    (arcs : ∀ i, (P i).Arc (w (.inl (G i.1 i.2))) (w (.inr i.1))) :
    ∃ Q, Drawing G (fun i ↦ w (.inl i)) Q := by
  let u (i) := w (Sum.inl i)
  let L (e) (b) := locus (P (e,b)).parts
  have endpoints {e f} {b c} (ne : (e,b) ≠ (f,c)) {z} (he : z ∈ L e b) (hf : z ∈ L f c) :
      (e = f ∧ z = w (.inr e)) ∨ (G e b = G f c ∧ z = u (G e b)) := by
    obtain ⟨_,⟨⟨i,rfl⟩,⟨j,eq⟩⟩,rfl⟩ := inc.2.2 (e,b) (f,c) ne ⟨he,hf⟩
    cases i <;> cases j <;> simp [straightenDrawing_aux_split] at eq
    · exact .inr ⟨eq.symm,rfl⟩
    exact .inl ⟨eq.symm,rfl⟩
  have merge (e : E) :
      ∃ R : PolygonalPath, R.w 0 = u (G e false) ∧ R.w R.n = u (G e true) ∧
        (if G e false = G e true then R.Curve else R.Arc (u (G e false)) (u (G e true))) ∧
        locus R.parts ⊆ L e false ∪ L e true := by
    obtain ⟨R,start,finish,h,sub⟩ := straightenDrawing_aux_merge (arcs (e,false)) (arcs (e,true)) (by
      intro z hz
      rcases endpoints (e := e) (f := e) (b := false) (c := true) (by simp) hz.1 hz.2 with
        ⟨_,h⟩|⟨eq,h⟩
      · exact .inl h
      exact .inr ⟨congrArg u eq,h⟩)
    refine ⟨R,start,finish,?_,sub⟩
    have eq : w (.inl (G e false)) = w (.inl (G e true)) ↔ G e false = G e true :=
      inc.1.eq_iff.trans ⟨Sum.inl.inj,congrArg _⟩
    simpa only [eq] using h
  choose Q start finish path sub using merge
  have step (e) {z} (hz : z ∈ locus (Q e).parts) : ∃ b, z ∈ L e b :=
    (sub e hz).elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
  refine ⟨Q,⟨inc.1.comp Sum.inl_injective,?_,?_⟩,fun e ↦ ⟨start e,finish e,path e⟩⟩
  · intro e i
    constructor
    · intro h
      obtain ⟨b,hb⟩ := step e h
      obtain ⟨(_|_),eq⟩ := (inc.2.1 (e,b) (.inl i)).mp hb
      · exact ⟨b,Sum.inl.inj eq⟩
      contradiction
    have pos : 1 ≤ (Q e).n := by
      specialize path e
      split at path
      · exact (by decide : 1 ≤ 3).trans path.1
      exact path.1
    rintro ⟨(_|_),rfl⟩
    · change u _ ∈ _
      rw [← start e]
      exact Disk.DrawingFacts.piece (i := 0) pos (left_mem_segment ℝ _ _)
    change u _ ∈ _
    rw [← finish e]
    refine polygonalPaths_aux_locus.mpr ⟨(Q e).n-1,by omega,?_⟩
    rw [Nat.sub_add_cancel pos]
    exact right_mem_segment ℝ _ _
  intro e f ne z hz
  obtain ⟨b,hb⟩ := step e hz.1
  obtain ⟨c,hc⟩ := step f hz.2
  obtain ⟨eq,h⟩ := (endpoints (fun he ↦ ne (congrArg Prod.fst he)) hb hc).resolve_left (fun h ↦ ne h.1)
  exact ⟨_,⟨⟨b,rfl⟩,⟨c,eq.symm⟩⟩,h.symm⟩

private theorem straightenDrawing_aux_embed {X : Type} [TopologicalSpace X]
    [Fintype V] [Fintype E] {v : V → X} {C : E → Set X} (draw : TopDrawing G v C)
    (h : X → ℂ) (ch : Continuous h) (inj : Injective h) :
    ∃ P, Drawing G (h ∘ v) P := by
  obtain ⟨w,D,hw,inc,paths⟩ := straightenDrawing_aux_halves draw h ch inj
  have diff : ∀ i, straightenDrawing_aux_split G i false ≠ straightenDrawing_aux_split G i true := by
    intro i
    simp [straightenDrawing_aux_split]
  obtain ⟨P,inc',arcs⟩ := straightenDrawing_aux_loopless inc diff paths
  have eq : h ∘ v = (fun i ↦ w (.inl i)) := funext fun i ↦ (hw i).symm
  rw [eq]
  exact straightenDrawing_aux_glue inc' arcs

end

/-- Lemma D.14 (Straightening a drawing). A topological drawing in a closed
disk yields a polygonal drawing in the plane, including loops and parallel edges. -/
theorem straightenDrawing {V E X : Type} [Fintype V] [Fintype E] [TopologicalSpace X]
    (G : PlaneWall.Graph V E) (h : X ≃ₜ Metric.closedBall (0 : ℂ) 1) (v : V → X) (C : E → Set X)
    (drawn : TopDrawing G v C) :
    ∃ v' P, Drawing G v' P := by
  let g : X → ℂ := fun x ↦ (h x).val
  exact ⟨g ∘ v,straightenDrawing_aux_embed drawn g (continuous_subtype_val.comp h.continuous)
    (Subtype.val_injective.comp h.injective)⟩

end GroupOptimization.DeltaModularIP
end
