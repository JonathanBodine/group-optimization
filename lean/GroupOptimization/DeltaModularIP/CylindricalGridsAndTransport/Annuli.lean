import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

section

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def annuli_aux_box : Set (ℝ × ℝ) := unitInterval ×ˢ unitInterval

private theorem annuli_aux_ball :
    ∃ h : (ℝ × ℝ) ≃ₜ ℂ, h '' annuli_aux_box = Metric.closedBall 0 1 ∧
      h '' frontier annuli_aux_box = Metric.sphere 0 1 := by
  let e := Complex.equivRealProdCLM.symm
  have c : Convex ℝ annuli_aux_box := (convex_Icc ..).prod (convex_Icc ..)
  have live : (interior annuli_aux_box).Nonempty := by
    simp only [annuli_aux_box,unitInterval,interior_prod_eq,interior_Icc]
    exact ⟨(1/2,1/2),by norm_num⟩
  have cp : IsCompact annuli_aux_box := isCompact_Icc.prod isCompact_Icc
  have i := (e.toHomeomorph.image_interior annuli_aux_box).symm
  obtain ⟨g,_,hg,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (c.linear_image e.toLinearMap) (i.symm ▸ live.image e) (cp.image e.continuous).isBounded
  change g '' closure (e '' annuli_aux_box) = _ at hg
  rw [(cp.image e.continuous).isClosed.closure_eq] at hg
  refine ⟨e.toHomeomorph.trans g,?_,?_⟩
  · change (g ∘ e.toHomeomorph) '' annuli_aux_box = _
    rw [Set.image_comp]
    exact hg
  change (g ∘ e.toHomeomorph) '' frontier annuli_aux_box = _
  rw [Set.image_comp,e.toHomeomorph.image_frontier]
  exact hf

end

section

open Set

private theorem annuli_aux_extend {D : Set Sphere} (hd : ClosedDisk D)
    {f : Sphere → ℝ × ℝ} (cf : ContinuousOn f (frontier D))
    (bf : BijOn f (frontier D) (frontier annuli_aux_box)) :
    ∃ g : Sphere → ℝ × ℝ, ContinuousOn g D ∧ BijOn g D annuli_aux_box ∧ EqOn g f (frontier D) := by
  obtain ⟨C,S,hc,_,hs,rfl⟩ := hd
  have fe := (DrawingFacts.jordan hc hs).2.1
  rw [fe] at cf bf ⊢
  have cp : IsCompact C := fe ▸ isClosed_frontier.isCompact
  obtain ⟨e,he⟩ := annuli_aux_homeo cp cf bf
  obtain ⟨p,hp,hf⟩ := annuli_aux_ball
  let boundary := (e.trans (p.image _)).trans (Homeomorph.setCongr hf)
  let disk := (p.image _).trans (Homeomorph.setCongr hp)
  obtain ⟨d,agree⟩ := (jordanCurvesAndCrosscuts.1 _ hc).2 _ hs |>.2 boundary
  obtain ⟨g,c,b,eq⟩ := annuli_aux_total (d.trans disk.symm)
  refine ⟨_,c,b,?_⟩
  intro x hx
  obtain ⟨h,ht⟩ := agree ⟨x,hx⟩
  rw [eq ⟨x,h⟩,← he ⟨x,hx⟩]
  apply p.injective
  change (disk (disk.symm (d ⟨x,h⟩))).val = _
  rw [disk.apply_symm_apply]
  exact ht

private theorem annuli_aux_horizontal {A : Set Sphere} {f : Sphere → ℝ} (b : BijOn f A unitInterval)
    (c : ℝ) : BijOn (fun x ↦ (f x,c)) A (unitInterval ×ˢ {c}) := by
  refine ⟨fun _ h ↦ ⟨b.mapsTo h,rfl⟩,fun _ hx _ hy e ↦ b.injOn hx hy (congrArg Prod.fst e),?_⟩
  rintro ⟨x,y⟩ ⟨h,k⟩
  obtain ⟨u,hu,rfl⟩ := b.surjOn h
  exact ⟨u,hu,Prod.ext rfl (mem_singleton_iff.mp k).symm⟩

private theorem annuli_aux_parallel {A B : Set Sphere} {f g : Sphere → ℝ}
    (a : IsClosed A) (b : IsClosed B) (dis : Disjoint A B)
    (cf : ContinuousOn f A) (cg : ContinuousOn g B)
    (bf : BijOn f A unitInterval) (bg : BijOn g B unitInterval) :
    ∃ h : Sphere → ℝ × ℝ, ContinuousOn h (A ∪ B) ∧
      BijOn h (A ∪ B) (unitInterval ×ˢ {(0 : ℝ),1}) ∧
      (∀ x ∈ A, h x = (f x,0)) ∧ ∀ x ∈ B, h x = (g x,1) := by
  rw [show ({(0 : ℝ),1} : Set ℝ) = {0} ∪ {1} from by ext; simp [or_comm],prod_union]
  obtain ⟨h,hc,bij,l,r⟩ := annuli_aux_glue a b (cf.prodMk continuousOn_const)
    (cg.prodMk continuousOn_const) (annuli_aux_horizontal bf 0) (annuli_aux_horizontal bg 1)
    (fun _ hx ↦ (Set.disjoint_left.mp dis hx.1 hx.2).elim)
    (fun _ hx ↦ (zero_ne_one ((mem_singleton_iff.mp hx.1.2).symm.trans
      (mem_singleton_iff.mp hx.2.2))).elim)
  exact ⟨_,hc,bij,fun _ h ↦ l h,fun _ h ↦ r h⟩

end

section

open Set

private theorem annuli_aux_square {D A B L R : Set Sphere} {x y u v : Sphere}
    (disk : ClosedDisk D) (bd : frontier D = (A ∪ B) ∪ (L ∪ R))
    (a : Arc A x y) (b : Arc B u v) (l : Arc L x u) (r : Arc R y v)
    (ab : Disjoint A B) (lr : Disjoint L R)
    (hit : (A ∪ B) ∩ (L ∪ R) ⊆ {x,y,u,v})
    {s t : Sphere → ℝ} (cs : ContinuousOn s L) (ct : ContinuousOn t R)
    (bs : BijOn s L unitInterval) (bt : BijOn t R unitInterval)
    (sx : s x = 0) (su : s u = 1) (ty : t y = 0) (tv : t v = 1) :
    ∃ g : Sphere → ℝ × ℝ, ContinuousOn g D ∧ BijOn g D annuli_aux_box ∧
      (∀ z ∈ L, g z = (0,s z)) ∧ (∀ z ∈ R, g z = (1,t z)) ∧
      g '' A = unitInterval ×ˢ {0} ∧ g '' B = unitInterval ×ˢ {1} := by
  obtain ⟨ca,f,cf,bf,fx,fy⟩ := annuli_aux_interval a
  obtain ⟨cb,g,cg,bg,gu,gv⟩ := annuli_aux_interval b
  have cl := (annuli_aux_interval l).1
  have cr := (annuli_aux_interval r).1
  obtain ⟨h,ch,bh,ha,hb⟩ := annuli_aux_parallel ca cb ab cf cg bf bg
  obtain ⟨k,ck,bk,kl,kr⟩ := annuli_aux_parallel cl cr lr cs ct bs bt
  have swap : BijOn Prod.swap (unitInterval ×ˢ ({0,1} : Set ℝ))
      (({0,1} : Set ℝ) ×ˢ unitInterval) :=
    ⟨fun _ m ↦ ⟨m.2,m.1⟩,Prod.swap_injective.injOn,
      fun z m ↦ ⟨z.swap,⟨m.2,m.1⟩,rfl⟩⟩
  have ax := (DrawingFacts.arc a).1
  have ay := (DrawingFacts.arc a).2.1
  have bu := (DrawingFacts.arc b).1
  have bv := (DrawingFacts.arc b).2.1
  have lx := (DrawingFacts.arc l).1
  have lu := (DrawingFacts.arc l).2.1
  have ry := (DrawingFacts.arc r).1
  have rv := (DrawingFacts.arc r).2.1
  have agree : EqOn h (Prod.swap ∘ k) ((A ∪ B) ∩ (L ∪ R)) := by
    intro z hz
    have e := hit hz
    simp only [mem_insert_iff,mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl|rfl
    · rw [comp_apply,ha _ ax,kl _ lx,fx,sx]; rfl
    · rw [comp_apply,ha _ ay,kr _ ry,fy,ty]; rfl
    · rw [comp_apply,hb _ bu,kl _ lu,gu,su]; rfl
    rw [comp_apply,hb _ bv,kr _ rv,gv,tv]; rfl
  have cover : (unitInterval ×ˢ ({0,1} : Set ℝ)) ∩ (({0,1} : Set ℝ) ×ˢ unitInterval) ⊆
      h '' ((A ∪ B) ∩ (L ∪ R)) := by
    rintro ⟨c,d⟩ hd
    have hc : c = 0 ∨ c = 1 := hd.2.1
    have he : d = 0 ∨ d = 1 := hd.1.2
    rcases hc with rfl|rfl <;> rcases he with rfl|rfl
    · exact ⟨x,⟨.inl ax,.inl lx⟩,by rw [ha _ ax,fx]⟩
    · exact ⟨u,⟨.inr bu,.inl lu⟩,by rw [hb _ bu,gu]⟩
    · exact ⟨y,⟨.inl ay,.inr ry⟩,by rw [ha _ ay,fy]⟩
    exact ⟨v,⟨.inr bv,.inr rv⟩,by rw [hb _ bv,gv]⟩
  obtain ⟨w,cw,bw,ew,ew'⟩ := annuli_aux_glue (ca.union cb) (cl.union cr) ch
    (continuous_swap.comp_continuousOn ck) bh (swap.comp bk) agree cover
  have box : frontier annuli_aux_box =
      (unitInterval ×ˢ ({0,1} : Set ℝ)) ∪ (({0,1} : Set ℝ) ×ˢ unitInterval) := by
    rw [annuli_aux_box,frontier_prod_eq,unitInterval,isClosed_Icc.closure_eq,frontier_Icc zero_le_one]
  rw [← bd] at cw bw
  rw [← box] at bw
  obtain ⟨p,cp,bp,ep⟩ := annuli_aux_extend disk cw bw
  rw [bd] at ep
  refine ⟨p,cp,bp,?_,?_,?_,?_⟩
  · intro z hz
    exact (ep (.inr (.inl hz))).trans ((ew' (.inl hz)).trans (congrArg Prod.swap (kl _ hz)))
  · intro z hz
    exact (ep (.inr (.inr hz))).trans ((ew' (.inr hz)).trans (congrArg Prod.swap (kr _ hz)))
  · exact ((annuli_aux_horizontal bf 0).congr fun _ hz ↦
      ((ep (.inl (.inl hz))).trans ((ew (.inl hz)).trans (ha _ hz))).symm).image_eq
  exact ((annuli_aux_horizontal bg 1).congr fun _ hz ↦
    ((ep (.inl (.inr hz))).trans ((ew (.inr hz)).trans (hb _ hz))).symm).image_eq

end

section

open Real Set

private def annuli_aux_wrap (f : ℝ → Circle) (z : ℝ × ℝ) : Circle × unitInterval :=
  (f z.1,projIcc 0 1 zero_le_one z.2)

private theorem annuli_aux_wrapSpec (f : ℝ → Circle) (cf : Continuous f) (fi : InjOn f unitInterval) :
    Continuous (annuli_aux_wrap f) ∧ BijOn (annuli_aux_wrap f) annuli_aux_box ((f '' unitInterval) ×ˢ univ) ∧
    ∀ u : unitInterval, annuli_aux_wrap f '' (unitInterval ×ˢ {u.val}) = (f '' unitInterval) ×ˢ {u} := by
  refine ⟨(cf.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd),
    ⟨fun z h ↦ ⟨⟨_,h.1,rfl⟩,trivial⟩,?_,?_⟩,?_⟩
  · intro z hz w hw eq
    apply Prod.ext (fi hz.1 hw.1 (congrArg Prod.fst eq))
    have h : projIcc 0 1 zero_le_one z.2 = projIcc 0 1 zero_le_one w.2 := congrArg Prod.snd eq
    rw [projIcc_of_mem zero_le_one hz.2,projIcc_of_mem zero_le_one hw.2] at h
    exact congrArg Subtype.val h
  · rintro ⟨_,u⟩ ⟨⟨t,ht,rfl⟩,_⟩
    exact ⟨(t,u.val),⟨ht,u.property⟩,Prod.ext rfl (projIcc_of_mem zero_le_one u.property)⟩
  intro u
  ext ⟨z,y⟩
  constructor
  · rintro ⟨⟨t,s⟩,⟨ht,hs⟩,e⟩
    change s = u.val at hs
    subst s
    exact ⟨⟨_,ht,congrArg Prod.fst e⟩,(congrArg Prod.snd e).symm.trans (projIcc_of_mem zero_le_one u.property)⟩
  rintro ⟨⟨t,ht,rfl⟩,hu⟩
  exact ⟨(t,u.val),⟨ht,rfl⟩,Prod.ext rfl ((projIcc_of_mem zero_le_one u.property).trans
    (mem_singleton_iff.mp hu).symm)⟩

end

section

open Set

private theorem annuli_aux_map {D E P Q A A' B B' L R : Set Sphere} {x y u v : Sphere}
    (dp : ClosedDisk P) (dq : ClosedDisk Q)
    (cover : P ∪ Q = annulus D E) (seam : P ∩ Q = L ∪ R)
    (left : frontier P = (A ∪ B) ∪ (L ∪ R)) (right : frontier Q = (A' ∪ B') ∪ (L ∪ R))
    (bottom : frontier D = A ∪ A') (top : frontier E = B ∪ B')
    (a : Arc A x y) (a' : Arc A' x y) (b : Arc B u v) (b' : Arc B' u v)
    (l : Arc L x u) (r : Arc R y v) (de : Disjoint D E) (d : IsClosed D) (e : IsClosed E)
    (lr : Disjoint L R) (hit : (frontier D ∪ frontier E) ∩ (L ∪ R) ⊆ {x,y,u,v}) :
    ∃ h : Sphere → Circle × unitInterval, ContinuousOn h (annulus D E) ∧
      BijOn h (annulus D E) univ ∧ h '' frontier D = univ ×ˢ {0} ∧
      h '' frontier E = univ ×ˢ {1} := by
  obtain ⟨_,s,cs,bs,sx,su⟩ := annuli_aux_interval l
  obtain ⟨_,t,ct,bt,ty,tv⟩ := annuli_aux_interval r
  rw [bottom,top] at hit
  have ab := de.mono d.frontier_subset e.frontier_subset
  rw [bottom,top] at ab
  obtain ⟨p,cp,bp,pl,pr,pa,pb⟩ := annuli_aux_square dp left a b l r
    (ab.mono subset_union_left subset_union_left) lr
    (Subset.trans (inter_subset_inter_left _ (union_subset_union subset_union_left subset_union_left))
      hit) cs ct bs bt sx su ty tv
  obtain ⟨q,cq,bq,ql,qr,qa,qb⟩ := annuli_aux_square dq right a' b' l r
    (ab.mono subset_union_right subset_union_right) lr
    (Subset.trans (inter_subset_inter_left _ (union_subset_union subset_union_right subset_union_right))
      hit) cs ct bs bt sx su ty tv
  obtain ⟨f,g,cf,cg,fi,gi,z,o,union,inter⟩ := annuli_aux_halves
  obtain ⟨cF,bF,iF⟩ := annuli_aux_wrapSpec f cf fi
  obtain ⟨cG,bG,iG⟩ := annuli_aux_wrapSpec g cg gi
  have eq : EqOn (annuli_aux_wrap f ∘ p) (annuli_aux_wrap g ∘ q) (P ∩ Q) := by
    rw [seam]
    rintro w (h|h)
    · simp only [comp_apply,pl _ h,ql _ h,annuli_aux_wrap,z]
    simp only [comp_apply,pr _ h,qr _ h,annuli_aux_wrap,o]
  have all : ((f '' unitInterval) ×ˢ (univ : Set unitInterval)) ∩
      ((g '' unitInterval) ×ˢ univ) ⊆ (annuli_aux_wrap f ∘ p) '' (P ∩ Q) := by
    rw [seam]
    rintro ⟨w,y⟩ hw
    have hw' : w = f 0 ∨ w = f 1 := inter ⟨hw.1.1,hw.2.1⟩
    rcases hw' with rfl|rfl
    · obtain ⟨x,hx,ex⟩ := bs.surjOn y.property
      refine ⟨x,.inl hx,?_⟩
      rw [comp_apply,pl x hx,ex]
      exact Prod.ext rfl (projIcc_of_mem zero_le_one y.property)
    obtain ⟨x,hx,ex⟩ := bt.surjOn y.property
    refine ⟨x,.inr hx,?_⟩
    rw [comp_apply,pr x hx,ex]
    exact Prod.ext rfl (projIcc_of_mem zero_le_one y.property)
  obtain ⟨h,ch,bh,hl,hr⟩ := annuli_aux_glue (DrawingFacts.cap dp).1 (DrawingFacts.cap dq).1
    (cF.comp_continuousOn cp) (cG.comp_continuousOn cq) (bF.comp bp) (bG.comp bq) eq all
  rw [cover] at ch bh
  rw [← union_prod,union,univ_prod_univ] at bh
  have psub := (DrawingFacts.cap dp).1.frontier_subset
  have qsub := (DrawingFacts.cap dq).1.frontier_subset
  rw [left] at psub
  rw [right] at qsub
  have caps (X X' : Set Sphere) (u : unitInterval) (hX : X ⊆ P) (hX' : X' ⊆ Q)
      (eX : p '' X = unitInterval ×ˢ {u.val}) (eX' : q '' X' = unitInterval ×ˢ {u.val}) :
      h '' (X ∪ X') = univ ×ˢ {u} := by
    rw [image_union,image_congr (fun x hx ↦ hl (hX hx)),image_congr (fun x hx ↦ hr (hX' hx)),
      image_comp,image_comp,eX,eX',iF,iG,← union_prod,union]
  rw [bottom,top]
  exact ⟨_,ch,bh,caps A A' 0 (fun _ hz ↦ psub (.inl (.inl hz)))
    (fun _ hz ↦ qsub (.inl (.inl hz))) pa qa,
    caps B B' 1 (fun _ hz ↦ psub (.inl (.inr hz))) (fun _ hz ↦ qsub (.inl (.inr hz))) pb qb⟩

end

section

open Set
open scoped Topology

private def annuli_aux_bridge (D E A : Set Sphere) (x y : Sphere) :=
  x ∈ frontier D ∧ y ∈ frontier E ∧ Arc A x y ∧ Polygonal A ∧
    (∀ z ∈ A, z ∈ D → z = x) ∧ (∀ z ∈ A, z ∈ E → z = y)

private theorem annuli_aux_segment {D E : Set Sphere} (d : IsClosed D) (e : IsClosed E)
    (de : Disjoint D E) (p q : ℂ) (hp : (p : Sphere) ∈ D) (hq : (q : Sphere) ∈ E) :
    ∃ x y A, annuli_aux_bridge D E A x y ∧ A ⊆ transportOfTests_aux_segment p q := by
  have ne : p ≠ q := by rintro rfl; exact Set.disjoint_left.mp de hp hq
  let f := (OnePoint.some : ℂ → Sphere) ∘ (AffineMap.lineMap p q : ℝ → ℂ)
  have cf : Continuous f := (transportOfTests_aux_line p q).1
  have fi : Injective f := OnePoint.coe_injective.comp (AffineMap.lineMap_injective ℝ ne)
  have f0 : f 0 ∈ D := by simpa [f] using hp
  have f1 : f 1 ∈ E := by simpa [f] using hq
  obtain ⟨b,⟨hb,fb⟩,first⟩ := (isCompact_Icc.inter_right (e.preimage cf) :
    IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' E)).exists_isLeast ⟨1,by simp,f1⟩
  obtain ⟨a,⟨ha,fa⟩,last⟩ := (isCompact_Icc.inter_right (d.preimage cf) :
    IsCompact (Icc (0 : ℝ) b ∩ f ⁻¹' D)).exists_isGreatest ⟨0,⟨le_rfl,hb.1⟩,f0⟩
  have lt : a < b := lt_of_le_of_ne ha.2 fun eq ↦ Set.disjoint_left.mp de
    (show f a ∈ D from fa) (eq.symm ▸ (show f b ∈ E from fb))
  have sub := Icc_subset_Icc ha.1 hb.2
  have arc := DrawingFacts.arcOfInterval f lt cf.continuousOn fi.injOn
  have inc : f '' Icc a b ⊆ transportOfTests_aux_segment p q := (image_mono sub).trans (transportOfTests_aux_line p q).2.subset
  refine ⟨f a,f b,f '' Icc a b,⟨?_,?_,arc,?_,?_,?_⟩,inc⟩
  · apply (mem_frontier_iff_notMem_interior (show f a ∈ D from fa)).mpr
    intro h
    have ev : ∀ᶠ t in 𝓝[>] a, f t ∈ interior D :=
      (cf.continuousWithinAt (x := a) (s := Ioi a)).eventually (isOpen_interior.eventually_mem h)
    obtain ⟨t,ht,ht'⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT lt))).exists
    exact ht'.1.not_ge (last (show t ∈ Icc 0 b ∩ f ⁻¹' D from
      ⟨⟨ha.1.trans ht'.1.le,ht'.2.le⟩,show f t ∈ D from interior_subset ht⟩))
  · apply (mem_frontier_iff_notMem_interior (show f b ∈ E from fb)).mpr
    intro h
    have ev : ∀ᶠ t in 𝓝[<] b, f t ∈ interior E :=
      (cf.continuousWithinAt (x := b) (s := Iio b)).eventually (isOpen_interior.eventually_mem h)
    obtain ⟨t,ht,ht'⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT lt))).exists
    exact ht'.2.not_ge (first (show t ∈ Icc 0 1 ∩ f ⁻¹' E from
      ⟨sub (Ioo_subset_Icc_self ht'),show f t ∈ E from interior_subset ht⟩))
  · let u : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap p q
    have eq := transportOfTests_aux_linear (x := u a) (y := u b) arc inc
    refine ⟨{(u a,u b)},?_⟩
    simpa [transportOfTests_aux_segment] using eq
  · rintro _ ⟨t,ht,rfl⟩ m
    exact congrArg f (le_antisymm (last ⟨⟨ha.1.trans ht.1,ht.2⟩,m⟩) ht.1)
  rintro _ ⟨t,ht,rfl⟩ m
  exact congrArg f (le_antisymm ht.2 (first ⟨sub ht,m⟩))

private theorem annuli_aux_bridges {D E : Set Sphere} (d : ClosedDisk D) (e : ClosedDisk E)
    (de : Disjoint D E) :
    ∃ L R x y u v, annuli_aux_bridge D E L x u ∧ annuli_aux_bridge D E R y v ∧ Disjoint L R := by
  have pt (S : Set Sphere) (h : ClosedDisk S) : ∃ z : ℂ, (z : Sphere) ∈ interior S := by
    have live := (DrawingFacts.component (DrawingFacts.cap h).2.2.2).2.nonempty
    obtain ⟨x,hx,z,rfl⟩ := OnePoint.denseRange_coe.inter_open_nonempty (interior S)
      isOpen_interior live
    exact ⟨z,hx⟩
  obtain ⟨p,hp⟩ := pt D d
  obtain ⟨q,hq⟩ := pt E e
  have ne : q - p ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    exact Set.disjoint_left.mp de (interior_subset hp) (interior_subset hq))
  let w (t : ℝ) := (q-p) * Complex.I * t
  have step (a : ℂ) (S : Set Sphere) (h : (a : Sphere) ∈ interior S) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ((a+w t : ℂ) : Sphere) ∈ interior S := by
    have c : Continuous (fun t : ℝ ↦ ((a+w t : ℂ) : Sphere)) :=
      OnePoint.continuous_coe.comp (by unfold w; fun_prop)
    exact (c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (isOpen_interior.eventually_mem (by simpa [w] using h))
  obtain ⟨t,⟨ht,ht'⟩,pos⟩ := (((step p D hp).and (step q E hq)).and
    (eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0))).exists
  obtain ⟨x,u,L,hl,sl⟩ := annuli_aux_segment (DrawingFacts.cap d).1 (DrawingFacts.cap e).1 de p q
    (interior_subset hp) (interior_subset hq)
  obtain ⟨y,v,R,hr,sr⟩ := annuli_aux_segment (DrawingFacts.cap d).1 (DrawingFacts.cap e).1 de (p+w t) (q+w t)
    (interior_subset ht) (interior_subset ht')
  refine ⟨L,R,x,y,u,v,hl,hr,Disjoint.mono sl sr ?_⟩
  rw [← (transportOfTests_aux_line p q).2,← (transportOfTests_aux_line (p+w t) (q+w t)).2]
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,_,rfl⟩ ⟨r,_,eq⟩
  have h := OnePoint.coe_injective eq
  simp only [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.ofReal_sub,
    Complex.ofReal_one,w] at h
  have id : (q-p) * ((r : ℂ) + Complex.I*t - s) = 0 := by linear_combination h
  have im := congrArg Complex.im ((mul_eq_zero.mp id).resolve_left ne)
  simp at im
  exact (show 0 < t from pos).ne' im

end

section

open Set

private theorem annuli_aux_opposite {D : Set Sphere} (d : ClosedDisk D) :
    ClosedDisk (interior D)ᶜ ∧ frontier (interior D)ᶜ = frontier D ∧
    interior (interior D)ᶜ = Dᶜ ∧
    ∀ E, ClosedDisk E → frontier E = frontier D → E = D ∨ E = (interior D)ᶜ := by
  obtain ⟨closed,hc,hp,hs⟩ := DrawingFacts.cap d
  obtain ⟨T,ht,ne,all⟩ := DrawingFacts.other hc hs
  have eq : T = Dᶜ := by
    ext x
    constructor
    · intro hx hd
      have hi : x ∈ interior D := by
        by_contra no
        exact (DrawingFacts.component ht).1 hx ⟨subset_closure hd,no⟩
      obtain ⟨u,_,hu⟩ := ht
      obtain ⟨v,_,hv⟩ := hs
      exact ne (hu.trans ((connectedComponentIn_eq (hu ▸ hx)).trans
        ((connectedComponentIn_eq (hv ▸ hi)).symm.trans hv.symm)))
    intro hx
    have off : x ∈ (frontier D)ᶜ := fun m ↦ hx (closed.frontier_subset m)
    have mem : connectedComponentIn (frontier D)ᶜ x ∈ components (frontier D)ᶜ :=
      ⟨x,off,rfl⟩
    rw [all,mem_insert_iff,mem_singleton_iff] at mem
    exact (mem.resolve_left (fun e ↦ hx (interior_subset (e ▸ mem_connectedComponentIn off)))) ▸
      mem_connectedComponentIn off
  have co : (interior D)ᶜ = closure T := by rw [eq,closure_compl]
  refine ⟨⟨_,_,hc,hp,ht,co⟩,?_,?_,?_⟩
  · rw [co,(DrawingFacts.jordan hc ht).2.1]
  · rw [co,(DrawingFacts.jordan hc ht).1,eq]
  intro E e h
  have hi := (DrawingFacts.cap e).2.2.2
  rw [h,all,mem_insert_iff,mem_singleton_iff] at hi
  rw [← annuli_aux_regular e]
  rcases hi with h|h
  · exact .inl (by rw [h,annuli_aux_regular d])
  exact .inr (by rw [h,co])

private theorem annuli_aux_polygonal {S A : Set Sphere} {x y : Sphere} (poly : Polygonal S)
    (sub : A ⊆ S) (arc : Arc A x y) : Polygonal A := by
  have fin (z : Sphere) (hz : z ∈ A) : ∃ w : ℂ, (w : Sphere) = z := by
    have h := sub hz
    obtain ⟨s,rfl⟩ := poly
    obtain ⟨_,_,w,_,hw⟩ := mem_iUnion₂.mp h
    exact ⟨_,hw⟩
  obtain ⟨u,rfl⟩ := fin x (DrawingFacts.arc arc).1
  obtain ⟨v,rfl⟩ := fin y (DrawingFacts.arc arc).2.1
  have diff : u ≠ v := by
    rintro rfl
    obtain ⟨g,h,k⟩ := arc
    exact zero_ne_one (g.injective (Subtype.ext (h.trans k.symm)))
  obtain ⟨p,_,_,_,eq⟩ := transportOfTests_aux_partition (x := u) (y := v)
    (by rw [ite_eq_right diff]; exact arc) poly sub
  exact ⟨p.parts,by rw [← eq,PlaneWall.liftPlane,PlaneWall.locus,image_iUnion₂]; rfl⟩

private theorem annuli_aux_union {S T : Set Sphere} (hs : Polygonal S) (ht : Polygonal T) :
    Polygonal (S ∪ T) := by
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨t,rfl⟩ := ht
  refine ⟨s ∪ t,?_⟩
  ext x
  simp only [mem_union,mem_iUnion,Finset.mem_union]
  grind

end

section

open Set

private theorem annuli_aux_choose {E X P Q : Set Sphere} (e : ClosedDisk E) (sub : E ⊆ P ∪ Q)
    (both : P ∩ Q = X) (cp : IsClosed P) (cq : IsClosed Q) (dis : Disjoint (interior E) X) :
    E ⊆ P ∨ E ⊆ Q := by
  by_cases hp : interior E ⊆ P
  · exact .inl ((annuli_aux_regular e).symm.subset.trans (closure_minimal hp cp))
  right
  apply (annuli_aux_regular e).symm.subset.trans
  apply closure_minimal _ cq
  intro x hx
  by_contra no
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hp
  have c := (DrawingFacts.component (DrawingFacts.cap e).2.2.2).2.isPreconnected
  obtain ⟨z,hz,h⟩ := isPreconnected_closed_iff.mp c P Q cp cq (interior_subset.trans sub)
    ⟨x,hx,(sub (interior_subset hx)).resolve_right no⟩
    ⟨y,hy,(sub (interior_subset hy)).resolve_left hy'⟩
  exact Set.disjoint_left.mp dis hz (both ▸ h)

private theorem annuli_aux_first {D E X : Set Sphere} {x y : Sphere} (d : ClosedDisk D)
    (e : ClosedDisk E) (de : Disjoint D E) (hx : x ∈ frontier D) (hy : y ∈ frontier D)
    (ne : x ≠ y) (arc : Arc X x y) (poly : Polygonal X) (away : X \ {x,y} ⊆ Dᶜ)
    (dis : Disjoint (interior E) X) :
    ∃ A A' P Q, Arc A x y ∧ Arc A' x y ∧ A ∪ A' = frontier D ∧
      ClosedDisk P ∧ ClosedDisk Q ∧ frontier P = X ∪ A ∧ frontier Q = X ∪ A' ∧
      P ∪ Q = (interior D)ᶜ ∧ P ∩ Q = X ∧ E ⊆ Q := by
  obtain ⟨A,B,a,b,eq,meet⟩ := annuli_aux_split d hx hy ne
  obtain ⟨other,fr,inside,_⟩ := annuli_aux_opposite d
  obtain ⟨U,V,_,_,_,_,p,q,fp,fq,cover,seam⟩ := jordanCurvesAndCrosscuts.2
    _ _ _ _ _ _ other ne (fr.symm ▸ hx) (fr.symm ▸ hy) arc poly (inside.symm ▸ away)
      a b (eq.trans fr.symm) meet
  have sub : E ⊆ closure U ∪ closure V := by
    rw [cover]
    exact fun _ he h ↦ Set.disjoint_left.mp de (interior_subset h) he
  rcases annuli_aux_choose e sub seam isClosed_closure isClosed_closure dis with h|h
  · exact ⟨B,A,_,_,b,a,(union_comm ..).trans eq,q,p,fq,fp,(union_comm ..).trans cover,
      (inter_comm ..).trans seam,h⟩
  exact ⟨A,B,_,_,a,b,eq,p,q,fp,fq,cover,seam,h⟩

private theorem annuli_aux_second {D E W X B B' : Set Sphere} {u v : Sphere}
    (d : ClosedDisk D) (e : ClosedDisk E) (w : ClosedDisk W) (de : Disjoint D E)
    (sub : W ⊆ (interior D)ᶜ) (ew : E ⊆ W) (fr : frontier W = B ∪ X)
    (ne : u ≠ v) (b : Arc B u v) (b' : Arc B' u v) (a : Arc X u v)
    (all : B ∪ B' = frontier E) (both : B ∩ B' = {u,v})
    (away : ∀ z ∈ X, z ∈ E → z ∈ ({u,v} : Set Sphere)) :
    ∃ Q, ClosedDisk Q ∧ frontier Q = B' ∪ X ∧ E ∪ Q = W ∧ E ∩ Q = B' := by
  have be : B ⊆ E := (subset_union_left.trans all.subset).trans (DrawingFacts.cap e).1.frontier_subset
  have be' : B' ⊆ frontier E := subset_union_right.trans all.subset
  have ue : u ∈ frontier W := fr.symm ▸ Set.mem_union_left _ (DrawingFacts.arc b).1
  have ve : v ∈ frontier W := fr.symm ▸ Set.mem_union_left _ (DrawingFacts.arc b).2.1
  have meet : B ∩ X = {u,v} := by
    apply Subset.antisymm
    · exact fun z h ↦ away z h.2 (be h.1)
    exact insert_subset ⟨(DrawingFacts.arc b).1,(DrawingFacts.arc a).1⟩
      (singleton_subset_iff.mpr ⟨(DrawingFacts.arc b).2.1,(DrawingFacts.arc a).2.1⟩)
  have ins : B' \ {u,v} ⊆ interior W := by
    rintro z ⟨hz,no⟩
    have ze := (DrawingFacts.cap e).1.frontier_subset (be' hz)
    by_contra miss
    have h := (mem_frontier_iff_notMem_interior (ew ze)).mpr miss
    rw [fr] at h
    exact h.elim (fun m ↦ no (both.subset ⟨m,hz⟩)) (fun m ↦ no (away _ m ze))
  have poly := annuli_aux_polygonal (DrawingFacts.cap e).2.2.1 be' b'
  obtain ⟨U,V,_,_,_,_,p,q,fp,fq,cover,seam⟩ :=
    jordanCurvesAndCrosscuts.2 _ _ _ _ _ _ w ne ue ve b' poly ins b a fr.symm meet
  have bd : frontier (closure U) = frontier E := fp.trans ((union_comm ..).trans all)
  have eq : closure U = E := by
    apply ((annuli_aux_opposite e).2.2.2 _ p bd).resolve_right
    intro h
    obtain ⟨z,hz⟩ := (DrawingFacts.component (DrawingFacts.cap d).2.2.2).2.nonempty
    have mem : z ∈ closure U := by
      rw [h]
      exact fun ze ↦ Set.disjoint_left.mp de (interior_subset hz) (interior_subset ze)
    exact sub (cover.subset (.inl mem)) hz
  rw [eq] at cover seam
  exact ⟨_,q,fq,cover,seam⟩

end

section

open Set

private theorem annuli_aux_seam {D E L R : Set Sphere} {x y u v : Sphere}
    (d : ClosedDisk D) (e : ClosedDisk E) (de : Disjoint D E)
    (hl : annuli_aux_bridge D E L x u) (hr : annuli_aux_bridge D E R y v) (lr : Disjoint L R) :
    ∃ h : Sphere → Circle × unitInterval, ContinuousOn h (annulus D E) ∧
      BijOn h (annulus D E) univ ∧ h '' frontier D = univ ×ˢ {0} ∧
      h '' frontier E = univ ×ˢ {1} := by
  obtain ⟨dx,eu,l,pl,ld,le⟩ := hl
  obtain ⟨dy,ev,r,pr,rd,re⟩ := hr
  have dc := (DrawingFacts.cap d).1
  have ec := (DrawingFacts.cap e).1
  have dsub := dc.frontier_subset
  have esub := ec.frontier_subset
  have lx := (DrawingFacts.arc l).1
  have lu := (DrawingFacts.arc l).2.1
  have ry := (DrawingFacts.arc r).1
  have rv := (DrawingFacts.arc r).2.1
  have xy : x ≠ y := fun he ↦ Set.disjoint_left.mp lr (he ▸ lx) ry
  have uv : u ≠ v := fun he ↦ Set.disjoint_left.mp lr (he ▸ lu) rv
  obtain ⟨B,B',b,b',all,both⟩ := annuli_aux_split e eu ev uv
  have bf : B ⊆ frontier E := subset_union_left.trans all.subset
  have bf' : B' ⊆ frontier E := subset_union_right.trans all.subset
  let X := L ∪ B ∪ R
  have arc : Arc X x y := by
    apply transportOfTests_aux_concat (transportOfTests_aux_concat l b (fun z h ↦ le z h.1 (esub (bf h.2)))) (DrawingFacts.reverse r)
    rintro z ⟨h|h,m⟩
    · exact (Set.disjoint_left.mp lr h m).elim
    exact re z m (esub (bf h))
  have poly : Polygonal X := annuli_aux_union (annuli_aux_union pl
    (annuli_aux_polygonal (DrawingFacts.cap e).2.2.1 bf b)) pr
  have away : X \ {x,y} ⊆ Dᶜ := by
    rintro z ⟨(h|h)|h,no⟩ m
    · exact no (.inl (ld z h m))
    · exact Set.disjoint_left.mp de m (esub (bf h))
    exact no (.inr (rd z h m))
  have dis : Disjoint (interior E) X := by
    apply Set.disjoint_left.mpr
    rintro z hz ((h|h)|h)
    · exact eu.2 (le _ h (interior_subset hz) ▸ hz)
    · exact (bf h).2 hz
    exact ev.2 (re _ h (interior_subset hz) ▸ hz)
  obtain ⟨A,A',P,W,a,a',rim,dp,dw,fp,fw,tot,pw,ew⟩ :=
    annuli_aux_first d e de dx dy xy arc poly away dis
  have af' : A' ⊆ frontier D := subset_union_right.trans rim.subset
  let Y := L ∪ A' ∪ R
  have arc' : Arc Y u v := by
    apply transportOfTests_aux_concat (transportOfTests_aux_concat (DrawingFacts.reverse l) a' (fun z h ↦ ld z h.1 (dsub (af' h.2)))) r
    rintro z ⟨h|h,m⟩
    · exact (Set.disjoint_left.mp lr h m).elim
    exact rd z m (dsub (af' h))
  have off : ∀ z ∈ Y, z ∈ E → z ∈ ({u,v} : Set Sphere) := by
    rintro z ((h|h)|h) m
    · exact .inl (le z h m)
    · exact (Set.disjoint_left.mp de (dsub (af' h)) m).elim
    exact .inr (re z h m)
  have bd : frontier W = B ∪ Y := by rw [fw]; unfold X Y; ac_rfl
  obtain ⟨Q,dq,fq,eq,eq'⟩ := annuli_aux_second d e dw de (subset_union_right.trans tot.subset)
    ew bd uv b b' arc' all both off
  have cover : P ∪ Q = annulus D E := by
    ext z
    constructor
    · intro hz h
      have m : z ∈ P ∪ W := hz.imp_right (fun hq ↦ eq.subset (.inr hq))
      rcases h with hd|he
      · exact tot.subset m hd
      rcases hz with hp|hq
      · exact Set.disjoint_left.mp dis he (pw.subset ⟨hp,ew (interior_subset he)⟩)
      exact (bf' (eq'.subset ⟨interior_subset he,hq⟩)).2 he
    intro hz
    have m : z ∈ P ∪ W := tot.symm.subset (fun hd ↦ hz (.inl hd))
    rcases m with hp|hw
    · exact .inl hp
    rcases eq.symm.subset hw with he|hq
    · have h := (mem_frontier_iff_notMem_interior he).mpr (fun hi ↦ hz (.inr hi))
      rcases all.symm.subset h with h|h
      · exact .inl (pw.symm.subset (.inl (.inr h))).1
      exact .inr (eq'.symm.subset h).2
    exact .inr hq
  have seam : P ∩ Q = L ∪ R := by
    apply Subset.antisymm
    · rintro z ⟨hp,hq⟩
      rcases pw.subset ⟨hp,eq.subset (.inr hq)⟩ with (h|h)|h
      · exact .inl h
      · have m := both.subset ⟨h,eq'.subset ⟨esub (bf h),hq⟩⟩
        rcases m with rfl|m
        · exact .inl lu
        exact .inr ((mem_singleton_iff.mp m).symm ▸ rv)
      exact .inr h
    intro z hz
    have inX : z ∈ X := hz.imp_left Or.inl
    have inY : z ∈ Y := hz.imp_left Or.inl
    exact ⟨(pw.symm.subset inX).1,(DrawingFacts.cap dq).1.frontier_subset (fq.symm.subset (.inr inY))⟩
  apply annuli_aux_map dp dq cover seam (by rw [fp]; unfold X; ac_rfl)
    (by rw [fq]; unfold Y; ac_rfl) rim.symm all.symm a a' b b' l r de dc ec lr
  rintro z ⟨hd|he,hl|hr⟩
  · exact .inl (ld _ hl (dsub hd))
  · exact .inr (.inl (rd _ hr (dsub hd)))
  · exact .inr (.inr (.inl (le _ hl (esub he))))
  exact .inr (.inr (.inr (re _ hr (esub he))))

private theorem annuli_aux_finish {D E : Set Sphere} (d : ClosedDisk D) (e : ClosedDisk E)
    (de : Disjoint D E) :
    ∃ f : ↥(annulus D E) ≃ₜ (↥(Metric.sphere (0 : ℂ) 1) × unitInterval),
      f '' {x | x.val ∈ frontier D} = Set.univ ×ˢ {0} ∧
      f '' {x | x.val ∈ frontier E} = Set.univ ×ˢ {1} := by
  obtain ⟨L,R,x,y,u,v,l,r,lr⟩ := annuli_aux_bridges d e de
  obtain ⟨h,ch,bh,top,bottom⟩ := annuli_aux_seam d e de l r lr
  have cp : IsCompact (annulus D E) :=
    (isOpen_interior.union isOpen_interior).isClosed_compl.isCompact
  obtain ⟨g,hg⟩ := annuli_aux_homeo cp ch bh
  let f := g.trans (Homeomorph.Set.univ _)
  have image (A : Set Sphere) (sub : A ⊆ annulus D E) :
      f '' {x | x.val ∈ A} = h '' A := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,(hg x).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,sub hx⟩,hx,hg _⟩
  refine ⟨f,(image _ ?_).trans top,(image _ ?_).trans bottom⟩
  · intro z hz m
    exact m.elim hz.2 (fun he ↦ Set.disjoint_left.mp de
      ((DrawingFacts.cap d).1.frontier_subset hz) (interior_subset he))
  intro z hz m
  exact m.elim (fun hd ↦ Set.disjoint_left.mp de
    (interior_subset hd) ((DrawingFacts.cap e).1.frontier_subset hz)) hz.2

end

/-- Lemma 8.12 (Annuli). The closed annulus is a circle times a closed interval,
with the two boundary circles sent onto the two ends. -/
theorem annuli (D₁ D₂ : Set Sphere) (h₁ : ClosedDisk D₁) (h₂ : ClosedDisk D₂)
    (hd : Disjoint D₁ D₂) :
    ∃ f : ↥(annulus D₁ D₂) ≃ₜ (↥(Metric.sphere (0 : ℂ) 1) × unitInterval),
      f '' {x | x.val ∈ frontier D₁} = Set.univ ×ˢ {0} ∧
      f '' {x | x.val ∈ frontier D₂} = Set.univ ×ˢ {1} := by
  exact annuli_aux_finish h₁ h₂ hd

end GroupOptimization.DeltaModularIP.Disk
end
