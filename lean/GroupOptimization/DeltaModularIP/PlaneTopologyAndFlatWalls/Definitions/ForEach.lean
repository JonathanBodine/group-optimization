import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.LabelState

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

section

open Complex Metric

/-- On the far side of a chord through the contact, the second
component must be in the opposite face. -/
private theorem jordanCurves_aux_oppositeSide {U P S T : Set ℂ} (o : IsOpen U)
    {L : jordanCurves_aux_grid} {t : ℝ} (p : jordanCurves_aux_chord U L t P)
    (s : IsOpen S) (v : IsOpen T) (st : Disjoint S T) (split : U \ P = S ∪ T)
    {z : ℂ} (zu : z ∈ U) (zp : z ∈ P) (zt : z ∈ frontier T) (x y : ℂ) :
    let C := connectedComponentIn (U ∩ {w | L.f w < t}) x
    let D := connectedComponentIn (U \ closure C) y
    z ∈ closure C → z ∈ closure D → C ⊆ S → D ⊆ T := by
  intro C D zc zd cs
  have along := jordanCurves_aux_fullContact o p x z ⟨zu,zp⟩ zc
  have sub : D ⊆ U \ closure C := connectedComponentIn_subset _ _
  have cover : D ⊆ S ∪ T := by
    rw [← split]
    exact fun _ h ↦ ⟨(sub h).1,fun m ↦ (sub h).2 (along ⟨(sub h).1,m⟩)⟩
  obtain ⟨r,pos,ballU,lower,level⟩ := jordanCurves_aux_left o L t x z ⟨zu,zc⟩
  let B := ball z r ∩ {w | t < L.f w}
  have right {w} (wb : w ∈ ball z r) (out : w ∉ closure C) : w ∈ B := by
    refine ⟨wb,show t < L.f w from lt_of_not_ge ?_⟩
    intro h
    rcases h.eq_or_lt with e | l
    · exact out (level ⟨wb,e⟩)
    exact out (subset_closure (lower ⟨wb,l⟩))
  have lin : IsLinearMap ℝ L.f := ⟨map_add L.f,map_smul L.f⟩
  have pre : IsPreconnected B :=
    ((convex_ball z r).inter (convex_halfSpace_gt lin t)).isPreconnected
  have all : B ⊆ S ∪ T := by
    rw [← split]
    exact fun w h ↦ ⟨ballU h.1,fun m ↦ (show t < L.f w from h.2).ne'
      ((jordanCurves_aux_chordData p).1 m)⟩
  have tc : Disjoint (closure C) T := (st.mono_left cs).closure_left v
  obtain ⟨u,ub,ut⟩ := mem_closure_iff.mp zt.1 _ isOpen_ball (mem_ball_self pos)
  obtain ⟨w,wb,wd⟩ := mem_closure_iff.mp zd _ isOpen_ball (mem_ball_self pos)
  have bt := (pre.subset_or_subset s v st all).resolve_left fun bs ↦
    Set.disjoint_right.mp st ut (bs (right ub (Set.disjoint_right.mp tc ut)))
  have connected : IsPreconnected D := isPreconnected_connectedComponentIn
  exact (connected.subset_or_subset s v st cover).resolve_left fun ds ↦
    Set.disjoint_left.mp st (ds wd) (bt (right wb (sub wd).2))

/-- A grid line between two points of a bounded face contains a
single chord separating them, even for an infinite set of crossings. -/
private theorem jordanCurves_aux_separate {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (L : jordanCurves_aux_grid) {t : ℝ} {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) (lt : L.f x < t) (gt : t < L.f y) :
    ∃ P S T, jordanCurves_aux_chord U L t P ∧ IsOpen S ∧ IsOpen T ∧
      Disjoint S T ∧ U \ P = S ∪ T ∧ closure S ∪ closure T = closure U ∧
      closure S ∩ closure T = P ∧ x ∈ S ∧ y ∈ T := by
  let C := connectedComponentIn (U ∩ {w | L.f w < t}) x
  obtain ⟨xc,yd,z,zu,eq,zc,zd⟩ := jordanCurves_aux_contact dom L hx hy lt gt
  obtain ⟨P,p,zp⟩ := jordanCurves_aux_line dom L zu eq
  obtain ⟨line,a,b,ha,hb,ne,arc,sub,_⟩ := jordanCurves_aux_chordData p
  obtain ⟨S,T,s,v,ps,pt,st,u,cl,m⟩ := jordanCurves_aux_split dom ha hb ne arc sub
  have cover : C ⊆ S ∪ T := by
    rw [← u]
    intro w h
    have hw := connectedComponentIn_subset _ _ h
    exact ⟨hw.1,fun k ↦ (show L.f w < t from hw.2).ne (line k)⟩
  have pre : IsPreconnected C := isPreconnected_connectedComponentIn
  rcases pre.subset_or_subset s.1 v.1 st cover with cs|ct
  · have dt := jordanCurves_aux_oppositeSide dom.1 p s.1 v.1 st u zu zp (pt zp) x y zc zd cs
    exact ⟨P,S,T,p,s.1,v.1,st,u,cl,m,cs xc,dt yd⟩
  rw [Set.union_comm] at u cl
  rw [Set.inter_comm] at m
  have ds := jordanCurves_aux_oppositeSide dom.1 p v.1 s.1 st.symm u zu zp (ps zp) x y zc zd ct
  exact ⟨P,T,S,p,v.1,s.1,st.symm,u,cl,m,ct xc,ds yd⟩

/-- An accessible point on a short boundary arc connects a boundary
point to the interior without leaving the indicated half-plane. -/
private theorem jordanCurves_aux_approach {U W : Set ℂ} (dom : jordanCurves_aux_domain U)
    (o : IsOpen W) (conv : Convex ℝ W) {x : ℂ} (hx : x ∈ closure U) (xw : x ∈ W) :
    ∃ B : Set ℂ, IsPreconnected B ∧ B ⊆ closure U ∩ W ∧ x ∈ B ∧ (B ∩ U).Nonempty := by
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with xu|xf
  · exact ⟨{x},isPreconnected_singleton,Set.singleton_subset_iff.mpr ⟨subset_closure xu,xw⟩,
      rfl,x,rfl,xu⟩
  let X : frontier U := ⟨x,xf⟩
  let _ := jordanCurves_aux_curveLocal dom.2.2.2.some
  obtain ⟨T,⟨ot,xt,ct⟩,st⟩ := (isOpen_isPathConnected_basis X).mem_iff.mp
    ((o.preimage continuous_subtype_val).mem_nhds (show X ∈ Subtype.val ⁻¹' W from xw))
  let B := Subtype.val '' T
  obtain ⟨A,_,sub,cl,access⟩ := jordanCurves_aux_accessible dom.1
  obtain ⟨D,od,eq⟩ := isOpen_induced_iff.mp ot
  have xd : x ∈ D := show X ∈ Subtype.val ⁻¹' D by rw [eq]; exact xt
  obtain ⟨z,zd,za⟩ := mem_closure_iff.mp (cl xf) D od xd
  have zb : z ∈ B := ⟨⟨z,sub za⟩,by rw [← eq]; exact zd,rfl⟩
  have bw : B ⊆ closure U ∩ W := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨frontier_subset_closure p.property,st hp⟩
  obtain ⟨w,wu,seg⟩ := access z za
  have zc := segment_subset_closure_openSegment (right_mem_segment ℝ w z)
  obtain ⟨q,qw,qs⟩ := mem_closure_iff.mp zc W o (bw zb).2
  have sw : segment ℝ w z ⊆ closure U :=
    segment_subset_closure_openSegment.trans (closure_mono seg)
  refine ⟨B ∪ (segment ℝ w z ∩ W),IsPreconnected.union z zb
    ⟨right_mem_segment ..,(bw zb).2⟩ (ct.image continuous_subtype_val).isConnected.2
    ((convex_segment w z).inter conv).isPreconnected,
    Set.union_subset bw (Set.inter_subset_inter sw Set.Subset.rfl),.inl ⟨X,xt,rfl⟩,q,
    .inr ⟨openSegment_subset_segment _ _ _ qs,qw⟩,seg qs⟩

private theorem jordanCurves_aux_separateClosed {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (L : jordanCurves_aux_grid) {t : ℝ} {x y : ℂ}
    (hx : x ∈ closure U) (hy : y ∈ closure U) (lt : L.f x < t) (gt : t < L.f y) :
    ∃ P S T, jordanCurves_aux_chord U L t P ∧ IsOpen S ∧ IsOpen T ∧
      Disjoint S T ∧ U \ P = S ∪ T ∧ x ∉ closure T ∧ y ∉ closure S := by
  have lin : IsLinearMap ℝ L.f := ⟨map_add L.f,map_smul L.f⟩
  obtain ⟨A,pa,sa,xa,u,ua,hu⟩ := jordanCurves_aux_approach dom
    (isOpen_lt L.f.continuous continuous_const) (convex_halfSpace_lt lin t) hx lt
  obtain ⟨B,pb,sb,yb,v,vb,hv⟩ := jordanCurves_aux_approach dom
    (isOpen_lt continuous_const L.f.continuous) (convex_halfSpace_gt lin t) hy gt
  obtain ⟨P,S,T,p,s,w,st,split,c,m,us,vt⟩ := jordanCurves_aux_separate dom L hu hv
    (sa ua).2 (sb vb).2
  have line : ∀ z ∈ closure S ∩ closure T, L.f z = t :=
    fun _ h ↦ (jordanCurves_aux_chordData p).1 (m.subset h)
  refine ⟨P,S,T,p,s,w,st,split,?_,?_⟩
  · intro xt
    obtain ⟨z,h,k⟩ := isPreconnected_closed_iff.mp pa _ _ isClosed_closure isClosed_closure
      (fun _ h ↦ c.symm.subset (sa h).1) ⟨u,ua,subset_closure us⟩ ⟨x,xa,xt⟩
    exact (show L.f z < t from (sa h).2).ne (line z k)
  intro ys
  obtain ⟨z,h,k⟩ := isPreconnected_closed_iff.mp pb _ _ isClosed_closure isClosed_closure
    (fun _ h ↦ c.symm.subset (sb h).1) ⟨y,yb,ys⟩ ⟨v,vb,subset_closure vt⟩
  exact (show t < L.f z from (sb h).2).ne' (line z k)

/-- Two intervals on the same grid line cannot partially overlap
inside a face. -/
private theorem jordanCurves_aux_overlap {U P Q : Set ℂ} (o : IsOpen U)
    {L : jordanCurves_aux_grid} {t : ℝ} (p : jordanCurves_aux_chord U L t P)
    (q : jordanCurves_aux_chord U L t Q) {z : ℂ} (zu : z ∈ U) (zp : z ∈ P) (zq : z ∈ Q) :
    P = Q := by
  obtain ⟨a,b,_,rfl,ha,hb,ab⟩ := p
  obtain ⟨c,d,_,rfl,hc,hd,cd⟩ := q
  rw [o.frontier_eq] at ha hb hc hd
  obtain ⟨r,⟨ar,rb⟩,rfl⟩ := zp
  obtain ⟨s,⟨cs,sd⟩,e⟩ := zq
  have sr : s = r := (Function.LeftInverse.injective (g := L.h) (L.hg t)) e
  subst s
  have ra := ar.lt_of_ne (by rintro rfl; exact ha.2 zu)
  have br := rb.lt_of_ne (by rintro rfl; exact hb.2 zu)
  have ac : a = c := by
    rcases lt_trichotomy a c with l|l|l
    · exact (hc.2 (ab ⟨c,⟨l,cs.trans_lt br⟩,rfl⟩)).elim
    · exact l
    exact (ha.2 (cd ⟨a,⟨l,ra.trans_le sd⟩,rfl⟩)).elim
  have bd : b = d := by
    rcases lt_trichotomy b d with l|l|l
    · exact (hb.2 (cd ⟨b,⟨cs.trans_lt br,l⟩,rfl⟩)).elim
    · exact l
    exact (hd.2 (ab ⟨d,⟨ra.trans_le sd,l⟩,rfl⟩)).elim
  rw [ac,bd]

/-- A finite sequence of path additions, recorded separately on the
two faces created at each step. -/
private inductive jordanCurves_aux_tree (goal : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {U} (dom : jordanCurves_aux_domain U) (done : goal U) : jordanCurves_aux_tree goal U
  | node {U S T A B P : Set ℂ} {x y : ℂ} (dom : jordanCurves_aux_domain U)
      (a : jordanCurves_aux_arc A x y) (b : jordanCurves_aux_arc B x y)
      (p : jordanCurves_aux_arc P x y) (edge : frontier U = A ∪ B)
      (meet : A ∩ B ⊆ {x,y}) (inside : P \ {x,y} ⊆ U)
      (fs : frontier S = A ∪ P) (ft : frontier T = B ∪ P)
      (d : Disjoint S T) (split : U \ P = S ∪ T)
      (cover : closure S ∪ closure T = closure U) (joint : closure S ∩ closure T = P)
      (left : jordanCurves_aux_tree goal S) (right : jordanCurves_aux_tree goal T) :
      jordanCurves_aux_tree goal U

private theorem jordanCurves_aux_bind {U : Set ℂ} {F G : Set ℂ → Prop}
    (tree : jordanCurves_aux_tree F U)
    (next : ∀ V ⊆ U, jordanCurves_aux_domain V → F V → jordanCurves_aux_tree G V) :
    jordanCurves_aux_tree G U := by
  induction tree with
  | leaf dom done => exact next _ Set.Subset.rfl dom done
  | node dom a b p edge meet inside fs ft d split cover joint _ _ l r =>
    exact .node dom a b p edge meet inside fs ft d split cover joint
      (l (fun W sub ↦ next W (sub.trans (Set.subset_union_left.trans
        (split.symm.subset.trans Set.sdiff_subset)))))
      (r (fun W sub ↦ next W (sub.trans (Set.subset_union_right.trans
        (split.symm.subset.trans Set.sdiff_subset)))))

private def jordanCurves_aux_whole (U V : Set ℂ) (L : jordanCurves_aux_grid) (t : ℝ) :=
  ∀ Q, jordanCurves_aux_chord U L t Q → (V ∩ Q).Nonempty → U ∩ Q ⊆ V

private theorem jordanCurves_aux_child {U V S T P : Set ℂ}
    (dom : jordanCurves_aux_domain U) (sub : V ⊆ U)
    {L : jordanCurves_aux_grid} {t : ℝ} (p : jordanCurves_aux_chord U L t P)
    (full : jordanCurves_aux_whole U V L t)
    (s : IsOpen S) (v : IsOpen T) (st : Disjoint S T) (split : V \ P = S ∪ T) :
    jordanCurves_aux_whole U S L t := by
  rintro Q q ⟨z,zs,zq⟩
  have zv := split.symm.subset (Or.inl zs)
  have ne : P ≠ Q := fun e ↦ zv.2 (e.symm ▸ zq)
  have inc := full Q q ⟨z,zv.1,zq⟩
  obtain ⟨_,a,b,ha,hb,_,_,inner,pre⟩ := jordanCurves_aux_chordData q
  have eq : Q \ {a,b} = U ∩ Q := by
    rw [dom.1.frontier_eq] at ha hb
    refine Set.Subset.antisymm (fun _ h ↦ ⟨inner h,h.1⟩) ?_
    rintro w ⟨wu,wq⟩
    refine ⟨wq,?_⟩
    rintro (rfl|rfl)
    · exact ha.2 wu
    exact hb.2 wu
  rw [eq] at pre
  have cov : U ∩ Q ⊆ S ∪ T := by
    rw [← split]
    exact fun _ h ↦ ⟨inc h,fun m ↦ ne (jordanCurves_aux_overlap dom.1 p q h.1 m h.2)⟩
  exact (pre.subset_or_subset s v st cov).resolve_right fun bad ↦
    Set.disjoint_left.mp st zs (bad ⟨sub zv.1,zq⟩)

/-- Add finitely many chords of one grid line. A chord meeting a
remaining face is still a full chord of that face. -/
private theorem jordanCurves_aux_cutAll {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {L : jordanCurves_aux_grid} {t : ℝ} (R : Finset (Set ℂ))
    (good : ∀ P ∈ R, jordanCurves_aux_chord U L t P)
    {V : Set ℂ} (sub : V ⊆ U) (dv : jordanCurves_aux_domain V)
    (full : jordanCurves_aux_whole U V L t) :
    jordanCurves_aux_tree (fun W ↦ W ⊆ V ∧ ∀ P ∈ R, Disjoint W P) V := by
  classical
  induction R using Finset.induction_on generalizing V with
  | empty => exact .leaf dv ⟨Set.Subset.rfl,by simp⟩
  | @insert P R _ ih =>
    have p := good P (Finset.mem_insert_self _ _)
    have smaller : ∀ Q ∈ R, jordanCurves_aux_chord U L t Q :=
      fun Q h ↦ good Q (Finset.mem_insert.mpr (.inr h))
    have next {W : Set ℂ} (ws : W ⊆ V) (dw : jordanCurves_aux_domain W)
        (whole : jordanCurves_aux_whole U W L t) (off : Disjoint W P) :
        jordanCurves_aux_tree (fun X ↦ X ⊆ V ∧ ∀ Q ∈ insert P R, Disjoint X Q) W := by
      apply jordanCurves_aux_bind (ih smaller (ws.trans sub) dw whole)
      rintro X xw dx ⟨_,avoid⟩
      refine .leaf dx ⟨xw.trans ws,?_⟩
      intro Q h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact off.mono_left xw
      exact avoid Q h
    by_cases off : Disjoint V P
    · exact next Set.Subset.rfl dv full off
    have inc := full P p (Set.not_disjoint_iff_nonempty_inter.mp off)
    obtain ⟨_,x,y,hx,hy,ne,arc,inside,_⟩ := jordanCurves_aux_chordData p
    have inner : P \ {x,y} ⊆ V := fun _ h ↦ inc ⟨inside h,h.1⟩
    have pc : P ⊆ closure V := by
      obtain ⟨a,b,lt,rfl,ha,hb,body⟩ := p
      have body' : L.g t '' Set.Ioo a b ⊆ V := fun _ h ↦
        inc ⟨body h,Set.image_mono Set.Ioo_subset_Icc_self h⟩
      rw [← closure_Ioo lt.ne]
      exact (image_closure_subset_closure_image (L.cont t)).trans (closure_mono body')
    have bd : P ∩ frontier U ⊆ frontier V := by
      rw [dom.1.frontier_eq,dv.1.frontier_eq]
      exact fun _ h ↦ ⟨pc h.1,fun m ↦ h.2.2 (sub m)⟩
    have ends := jordanCurves_aux_arcEnds arc
    obtain ⟨A,B,a,b,e,m⟩ := jordanCurves_aux_arcs dv.2.2.2
      (bd ⟨ends (.inl rfl),hx⟩) (bd ⟨ends (.inr rfl),hy⟩) ne
    obtain ⟨S,T,ds,dt,fs,ft,d,u,c,i⟩ := jordanCurves_aux_crosscut dv a b arc e m inner
    have sv : S ⊆ V \ P := Set.subset_union_left.trans u.symm.subset
    have tv : T ⊆ V \ P := Set.subset_union_right.trans u.symm.subset
    exact .node dv a b arc e m inner fs ft d u c i
      (next (sv.trans Set.sdiff_subset) ds
        (jordanCurves_aux_child dom sub p full ds.1 dt.1 d u)
        (Set.disjoint_left.mpr fun _ h ↦ (sv h).2))
      (next (tv.trans Set.sdiff_subset) dt
        (jordanCurves_aux_child dom sub p full dt.1 ds.1 d.symm (u.trans (Set.union_comm _ _)))
        (Set.disjoint_left.mpr fun _ h ↦ (tv h).2))

/-- Compactness reduces the possible crossings of a strip to finitely
many cuts. The open cover is on pairs of points, one beyond each edge
of the strip. -/
private theorem jordanCurves_aux_strip {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (L : jordanCurves_aux_grid) {a b : ℝ} (lt : a < b) :
    jordanCurves_aux_tree (fun W ↦ ∀ x ∈ closure W, L.f x ≤ a →
      ∀ y ∈ closure W, L.f y < b) U := by
  classical
  obtain ⟨t,at',tb⟩ := exists_between lt
  let K := (closure U ∩ {z | L.f z ≤ a}) ×ˢ (closure U ∩ {z | b ≤ L.f z})
  have comp : IsCompact K := (dom.2.2.1.inter_right
    (isClosed_le L.f.continuous continuous_const)).prod
      (dom.2.2.1.inter_right (isClosed_le continuous_const L.f.continuous))
  choose P S T chord os ot st split left right using fun z : K ↦
    jordanCurves_aux_separateClosed dom L z.property.1.1 z.property.2.1
      (lt_of_le_of_lt z.property.1.2 at') (lt_of_lt_of_le tb z.property.2.2)
  let G (i : K) := (closure (T i))ᶜ ×ˢ (closure (S i))ᶜ
  obtain ⟨I,cov⟩ := comp.elim_finite_subcover G
    (fun _ ↦ isClosed_closure.isOpen_compl.prod isClosed_closure.isOpen_compl)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z,hz⟩,left _,right _⟩)
  have good : ∀ Q ∈ I.image P, jordanCurves_aux_chord U L t Q := by
    intro Q h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact chord i
  apply jordanCurves_aux_bind (jordanCurves_aux_cutAll dom _ good Set.Subset.rfl dom
    (fun _ _ _ ↦ Set.inter_subset_left))
  rintro W sub dw ⟨_,off⟩
  apply jordanCurves_aux_tree.leaf dw
  intro x hx small y hy
  by_contra! le
  have k : (x,y) ∈ K := ⟨⟨closure_mono sub hx,small⟩,closure_mono sub hy,le⟩
  obtain ⟨i,hi,hx',hy'⟩ := Set.mem_iUnion₂.mp (cov k)
  have side : W ⊆ S i ∪ T i := by
    rw [← split i]
    exact fun _ h ↦ ⟨sub h,Set.disjoint_left.mp (off _ (Finset.mem_image_of_mem P hi)) h⟩
  rcases dw.2.1.2.subset_or_subset (os i) (ot i) (st i) side with s|s
  · exact hy' (closure_mono s hy)
  exact hx' (closure_mono s hx)

private theorem jordanCurves_aux_width {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (L : jordanCurves_aux_grid) {ε : ℝ} (pos : 0 < ε) :
    jordanCurves_aux_tree (fun W ↦ ∀ x ∈ closure W, ∀ y ∈ closure W,
      |L.f x - L.f y| ≤ ε) U := by
  have cp := dom.2.2.1.image L.f.continuous
  obtain ⟨a,low⟩ := cp.bddBelow
  obtain ⟨b,high⟩ := cp.bddAbove
  obtain ⟨n,lt⟩ := exists_nat_gt ((b-a)/(ε/2))
  have bounds : ∀ x ∈ closure U, a ≤ L.f x ∧ L.f x ≤ a + n*(ε/2) := by
    intro x hx
    have i := Set.mem_image_of_mem L.f hx
    exact ⟨low i,le_trans (high i) (by linarith [(div_lt_iff₀ (half_pos pos)).mp lt])⟩
  clear lt low high cp b
  induction n generalizing a U with
  | zero =>
    apply jordanCurves_aux_tree.leaf dom
    intro x hx y hy
    simp only [Nat.cast_zero,zero_mul,add_zero] at bounds
    exact abs_le.mpr ⟨by linarith [bounds x hx,bounds y hy],by linarith [bounds x hx,bounds y hy]⟩
  | succ n ih =>
    apply jordanCurves_aux_bind (jordanCurves_aux_strip dom L
      (show a + ε/2 < a + ε by linarith))
    intro W sub dw cut
    have inc := closure_mono sub
    by_cases lo : ∃ z ∈ closure W, L.f z ≤ a + ε/2
    · obtain ⟨z,hz,zl⟩ := lo
      apply jordanCurves_aux_tree.leaf dw
      intro x hx y hy
      have l := cut z hz zl
      rw [abs_le]
      constructor <;> linarith [l x hx,l y hy,(bounds x (inc hx)).1,(bounds y (inc hy)).1]
    apply ih dw (a + ε/2)
    intro x hx
    have h := (bounds x (inc hx)).2
    rw [Nat.cast_succ] at h
    exact ⟨le_of_not_gt fun m ↦ lo ⟨x,hx,m.le⟩,by linarith⟩

/-- The grid refinement in Thomassen, Theorem 3.1. The construction
uses no local finiteness assumption on intersections with the boundary. -/
private theorem jordanCurves_aux_fine {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {ε : ℝ} (pos : 0 < ε) :
    jordanCurves_aux_tree (fun W ↦ ∀ x ∈ closure W, ∀ y ∈ closure W, Dist.dist x y < ε) U := by
  let vertical : jordanCurves_aux_grid :=
    ⟨reCLM,imCLM,fun a r ↦ ⟨a,r⟩,
      fun _ ↦ equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id),
      fun _ ↦ equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const),
      fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩
  let horizontal : jordanCurves_aux_grid :=
    ⟨imCLM,reCLM,fun a r ↦ ⟨r,a⟩,
      fun _ ↦ equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const),
      fun _ ↦ equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id),
      fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩
  have third : 0 < ε/3 := by positivity
  apply jordanCurves_aux_bind (jordanCurves_aux_width dom vertical third)
  intro V _ dv vr
  apply jordanCurves_aux_bind (jordanCurves_aux_width dv horizontal third)
  intro W sub dw wi
  apply jordanCurves_aux_tree.leaf dw
  intro x hx y hy
  have re : |x.re - y.re| ≤ ε/3 := vr x (closure_mono sub hx) y (closure_mono sub hy)
  have im : |x.im - y.im| ≤ ε/3 := wi x hx y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
  rw [sub_re,sub_im]
  linarith

theorem jordanCurves_aux_reverse {A : Set ℂ} {x y : ℂ}
    (a : jordanCurves_aux_arc A x y) : jordanCurves_aux_arc A y x := by
  obtain ⟨P,h,rfl⟩ := a
  exact ⟨P.symm,fun _ _ e ↦ unitInterval.symm_inj.mp (h e),P.symm_range⟩

theorem jordanCurves_aux_compactArc {A : Set ℂ} {x y : ℂ}
    (a : jordanCurves_aux_arc A x y) : IsCompact A := by
  obtain ⟨P,_,rfl⟩ := a
  exact isCompact_range P.continuous

theorem jordanCurves_aux_injExtend {x y : ℂ} (P : _root_.Path x y)
    (h : Injective P) : Set.InjOn P.extend (Set.Icc 0 1) := by
  intro s hs t ht eq
  rw [P.extend_apply hs,P.extend_apply ht] at eq
  exact congrArg Subtype.val (h eq)

private theorem jordanCurves_aux_prefix {A : Set ℂ} {x y z : ℂ}
    (a : jordanCurves_aux_arc A x y) (hz : z ∈ A) (ne : x ≠ z) :
    ∃ B ⊆ A, jordanCurves_aux_arc B x z := by
  obtain ⟨P,h,rfl⟩ := a
  rw [← P.image_extend_of_subset Set.Subset.rfl] at hz ⊢
  obtain ⟨t,ht,rfl⟩ := hz
  have pos := ht.1.lt_of_ne fun m ↦ ne (P.extend_zero.symm.trans (congrArg P.extend m))
  have sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl ht.2
  have arc := jordanCurves_aux_interval P.continuous_extend pos
    ((jordanCurves_aux_injExtend P h).mono sub)
  rw [P.extend_zero] at arc
  exact ⟨_,Set.image_mono sub,arc⟩

/-- Stop an incoming arc at its last contact with a compact set. -/
private theorem jordanCurves_aux_last {A B : Set ℂ} {v y : ℂ}
    (a : IsCompact A) (b : jordanCurves_aux_arc B v y)
    (hit : (A ∩ B).Nonempty) (out : y ∉ A) :
    ∃ z ∈ A, ∃ D ⊆ B, jordanCurves_aux_arc D z y ∧ A ∩ D ⊆ {z} := by
  obtain ⟨Q,h,rfl⟩ := b
  rw [← Q.image_extend_of_subset Set.Subset.rfl] at hit ⊢
  obtain ⟨_,ha,t,ht,rfl⟩ := hit
  have cp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ Q.extend ⁻¹' A) :=
    isCompact_Icc.inter_right (a.isClosed.preimage Q.continuous_extend)
  obtain ⟨r,⟨hr,ra⟩,maximal⟩ := cp.exists_isGreatest ⟨t,ht,ha⟩
  change Q.extend r ∈ A at ra
  have lt := hr.2.lt_of_ne fun e ↦ out (((congrArg Q.extend e).trans Q.extend_one) ▸ ra)
  have sub : Set.Icc r 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hr.1 le_rfl
  have arc := jordanCurves_aux_interval Q.continuous_extend lt
    ((jordanCurves_aux_injExtend Q h).mono sub)
  rw [Q.extend_one] at arc
  refine ⟨_,ra,_,Set.image_mono sub,arc,?_⟩
  rintro _ ⟨wa,w,hw,rfl⟩
  exact congrArg Q.extend (le_antisymm (maximal ⟨sub hw,wa⟩) hw.1)

theorem jordanCurves_aux_append {A B : Set ℂ} {x z y : ℂ}
    (a : jordanCurves_aux_arc A x z) (b : jordanCurves_aux_arc B z y)
    (meet : A ∩ B ⊆ {z}) : jordanCurves_aux_arc (A ∪ B) x y := by
  obtain ⟨P,p,rfl⟩ := a
  obtain ⟨Q,q,rfl⟩ := b
  refine ⟨P.trans Q,?_,P.trans_range Q⟩
  suffices inj : Set.InjOn (P.trans Q).extend (Set.Icc 0 1) by
    intro s t h
    apply Subtype.ext
    apply inj s.property t.property
    rw [_root_.Path.extend_extends',_root_.Path.extend_extends']
    exact h
  have i := jordanCurves_aux_injExtend P p
  have j := jordanCurves_aux_injExtend Q q
  have first {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (l : s ≤ 1/2) :
      2*s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1],by linarith⟩
  have second {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (l : 1/2 < s) :
      2*s-1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith [hs.2]⟩
  have cross {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (l : s ≤ 1/2) (r : 1/2 < t)
      (e : (P.trans Q).extend s = (P.trans Q).extend t) : False := by
    rw [P.extend_trans_of_le_half Q l,P.extend_trans_of_half_le Q r.le] at e
    have eq : Q.extend (2*t-1) = z := meet
      ⟨⟨⟨_,first hs l⟩,(P.extend_apply (first hs l)).symm.trans e⟩,
        ⟨⟨_,second ht r⟩,(Q.extend_apply (second ht r)).symm⟩⟩
    linarith [j (second ht r) (Set.left_mem_Icc.mpr zero_le_one) (eq.trans Q.extend_zero.symm)]
  intro s hs t ht eq
  rcases le_or_gt s (1/2) with l|l <;> rcases le_or_gt t (1/2) with r|r
  · rw [P.extend_trans_of_le_half Q l,P.extend_trans_of_le_half Q r] at eq
    linarith [i (first hs l) (first ht r) eq]
  · exact (cross hs ht l r eq).elim
  · exact (cross ht hs r l eq.symm).elim
  rw [P.extend_trans_of_half_le Q l.le,P.extend_trans_of_half_le Q r.le] at eq
  linarith [j (second hs l) (second ht r) eq]

private theorem jordanCurves_aux_splice {A B : Set ℂ} {x u v y : ℂ}
    (a : jordanCurves_aux_arc A x u) (b : jordanCurves_aux_arc B v y)
    (hit : (A ∩ B).Nonempty) (ne : x ≠ y) :
    ∃ P ⊆ A ∪ B, jordanCurves_aux_arc P x y := by
  by_cases ya : y ∈ A
  · obtain ⟨P,sub,p⟩ := jordanCurves_aux_prefix a ya ne
    exact ⟨P,sub.trans Set.subset_union_left,p⟩
  obtain ⟨z,za,D,db,d,m⟩ := jordanCurves_aux_last (jordanCurves_aux_compactArc a) b hit ya
  by_cases eq : x = z
  · exact ⟨D,db.trans Set.subset_union_right,eq.symm ▸ d⟩
  obtain ⟨C,ca,c⟩ := jordanCurves_aux_prefix a za eq
  exact ⟨C ∪ D,Set.union_subset_union ca db,jordanCurves_aux_append c d
    ((Set.inter_subset_inter ca Set.Subset.rfl).trans m)⟩

private theorem jordanCurves_aux_interiorArc {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    ∃ A ⊆ U, jordanCurves_aux_arc A x y := by
  let R (a b : ℂ) := a = b ∨ ∃ A ⊆ U, jordanCurves_aux_arc A a b
  suffices h : R x y from h.resolve_left ne
  apply dom.2.1.2.induction₂ R _ _ _ hx hy
  · intro a ha
    obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp dom.1 a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a pos)] with b hb
    by_cases eq : a = b
    · exact .inl eq
    refine .inr ⟨segment ℝ a b,((convex_ball a r).segment_subset (mem_ball_self pos) hb).trans sub,?_⟩
    have c : Continuous (AffineMap.lineMap a b : ℝ → ℂ) := by
      simp only [show (AffineMap.lineMap a b : ℝ → ℂ) =
        fun r : ℝ ↦ (1-r) • a + r • b from funext (AffineMap.lineMap_apply_module a b)]
      fun_prop
    have h := jordanCurves_aux_interval c zero_lt_one (AffineMap.lineMap_injective ℝ eq).injOn
    simpa [segment_eq_image_lineMap] using h
  · rintro a b c _ _ _ (rfl|⟨A,sub,a'⟩) h
    · exact h
    rcases h with rfl|⟨B,inc,b'⟩
    · exact .inr ⟨A,sub,a'⟩
    by_cases e : a = c
    · exact .inl e
    obtain ⟨D,d,g⟩ := jordanCurves_aux_splice a' b'
      ⟨b,jordanCurves_aux_arcEnds a' (.inr rfl),jordanCurves_aux_arcEnds b' (.inl rfl)⟩ e
    exact .inr ⟨_,d.trans (Set.union_subset sub inc),g⟩
  rintro a b _ _ (rfl|⟨A,h,g⟩)
  · exact .inl rfl
  exact .inr ⟨A,h,jordanCurves_aux_reverse g⟩

private theorem jordanCurves_aux_descend {U : Set ℂ} {F : Set ℂ → Prop}
    (tree : jordanCurves_aux_tree F U) {x : ℂ} (hx : x ∈ closure U) :
    ∃ V ⊆ U, jordanCurves_aux_domain V ∧ x ∈ closure V ∧ F V := by
  induction tree with
  | leaf d h => exact ⟨_,Set.Subset.rfl,d,hx,h⟩
  | node _ _ _ _ _ _ _ _ _ _ split cover _ _ _ l r =>
    rcases cover.symm.subset hx with h|h
    · obtain ⟨V,sub,m⟩ := l h
      exact ⟨V,sub.trans (Set.subset_union_left.trans
        (split.symm.subset.trans Set.sdiff_subset)),m⟩
    obtain ⟨V,sub,m⟩ := r h
    exact ⟨V,sub.trans (Set.subset_union_right.trans
      (split.symm.subset.trans Set.sdiff_subset)),m⟩

private theorem jordanCurves_aux_shrink {U W : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x : ℂ} (hx : x ∈ closure U) (o : IsOpen W) (hw : x ∈ W) :
    ∃ V ⊆ U, jordanCurves_aux_domain V ∧ x ∈ closure V ∧ closure V ⊆ W := by
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp o x hw
  obtain ⟨V,vu,dv,xv,small⟩ := jordanCurves_aux_descend (jordanCurves_aux_fine dom pos) hx
  exact ⟨V,vu,dv,xv,fun _ h ↦ sub (mem_ball.mpr (small _ h _ xv))⟩

/-- For a prescribed boundary point x, maintain an incoming arc A
and a smaller face V containing its far end. -/
private structure jordanCurves_aux_access (U : Set ℂ) (x : ℂ) where
  V : Set ℂ
  sub : V ⊆ U
  dom : jordanCurves_aux_domain V
  near : x ∈ closure V
  s : ℂ
  y : ℂ
  A : Set ℂ
  out : s ∉ V
  hit : y ∈ V
  inside : A ⊆ U
  arc : jordanCurves_aux_arc A s y

private theorem jordanCurves_aux_advance {U : Set ℂ} {x : ℂ}
    (h : x ∉ U) (a : jordanCurves_aux_access U x) (n : ℕ) :
    ∃ b : jordanCurves_aux_access U x,
      b.V ⊆ a.V ∧ b.A ⊆ a.V ∧ Disjoint a.A b.V ∧
      b.V ⊆ ball x (1/(n+1 : ℝ)) ∧ a.A ∩ b.A ⊆ {b.s} ∧
      ∃ P ⊆ a.A, jordanCurves_aux_arc P a.s b.s := by
  have cp := jordanCurves_aux_compactArc a.arc
  have near : x ∈ a.Aᶜ ∩ ball x (1/(n+1 : ℝ)) :=
    ⟨fun m ↦ h (a.inside m),mem_ball_self (by positivity)⟩
  obtain ⟨W,sub,dw,xw,small⟩ := jordanCurves_aux_shrink a.dom a.near
    (cp.isClosed.isOpen_compl.inter isOpen_ball) near
  obtain ⟨z,zw⟩ := dw.2.1.nonempty
  have za := (small (subset_closure zw)).1
  have ya := jordanCurves_aux_arcEnds a.arc (show a.y ∈ ({a.s,a.y} : Set ℂ) from .inr rfl)
  obtain ⟨B,bv,b⟩ := jordanCurves_aux_interiorArc a.dom a.hit (sub zw) (by
    rintro e; exact za (e ▸ ya))
  obtain ⟨s,sa,D,db,d,joint⟩ := jordanCurves_aux_last cp b
    ⟨_,ya,jordanCurves_aux_arcEnds b (.inl rfl)⟩ za
  have ds := db.trans bv
  have sv := ds (jordanCurves_aux_arcEnds d (.inl rfl))
  have ne : a.s ≠ s := fun e ↦ a.out (e.symm ▸ sv)
  refine ⟨⟨W,sub.trans a.sub,dw,xw,s,z,D,fun m ↦ (small (subset_closure m)).1 sa,
    zw,ds.trans a.sub,d⟩,sub,ds,Set.disjoint_left.mpr (fun _ m w ↦
      (small (subset_closure w)).1 m),fun _ m ↦ (small (subset_closure m)).2,joint,?_⟩
  exact jordanCurves_aux_prefix a.arc sa ne

private theorem jordanCurves_aux_chain {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x u : ℂ} (hx : x ∈ frontier U) (hu : u ∈ U) :
    ∃ (s : ℕ → ℂ) (P : ℕ → Set ℂ), s 0 = u ∧
      (∀ n, jordanCurves_aux_arc (P n) (s n) (s (n+1))) ∧
      (∀ n, P n ⊆ U) ∧ (∀ n, P n ∩ P (n+1) ⊆ {s (n+1)}) ∧
      (∀ n m, n+2 ≤ m → Disjoint (P n) (P m)) ∧
      ∀ n m : ℕ, n+2 ≤ m → P m ⊆ ball x (1/(n+1 : ℝ)) := by
  rw [dom.1.frontier_eq] at hx
  obtain ⟨V,sub,dv,xv,off⟩ := jordanCurves_aux_shrink dom hx.1
    (isClosed_singleton (X := ℂ) (x := u)).isOpen_compl
    (show x ∉ ({u} : Set ℂ) from fun e ↦ hx.2 ((show x = u from e).symm ▸ hu))
  have uv : u ∉ V := fun m ↦ off (subset_closure m) rfl
  obtain ⟨y,yv⟩ := dv.2.1.nonempty
  obtain ⟨A,au,a⟩ := jordanCurves_aux_interiorArc dom hu (sub yv) (by
    rintro e; exact uv (e.symm ▸ yv))
  let init : jordanCurves_aux_access U x := ⟨V,sub,dv,xv,u,y,A,uv,yv,au,a⟩
  choose next step using jordanCurves_aux_advance hx.2
  let Z : ℕ → jordanCurves_aux_access U x := Nat.rec init (fun n b ↦ next b n)
  have down : Antitone (fun n ↦ (Z n).V) := antitone_nat_of_succ_le
    fun n ↦ (step (Z n) n).1
  choose P subP arc using fun n ↦ (step (Z n) n).2.2.2.2.2
  have tail (n m : ℕ) (le : n+2 ≤ m) : P m ⊆ (Z (n+1)).V := by
    cases m with
    | zero => omega
    | succ m =>
      exact (subP _).trans (((step (Z m) m).2.1).trans (down (by omega : n+1 ≤ m)))
  exact ⟨fun n ↦ (Z n).s,P,rfl,arc,fun n ↦ (subP n).trans (Z n).inside,
    fun n ↦ (Set.inter_subset_inter (subP n) (subP (n+1))).trans (step (Z n) n).2.2.2.2.1,
    fun n m le ↦ ((step (Z n) n).2.2.1).mono (subP _) (tail n m le),
    fun n m le ↦ (tail n m le).trans (step (Z n) n).2.2.2.1⟩

/-- The graph of an injective parametrization, including the limit
point of a sequence of successively shorter arcs. -/
private theorem jordanCurves_aux_parametrize {M : Set (ℝ × ℂ)} (c : IsCompact M)
    (sub : ∀ a ∈ M, a.1 ∈ Set.Icc (0 : ℝ) 1) (cover : unitInterval ⊆ Prod.fst '' M)
    (iff : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 ↔ a.2 = b.2)
    {u x : ℂ} (zero : (0,u) ∈ M) (one : (1,x) ∈ M) :
    jordanCurves_aux_arc (Prod.snd '' M) u x := by
  let _ := isCompact_iff_compactSpace.mp c
  let p : M → unitInterval := fun a ↦ ⟨a.val.1,sub _ a.property⟩
  have cp : Continuous p := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have bi : Bijective p := by
    constructor
    · intro a b e
      have h : a.val.1 = b.val.1 := congrArg Subtype.val e
      exact Subtype.ext (Prod.ext h ((iff _ a.property _ b.property).mp h))
    intro t
    obtain ⟨a,ha,eq⟩ := cover t.property
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  let e := (show Continuous (Equiv.ofBijective p bi) from cp).homeoOfEquivCompactToT2
  let f (t : unitInterval) := (e.symm t).val.2
  have cf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)
  have ev (a : M) : f (p a) = a.val.2 :=
    congrArg (fun z : M ↦ z.val.2) (e.symm_apply_apply a)
  refine ⟨⟨⟨f,cf⟩,ev ⟨_,zero⟩,ev ⟨_,one⟩⟩,?_,?_⟩
  · intro s t eq
    have h := (iff _ (e.symm s).property _ (e.symm t).property).mpr eq
    exact e.symm.injective (Subtype.ext (Prod.ext h eq))
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,(e.symm t).property,rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨_,ev ⟨a,ha⟩⟩

private theorem jordanCurves_aux_convergentUnion {X : Type} [MetricSpace X]
    (K : ℕ → Set X) (cp : ∀ n, IsCompact (K n)) (x : X)
    (small : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ m ≥ n, K m ⊆ ball x ε) :
    IsCompact (insert x (⋃ n, K n)) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U o cover
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover (Set.mem_insert _ _))
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp (o i) x hi
  obtain ⟨N,tiny⟩ := small ε pos
  have finite := (Finset.range N).finite_toSet.isCompact_biUnion (fun n _ ↦ cp n)
  obtain ⟨J,cov⟩ := finite.elim_finite_subcover U o (by
    intro z hz
    obtain ⟨n,_,h⟩ := Set.mem_iUnion₂.mp hz
    exact cover (.inr (Set.mem_iUnion.mpr ⟨n,h⟩)))
  refine ⟨insert i J,?_⟩
  rintro z (rfl|h)
  · exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hi⟩
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
  rcases le_or_gt N m with le|lt
  · exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,sub (tiny m le hm)⟩
  obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_iUnion₂.mpr
    ⟨m,Finset.mem_range.mpr lt,hm⟩))
  exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,h⟩

/-- Parametrize consecutive arcs on successive closed subintervals of
the unit interval. Only the prescribed boundary point is added at time 1. -/
theorem jordanCurves_aux_toBoundary {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x u : ℂ} (hx : x ∈ frontier U) (hu : u ∈ U) :
    ∃ A ⊆ insert x U, jordanCurves_aux_arc A u x := by
  classical
  obtain ⟨s,P,init,arcs,sub,meet,apart,small⟩ := jordanCurves_aux_chain dom hx hu
  unfold jordanCurves_aux_arc at arcs
  choose Q iq rq using arcs
  let t (n : ℕ) := 1 - 1/(n+1 : ℝ)
  have zero : t 0 = 0 := by norm_num [t]
  have top (n) : t n < 1 := sub_lt_self _ (by positivity)
  have inc : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ by
    unfold t
    rw [Nat.cast_succ]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _
  have up (n : ℕ) := inc (Nat.lt_succ_self n)
  let e (n : ℕ) := (iccHomeoI _ _ (up n)).symm
  let r (n : ℕ) (i : unitInterval) := (e n i).val
  have low (n) (i) : t n ≤ r n i := (e n i).property.1
  have high (n) (i) : r n i ≤ t (n+1) := (e n i).property.2
  have beg (n) : r n 0 = t n := by simp [r,e]
  have fin (n) : r n 1 = t (n+1) := by simp [r,e]
  have ri (n) : Injective (r n) := fun _ _ h ↦ (e n).injective (Subtype.ext h)
  have mem (n) (i) : Q n i ∈ P n := (rq n).subset ⟨i,rfl⟩
  have compat (n m : ℕ) (i j : unitInterval) (le : n ≤ m) :
      r n i = r m j ↔ Q n i = Q m j := by
    rcases le.eq_or_lt with h|h
    · subst m
      rw [(ri n).eq_iff,(iq n).eq_iff]
    by_cases step : m = n+1
    · subst m
      constructor
      · intro eq
        have a := ri n (show r n i = r n 1 by
          rw [fin]
          exact le_antisymm (high n i) ((low _ j).trans_eq eq.symm))
        have b := ri (n+1) (show r (n+1) j = r (n+1) 0 by
          rw [beg]
          exact le_antisymm (eq.symm.trans_le (high n i)) (low _ j))
        rw [a,b,(Q n).target,(Q (n+1)).source]
      intro eq
      have h' : Q n i = s (n+1) := meet n ⟨mem n i,eq.symm ▸ mem _ j⟩
      have a := iq n (h'.trans (Q n).target.symm)
      have b := iq (n+1) ((eq.symm.trans h').trans (Q (n+1)).source.symm)
      rw [a,b,fin,beg]
    have lt := lt_of_le_of_lt (high n i) ((inc (show n+1 < m by omega)).trans_le (low m j))
    exact iff_of_false lt.ne fun eq ↦ Set.disjoint_left.mp (apart n m (by omega))
      (mem _ i) (eq.symm ▸ mem m j)
  let K (n : ℕ) := Set.range (fun i : unitInterval ↦ (r n i,Q n i))
  let M := insert ((1 : ℝ),x) (⋃ n, K n)
  have cp : IsCompact M := by
    apply jordanCurves_aux_convergentUnion K (fun n ↦ isCompact_range
      ((continuous_subtype_val.comp (e n).continuous).prodMk (Q n).continuous))
    intro ε pos
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
    refine ⟨n+2,?_⟩
    rintro m le _ ⟨i,rfl⟩
    change max (Dist.dist (r m i) 1) (Dist.dist (Q m i) x) < ε
    refine max_lt ?_ ((mem_ball.mp (small n m le (mem m i))).trans hn)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((high m i).trans (top _).le))]
    have h := (inc.monotone (by omega : n ≤ m)).trans (low m i)
    unfold t at h
    linarith
  have inK (n i) : (r n i,Q n i) ∈ M := .inr (Set.mem_iUnion.mpr ⟨n,i,rfl⟩)
  have all : unitInterval ⊆ Prod.fst '' M := by
    intro a ha
    rcases ha.2.eq_or_lt with h|h
    · exact ⟨_,Set.mem_insert _ _,h.symm⟩
    obtain ⟨N,lt⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have ex : ∃ n, a ≤ t (n+1) := ⟨N,le_trans
      (show a ≤ t N by unfold t; linarith) (up N).le⟩
    let n := Nat.find ex
    have lower : t n ≤ a := by
      cases en : n with
      | zero => rw [zero]; exact ha.1
      | succ k =>
        have out := Nat.find_min ex (show k < n by omega)
        exact le_of_not_ge out
    obtain ⟨i,hi⟩ := (e n).surjective ⟨a,lower,Nat.find_spec ex⟩
    exact ⟨_,inK n i,congrArg Subtype.val hi⟩
  have endpt : (0,u) ∈ M := by simpa [beg,zero,init] using inK 0 0
  have times : ∀ a ∈ M, a.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rintro a (rfl|h)
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨n,i,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨zero ▸ (inc.monotone (Nat.zero_le n)).trans (low n i),
      (high n i).trans (top _).le⟩
  have bd {a : ℝ × ℂ} (h : a ∈ ⋃ n, K n) : a.1 < 1 ∧ a.2 ∈ U := by
    obtain ⟨n,i,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨(high n i).trans_lt (top _),sub n (mem _ i)⟩
  have miss : x ∉ U := by rw [dom.1.frontier_eq] at hx; exact hx.2
  refine ⟨_,?_,jordanCurves_aux_parametrize cp times all ?_ endpt (Set.mem_insert _ _)⟩
  · rintro _ ⟨a,rfl|h,rfl⟩
    · exact .inl rfl
    exact .inr (bd h).2
  rintro a (rfl|h) b (rfl|k)
  · simp
  · exact iff_of_false (bd k).1.ne' fun e ↦ miss ((show b.2 = x from e.symm) ▸ (bd k).2)
  · exact iff_of_false (bd h).1.ne fun e ↦ miss ((show a.2 = x from e) ▸ (bd h).2)
  obtain ⟨n,i,rfl⟩ := Set.mem_iUnion.mp h
  obtain ⟨m,j,rfl⟩ := Set.mem_iUnion.mp k
  rcases le_total n m with l|l
  · exact compat n m i j l
  exact eq_comm.trans ((compat m n j i l).trans eq_comm)

theorem jordanCurves_aux_bridge {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x y : ℂ} (hx : x ∈ frontier U) (hy : y ∈ frontier U) (ne : x ≠ y) :
    ∃ P, jordanCurves_aux_arc P x y ∧ P \ {x,y} ⊆ U := by
  obtain ⟨u,hu⟩ := dom.2.1.nonempty
  obtain ⟨A,sub,a⟩ := jordanCurves_aux_toBoundary dom hx hu
  obtain ⟨B,inc,b⟩ := jordanCurves_aux_toBoundary dom hy hu
  obtain ⟨P,p,arc⟩ := jordanCurves_aux_splice (jordanCurves_aux_reverse a) b
    ⟨u,jordanCurves_aux_arcEnds a (.inl rfl),jordanCurves_aux_arcEnds b (.inl rfl)⟩ ne
  refine ⟨P,arc,?_⟩
  rintro z ⟨hz,h⟩
  rcases p hz with l|r
  · exact (sub l).resolve_left fun m ↦ h (.inl m)
  exact (inc r).resolve_left fun m ↦ h (.inr m)

/-- A partial matching is single-valued in both directions. -/
private def jordanCurves_aux_exact (M : Set (ℂ × ℂ)) :=
  ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 ↔ a.2 = b.2

private structure jordanCurves_aux_match (M : Set (ℂ × ℂ)) (A B : Set ℂ) : Prop where
  compact : IsCompact M
  single : jordanCurves_aux_exact M
  left : Prod.fst '' M = A
  right : Prod.snd '' M = B

private theorem jordanCurves_aux_proj {M : Set (ℂ × ℂ)} {A : Set ℂ}
    (cp : IsCompact M) {p : ℂ × ℂ → ℂ} (c : Continuous p) (h : Set.InjOn p M)
    (eq : p '' M = A) :
    ∃ e : M ≃ₜ A, ∀ a : M, (e a).val = p a.val := by
  let _ := isCompact_iff_compactSpace.mp cp
  let f : M → A := fun a ↦ ⟨_,eq.subset (Set.mem_image_of_mem p a.property)⟩
  have cf : Continuous f := (c.comp continuous_subtype_val).subtype_mk _
  have bi : Bijective f := by
    refine ⟨fun a b e ↦ Subtype.ext (h a.property b.property (congrArg Subtype.val e)),?_⟩
    intro x
    obtain ⟨z,hz,e⟩ := eq.symm.subset x.property
    exact ⟨⟨z,hz⟩,Subtype.ext e⟩
  exact ⟨(show Continuous (Equiv.ofBijective f bi) from cf).homeoOfEquivCompactToT2,fun _ ↦ rfl⟩

private theorem jordanCurves_aux_homeo {M : Set (ℂ × ℂ)} {A B : Set ℂ}
    (m : jordanCurves_aux_match M A B) :
    ∃ e : A ≃ₜ B, ∀ x : A, (x.val,(e x).val) ∈ M := by
  obtain ⟨p,hp⟩ := jordanCurves_aux_proj m.compact continuous_fst
    (fun a ha b hb eq ↦ Prod.ext eq ((m.single a ha b hb).mp eq)) m.left
  obtain ⟨q,hq⟩ := jordanCurves_aux_proj m.compact continuous_snd
    (fun a ha b hb eq ↦ Prod.ext ((m.single a ha b hb).mpr eq) eq) m.right
  refine ⟨p.symm.trans q,fun x ↦ ?_⟩
  have e := (hp (p.symm x)).symm.trans (congrArg Subtype.val (p.apply_symm_apply x))
  have eq : (x.val,(q (p.symm x)).val) = (p.symm x).val := Prod.ext e.symm (hq _)
  exact eq.symm ▸ (p.symm x).property

private theorem jordanCurves_aux_map {M : Set (ℂ × ℂ)} {A B : Set ℂ}
    (m : jordanCurves_aux_match M A B) :
    ∃ f : ℂ → ℂ, ContinuousOn f A ∧ Set.InjOn f A ∧ f '' A = B ∧ ∀ x ∈ A, (x,f x) ∈ M := by
  obtain ⟨e,he⟩ := jordanCurves_aux_homeo m
  let f := Function.extend (Subtype.val : A → ℂ) (fun z ↦ (e z).val) id
  have eval (z : A) : f z.val = (e z).val := Subtype.val_injective.extend_apply _ _ z
  have h (x) (hx : x ∈ A) : (x,f x) ∈ M := by
    rw [show f x = _ from eval ⟨x,hx⟩]
    exact he ⟨x,hx⟩
  refine ⟨f,?_,fun x hx y hy eq ↦ (m.single _ (h x hx) _ (h y hy)).mpr eq,?_,h⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have eq : A.domRestrict f = (Subtype.val : B → ℂ) ∘ e := funext eval
    rw [eq]
    exact continuous_subtype_val.comp e.continuous
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact m.right.subset ⟨_,h x hx,rfl⟩
  intro y hy
  obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
  exact ⟨_,z.property,(eval z).trans (congrArg Subtype.val hz)⟩

theorem jordanCurves_aux_mapArc {A K : Set ℂ} {x y : ℂ}
    (a : jordanCurves_aux_arc A x y) (sub : A ⊆ K) {f : ℂ → ℂ}
    (c : ContinuousOn f K) (inj : Set.InjOn f K) :
    jordanCurves_aux_arc (f '' A) (f x) (f y) := by
  obtain ⟨P,p,rfl⟩ := a
  have h i := sub (Set.mem_range_self (f := P) i)
  have cont : Continuous (f ∘ P) := c.comp_continuous P.continuous h
  exact ⟨⟨⟨_,cont⟩,congrArg f P.source,congrArg f P.target⟩,
    fun i j eq ↦ p (inj (h i) (h j) eq),Set.range_comp f P⟩

private theorem jordanCurves_aux_pairArcs {P Q : Set ℂ} {x y u v : ℂ}
    (p : jordanCurves_aux_arc P x y) (q : jordanCurves_aux_arc Q u v) :
    ∃ N, jordanCurves_aux_match N P Q ∧ (x,u) ∈ N ∧ (y,v) ∈ N := by
  obtain ⟨p,i,rfl⟩ := p
  obtain ⟨q,j,rfl⟩ := q
  let F (s : unitInterval) := (p s,q s)
  refine ⟨Set.range F,⟨isCompact_range (p.continuous.prodMk q.continuous),?_,?_,?_⟩,
    ⟨0,Prod.ext p.source q.source⟩,⟨1,Prod.ext p.target q.target⟩⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact i.eq_iff.trans j.eq_iff.symm
  · exact (Set.range_comp Prod.fst F).symm
  exact (Set.range_comp Prod.snd F).symm

/-- Extend a matching by a pair of new paths. No new point of either
path can coincide with a point of the old drawing except at the ends. -/
private theorem jordanCurves_aux_enlarge {M N : Set (ℂ × ℂ)} {K H P Q : Set ℂ}
    (m : jordanCurves_aux_match M K H) (n : jordanCurves_aux_match N P Q)
    {x y u v : ℂ} (a : (x,u) ∈ M ∩ N) (b : (y,v) ∈ M ∩ N)
    (l : K ∩ P ⊆ {x,y}) (r : H ∩ Q ⊆ {u,v}) :
    jordanCurves_aux_exact (M ∪ N) := by
  have mix (p) (hp : p ∈ M) (q) (hq : q ∈ N) : p.1 = q.1 ↔ p.2 = q.2 := by
    have atEnd (z : ℂ × ℂ) (h : z ∈ M ∩ N) :
        (p.1 = q.1 → p.1 = z.1 → p.2 = q.2) ∧
        (p.2 = q.2 → p.2 = z.2 → p.1 = q.1) := by
      have i := m.single _ hp _ h.1
      have j := n.single _ hq _ h.2
      exact ⟨fun e k ↦ (i.mp k).trans (j.mp (e.symm.trans k)).symm,
        fun e k ↦ (i.mpr k).trans (j.mpr (e.symm.trans k)).symm⟩
    constructor
    · intro e
      exact (l ⟨m.left.subset ⟨p,hp,rfl⟩,n.left.subset ⟨q,hq,e.symm⟩⟩).elim
        ((atEnd _ a).1 e) ((atEnd _ b).1 e)
    intro e
    exact (r ⟨m.right.subset ⟨p,hp,rfl⟩,n.right.subset ⟨q,hq,e.symm⟩⟩).elim
      ((atEnd _ a).2 e) ((atEnd _ b).2 e)
  rintro p (hp|hp) q (hq|hq)
  · exact m.single _ hp _ hq
  · exact mix _ hp _ hq
  · exact eq_comm.trans ((mix _ hq _ hp).trans eq_comm)
  exact n.single _ hp _ hq

private theorem jordanCurves_aux_restrict {M N : Set (ℂ × ℂ)} {K H P Q A : Set ℂ}
    (m : jordanCurves_aux_match M K H) (n : jordanCurves_aux_match N P Q)
    (single : jordanCurves_aux_exact (M ∪ N)) (ca : IsCompact A)
    {f : ℂ → ℂ} (map : ∀ x ∈ A, (x,f x) ∈ M) :
    ∃ D ⊆ M ∪ N, jordanCurves_aux_match D (A ∪ P) (f '' A ∪ Q) := by
  let R := M ∩ Prod.fst ⁻¹' A
  have left : Prod.fst '' R = A := Set.Subset.antisymm
    (by rintro _ ⟨_,⟨_,h⟩,rfl⟩; exact h) (fun x h ↦ ⟨_,⟨map x h,h⟩,rfl⟩)
  have right : Prod.snd '' R = f '' A := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z,⟨h,hz⟩,rfl⟩
      exact ⟨_,hz,(m.single _ (map _ hz) _ h).mp rfl⟩
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,⟨map x h,h⟩,rfl⟩
  have sub : R ∪ N ⊆ M ∪ N := Set.union_subset_union Set.inter_subset_left Set.Subset.rfl
  exact ⟨_,sub,⟨(m.compact.inter_right (ca.isClosed.preimage continuous_fst)).union n.compact,
    fun _ h _ k ↦ single _ (sub h) _ (sub k),by rw [Set.image_union,left,n.left],
    by rw [Set.image_union,right,n.right]⟩⟩

private def jordanCurves_aux_halves (U S T : Set ℂ) :=
  S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧ closure S ∪ closure T = closure U

/-- A common refinement of the two drawings. K is the union of the
products of corresponding closed faces, and M matches the outer cycles. -/
private inductive jordanCurves_aux_net (goal : Set ℂ → Set ℂ → Prop) :
    Set ℂ → Set ℂ → Set (ℂ × ℂ) → Set (ℂ × ℂ) → Prop
  | leaf {U V M} (du : jordanCurves_aux_domain U) (dv : jordanCurves_aux_domain V)
      (h : jordanCurves_aux_match M (frontier U) (frontier V)) (done : goal U V) :
      jordanCurves_aux_net goal U V M (closure U ×ˢ closure V)
  | node {U V S T S' T' M A B K H}
      (du : jordanCurves_aux_domain U) (dv : jordanCurves_aux_domain V)
      (h : jordanCurves_aux_match M (frontier U) (frontier V))
      (a : jordanCurves_aux_halves U S T) (b : jordanCurves_aux_halves V S' T')
      (single : jordanCurves_aux_exact (M ∪ A ∪ B))
      (l : jordanCurves_aux_net goal S S' A K)
      (r : jordanCurves_aux_net goal T T' B H) :
      jordanCurves_aux_net goal U V M (K ∪ H)

private theorem jordanCurves_aux_heads {F U V M K} (net : jordanCurves_aux_net F U V M K) :
    jordanCurves_aux_domain U ∧ jordanCurves_aux_domain V ∧
      jordanCurves_aux_match M (frontier U) (frontier V) := by
  cases net with
  | leaf a b h _ | node a b h => exact ⟨a,b,h⟩

private theorem jordanCurves_aux_transfer {F : Set ℂ → Prop} {U : Set ℂ}
    (tree : jordanCurves_aux_tree F U) {V : Set ℂ} (dv : jordanCurves_aux_domain V)
    {M : Set (ℂ × ℂ)} (h : jordanCurves_aux_match M (frontier U) (frontier V)) :
    ∃ K, jordanCurves_aux_net (fun W _ ↦ F W) U V M K := by
  induction tree generalizing V M with
  | leaf dom done => exact ⟨_,.leaf dom dv h done⟩
  | @node U S T A B P x y dom a b p edge meet inside fs ft dis split cover _ _ _ l r =>
    obtain ⟨f,cf,inj,onto,map⟩ := jordanCurves_aux_map h
    have au : A ⊆ frontier U := Set.subset_union_left.trans edge.symm.subset
    have bu : B ⊆ frontier U := Set.subset_union_right.trans edge.symm.subset
    have hx := au (jordanCurves_aux_arcEnds a (.inl rfl))
    have hy := au (jordanCurves_aux_arcEnds a (.inr rfl))
    have ne : x ≠ y := by
      obtain ⟨q,i,_⟩ := p
      intro e
      exact zero_ne_one (i (q.source.trans (e.trans q.target.symm)))
    have fx : f x ∈ frontier V := onto.subset ⟨x,hx,rfl⟩
    have fy : f y ∈ frontier V := onto.subset ⟨y,hy,rfl⟩
    obtain ⟨Q,q,inner⟩ := jordanCurves_aux_bridge dv fx fy (inj.ne hx hy ne)
    have edge' : frontier V = f '' A ∪ f '' B := by rw [← Set.image_union,← edge,onto]
    have meet' : f '' A ∩ f '' B ⊆ {f x,f y} := by
      rintro _ ⟨⟨z,hz,rfl⟩,w,hw,e⟩
      have ez := inj (bu hw) (au hz) e
      rcases meet ⟨hz,ez ▸ hw⟩ with rfl|rfl
      · exact .inl rfl
      exact .inr rfl
    obtain ⟨S',T',ds,dt,fs',ft',d,u,c,_⟩ := jordanCurves_aux_crosscut dv
      (jordanCurves_aux_mapArc a au cf inj) (jordanCurves_aux_mapArc b bu cf inj)
      q edge' meet' inner
    obtain ⟨N,n,nx,ny⟩ := jordanCurves_aux_pairArcs p q
    have exact' := jordanCurves_aux_enlarge h n ⟨map x hx,nx⟩ ⟨map y hy,ny⟩
      (fun z hz ↦ by
        by_contra k
        exact (dom.1.frontier_eq.subset hz.1).2 (inside ⟨hz.2,k⟩))
      (fun z hz ↦ by
        by_contra k
        exact (dv.1.frontier_eq.subset hz.1).2 (inner ⟨hz.2,k⟩))
    obtain ⟨L,ls,hl⟩ := jordanCurves_aux_restrict h n exact' (jordanCurves_aux_compactArc a)
      (fun z hz ↦ map z (au hz))
    obtain ⟨R,rs,hr⟩ := jordanCurves_aux_restrict h n exact' (jordanCurves_aux_compactArc b)
      (fun z hz ↦ map z (bu hz))
    rw [← fs,← fs'] at hl
    rw [← ft,← ft'] at hr
    obtain ⟨K,kl⟩ := l ds hl
    obtain ⟨H,kr⟩ := r dt hr
    have sub : M ∪ L ∪ R ⊆ M ∪ N := Set.union_subset
      (Set.union_subset Set.subset_union_left ls) rs
    exact ⟨_,.node dom dv h
      ⟨Set.subset_union_left.trans (split.symm.subset.trans Set.sdiff_subset),
        Set.subset_union_right.trans (split.symm.subset.trans Set.sdiff_subset),dis,cover⟩
      ⟨Set.subset_union_left.trans (u.symm.subset.trans Set.sdiff_subset),
        Set.subset_union_right.trans (u.symm.subset.trans Set.sdiff_subset),d,c⟩
      (fun _ i _ j ↦ exact' _ (sub i) _ (sub j)) kl kr⟩

private theorem jordanCurves_aux_swapExact {M : Set (ℂ × ℂ)}
    (h : jordanCurves_aux_exact M) : jordanCurves_aux_exact (Prod.swap '' M) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (h _ hx _ hy).symm

private theorem jordanCurves_aux_swap {M : Set (ℂ × ℂ)} {A B : Set ℂ}
    (m : jordanCurves_aux_match M A B) : jordanCurves_aux_match (Prod.swap '' M) B A := by
  refine ⟨m.compact.image continuous_swap,jordanCurves_aux_swapExact m.single,?_,?_⟩
  · rw [Set.image_image]
    exact m.right
  rw [Set.image_image]
  exact m.left

private theorem jordanCurves_aux_swapNet {F U V M K} (net : jordanCurves_aux_net F U V M K) :
    jordanCurves_aux_net (fun A B ↦ F B A) V U (Prod.swap '' M) (Prod.swap '' K) := by
  induction net with
  | leaf du dv h done =>
    rw [Set.image_swap_prod]
    exact .leaf dv du (jordanCurves_aux_swap h) done
  | node du dv h a b single _ _ l r =>
    have sw := jordanCurves_aux_swapExact single
    rw [Set.image_union,Set.image_union] at sw
    rw [Set.image_union]
    exact .node dv du (jordanCurves_aux_swap h) b a sw l r

private theorem jordanCurves_aux_box {F U V M K} (net : jordanCurves_aux_net F U V M K) :
    IsCompact K ∧ Prod.fst '' K = closure U ∧ Prod.snd '' K = closure V := by
  induction net with
  | leaf du dv h done =>
    obtain ⟨x,hx⟩ := du.2.1.nonempty
    obtain ⟨y,hy⟩ := dv.2.1.nonempty
    exact ⟨du.2.2.1.prod dv.2.2.1,Set.Subset.antisymm
      (by rintro _ ⟨p,hp,rfl⟩; exact hp.1)
      (fun w hw ↦ ⟨(w,y),⟨hw,subset_closure hy⟩,rfl⟩),
      Set.Subset.antisymm (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
      (fun w hw ↦ ⟨(x,w),⟨subset_closure hx,hw⟩,rfl⟩)⟩
  | node _ _ _ a b _ _ _ l r =>
    exact ⟨l.1.union r.1,by rw [Set.image_union,l.2.1,r.2.1,a.2.2.2],
      by rw [Set.image_union,l.2.2,r.2.2,b.2.2.2]⟩

private theorem jordanCurves_aux_refineNet {F G U V M K} (net : jordanCurves_aux_net F U V M K)
    (next : ∀ A ⊆ U, ∀ B ⊆ V, jordanCurves_aux_domain A → jordanCurves_aux_domain B →
      F A B → ∀ N, jordanCurves_aux_match N (frontier A) (frontier B) →
        ∃ H, jordanCurves_aux_net G A B N H) :
    ∃ H ⊆ K, jordanCurves_aux_net G U V M H := by
  induction net with
  | leaf du dv h done =>
    obtain ⟨H,t⟩ := next _ Set.Subset.rfl _ Set.Subset.rfl du dv done _ h
    have box := jordanCurves_aux_box t
    exact ⟨H,fun _ hp ↦ ⟨box.2.1.subset ⟨_,hp,rfl⟩,box.2.2.subset ⟨_,hp,rfl⟩⟩,t⟩
  | node du dv h a b single _ _ l r =>
    obtain ⟨J,j,lj⟩ := l fun C c D d ↦ next C (c.trans a.1) D (d.trans b.1)
    obtain ⟨I,i,ri⟩ := r fun C c D d ↦ next C (c.trans a.2.1) D (d.trans b.2.1)
    exact ⟨_,Set.union_subset_union j i,.node du dv h a b single lj ri⟩

private def jordanCurves_aux_short (ε : ℝ) (U : Set ℂ) :=
  ∀ x ∈ closure U, ∀ y ∈ closure U, Dist.dist x y < ε

private theorem jordanCurves_aux_twoGrids {U V M} (du : jordanCurves_aux_domain U)
    (dv : jordanCurves_aux_domain V) (h : jordanCurves_aux_match M (frontier U) (frontier V))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ K, jordanCurves_aux_net (fun A B ↦ jordanCurves_aux_short ε A ∧
      jordanCurves_aux_short ε B) U V M K := by
  obtain ⟨K,k⟩ := jordanCurves_aux_transfer (jordanCurves_aux_fine du pos) dv h
  suffices e : ∃ H ⊆ K, jordanCurves_aux_net (fun A B ↦ jordanCurves_aux_short ε A ∧
      jordanCurves_aux_short ε B) U V M H by
    obtain ⟨H,_,g⟩ := e
    exact ⟨H,g⟩
  apply jordanCurves_aux_refineNet k
  intro A _ B _ da db sa N n
  obtain ⟨J,j⟩ := jordanCurves_aux_transfer (jordanCurves_aux_fine db pos) da
    (jordanCurves_aux_swap n)
  have sw := jordanCurves_aux_swapNet j
  rw [Set.image_image,show (fun x : ℂ × ℂ ↦ x.swap.swap) = id from rfl,
    Set.image_id] at sw
  obtain ⟨R,_,r⟩ := jordanCurves_aux_refineNet (G := fun C D ↦
    jordanCurves_aux_short ε C ∧ jordanCurves_aux_short ε D) sw
    (fun C ca D _ dc dd sd _ m ↦ ⟨_,.leaf dc dd m
      ⟨fun _ hx _ hy ↦ sa _ (closure_mono ca hx) _ (closure_mono ca hy),sd⟩⟩)
  exact ⟨R,r⟩

private theorem jordanCurves_aux_onEdge {F U V M K} (net : jordanCurves_aux_net F U V M K)
    {R : Set (ℂ × ℂ)} (exact' : jordanCurves_aux_exact R) (sub : M ⊆ R)
    {p : ℂ × ℂ} (hp : p ∈ R) (cl : p.1 ∈ closure U) (out : p.1 ∉ U) : p ∈ M := by
  have dom := jordanCurves_aux_heads net
  have h : p.1 ∈ frontier U := ⟨cl,fun i ↦ out (interior_subset i)⟩
  obtain ⟨z,hz,e⟩ := dom.2.2.left.symm.subset h
  have ze : z = p := Prod.ext e ((exact' _ (sub hz) _ hp).mp e)
  exact ze ▸ hz

private theorem jordanCurves_aux_kept {F U V M K} (net : jordanCurves_aux_net F U V M K) :
    M ⊆ K := by
  induction net with
  | leaf _ _ h _ =>
    exact fun _ m ↦ ⟨frontier_subset_closure (h.left.subset ⟨_,m,rfl⟩),
      frontier_subset_closure (h.right.subset ⟨_,m,rfl⟩)⟩
  | node du _ h a _ single l r ih ik =>
    intro p hp
    have hx := du.1.frontier_eq.subset (h.left.subset ⟨p,hp,rfl⟩)
    rcases a.2.2.2.symm.subset hx.1 with s|t
    · exact .inl (ih (jordanCurves_aux_onEdge l single (fun _ i ↦ .inl (.inr i))
        (.inl (.inl hp)) s fun m ↦ hx.2 (a.1 m)))
    exact .inr (ik (jordanCurves_aux_onEdge r single Set.subset_union_right
      (.inl (.inl hp)) t fun m ↦ hx.2 (a.2.1 m)))

private theorem jordanCurves_aux_pin {F U V M K} (net : jordanCurves_aux_net F U V M K)
    {ε : ℝ} (short : ∀ A B, F A B → jordanCurves_aux_short ε B) :
    ∀ p ∈ K, ∀ q ∈ M, p.1 = q.1 → Dist.dist p.2 q.2 < ε := by
  induction net with
  | leaf _ _ h done =>
    exact fun _ hp _ hq _ ↦ short _ _ done _ hp.2 _
      (frontier_subset_closure (h.right.subset ⟨_,hq,rfl⟩))
  | node du _ h a _ single l r ih ik =>
    intro p hp q hq eq
    have hx := du.1.frontier_eq.subset (h.left.subset ⟨q,hq,rfl⟩)
    rcases hp with m|m
    · exact ih p m q (jordanCurves_aux_onEdge l single (fun _ i ↦ .inl (.inr i))
        (.inl (.inl hq)) ((jordanCurves_aux_box l).2.1.subset ⟨p,m,eq⟩)
        (fun i ↦ hx.2 (a.1 i))) eq
    exact ik p m q (jordanCurves_aux_onEdge r single Set.subset_union_right
      (.inl (.inl hq)) ((jordanCurves_aux_box r).2.1.subset ⟨p,m,eq⟩)
      (fun i ↦ hx.2 (a.2.1 i))) eq

/-- For points of different closed faces the first cut separating
their faces supplies a common boundary value. -/
private theorem jordanCurves_aux_fiber {F U V M K} (net : jordanCurves_aux_net F U V M K)
    {ε : ℝ} (short : ∀ A B, F A B → jordanCurves_aux_short ε B) :
    ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → Dist.dist p.2 q.2 < 2*ε := by
  induction net with
  | leaf _ _ _ done =>
    intro p hp q hq _
    have h := short _ _ done _ hp.2 _ hq.2
    linarith [dist_nonneg (x := p.2) (y := q.2)]
  | @node U V S T S' T' M A B K H _ _ _ a _ single l r ih ik =>
    have across (p) (hp : p ∈ K) (q) (hq : q ∈ H) (eq : p.1 = q.1) :
        Dist.dist p.2 q.2 < 2*ε := by
      have cs := (jordanCurves_aux_box l).2.1.subset ⟨p,hp,rfl⟩
      have ct := (jordanCurves_aux_box r).2.1.subset ⟨q,hq,eq.symm⟩
      have ld := jordanCurves_aux_heads l
      have rd := jordanCurves_aux_heads r
      have edge : p.1 ∈ frontier S := by
        rw [ld.1.1.frontier_eq]
        exact ⟨cs,Set.disjoint_right.mp (a.2.2.1.closure_right ld.1.1) ct⟩
      obtain ⟨z,hz,e⟩ := ld.2.2.left.symm.subset edge
      have zt := jordanCurves_aux_onEdge r single Set.subset_union_right
        (show z ∈ M ∪ A ∪ B from .inl (.inr hz)) (e.symm ▸ ct)
        (e.symm ▸ Set.disjoint_left.mp (a.2.2.1.closure_left rd.1.1) cs)
      have left := jordanCurves_aux_pin l short p hp z hz e.symm
      have right := jordanCurves_aux_pin r short q hq z zt (e.trans eq).symm
      linarith [dist_triangle_right p.2 q.2 z.2]
    rintro p (hp|hp) q (hq|hq) eq
    · exact ih p hp q hq eq
    · exact across p hp q hq eq
    · rw [dist_comm]; exact across q hq p hp eq.symm
    exact ik p hp q hq eq

private theorem jordanCurves_aux_nestedImage {K : ℕ → Set (ℂ × ℂ)}
    (cp : ∀ n, IsCompact (K n)) (down : ∀ n, K (n+1) ⊆ K n)
    {p : ℂ × ℂ → ℂ} (c : Continuous p) {A : Set ℂ}
    (all : ∀ n, p '' K n = A) : p '' (⋂ n, K n) = A := by
  refine Set.Subset.antisymm ((Set.image_mono (Set.iInter_subset _ 0)).trans (all 0).subset) ?_
  intro x hx
  let H (n) := K n ∩ p ⁻¹' {x}
  have compact (n) : IsCompact (H n) := (cp n).inter_right (isClosed_singleton.preimage c)
  have nonempty (n) : (H n).Nonempty := by
    obtain ⟨z,hz,e⟩ := (all n).symm.subset hx
    exact ⟨z,hz,e⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed H
    (fun n ↦ Set.inter_subset_inter (down n) Set.Subset.rfl) nonempty (compact 0)
      (fun n ↦ (compact n).isClosed)
  exact ⟨z,Set.mem_iInter.mpr (fun n ↦ (Set.mem_iInter.mp hz n).1),(Set.mem_iInter.mp hz 0).2⟩

private theorem jordanCurves_aux_nets {U V M} (du : jordanCurves_aux_domain U)
    (dv : jordanCurves_aux_domain V) (h : jordanCurves_aux_match M (frontier U) (frontier V)) :
    ∃ K : ℕ → Set (ℂ × ℂ), (∀ n, K (n+1) ⊆ K n) ∧ ∀ n : ℕ,
      jordanCurves_aux_net (fun A B ↦ jordanCurves_aux_short (1/(n+1 : ℝ)) A ∧
        jordanCurves_aux_short (1/(n+1 : ℝ)) B) U V M (K n) := by
  let F (n : ℕ) (A B : Set ℂ) := jordanCurves_aux_short (1/(n+1 : ℝ)) A ∧
    jordanCurves_aux_short (1/(n+1 : ℝ)) B
  let X (n : ℕ) := {K | jordanCurves_aux_net (F n) U V M K}
  have start : (X 0).Nonempty := jordanCurves_aux_twoGrids du dv h (by positivity)
  have step (n : ℕ) (K : X n) : ∃ L : X (n+1), L.val ⊆ K.val := by
    obtain ⟨H,sub,g⟩ := jordanCurves_aux_refineNet (G := F (n+1)) K.property
      (fun _ _ _ _ da db _ _ m ↦ jordanCurves_aux_twoGrids da db m (by positivity))
    exact ⟨⟨H,g⟩,sub⟩
  choose next small using step
  let Z : (n : ℕ) → X n := Nat.rec (motive := fun n ↦ ↥(X n))
    ⟨_,start.choose_spec⟩ next
  exact ⟨fun n ↦ (Z n).val,fun n ↦ small n (Z n),fun n ↦ (Z n).property⟩

private theorem jordanCurves_aux_limitMatch {U V M} (du : jordanCurves_aux_domain U)
    (dv : jordanCurves_aux_domain V) (h : jordanCurves_aux_match M (frontier U) (frontier V)) :
    ∃ R, jordanCurves_aux_match R (closure U) (closure V) ∧ M ⊆ R := by
  obtain ⟨K,down,net⟩ := jordanCurves_aux_nets du dv h
  have cp (n) := (jordanCurves_aux_box (net n)).1
  have left := jordanCurves_aux_nestedImage cp down continuous_fst
    (fun n ↦ (jordanCurves_aux_box (net n)).2.1)
  have right := jordanCurves_aux_nestedImage cp down continuous_snd
    (fun n ↦ (jordanCurves_aux_box (net n)).2.2)
  have eq {x y : ℂ} (small : ∀ n : ℕ, Dist.dist x y < 2 * (1/(n+1 : ℝ))) : x = y := by
    by_contra ne
    obtain ⟨n,h⟩ := exists_nat_one_div_lt (half_pos (dist_pos.mpr ne))
    linarith [small n]
  refine ⟨_,⟨(cp 0).of_isClosed_subset (isClosed_iInter (fun n ↦ (cp n).isClosed))
    (Set.iInter_subset _ 0),?_,left,right⟩,Set.subset_iInter fun n ↦ jordanCurves_aux_kept (net n)⟩
  intro p hp q hq
  constructor
  · intro e
    apply eq
    intro n
    exact jordanCurves_aux_fiber (net n) (fun _ _ k ↦ k.2)
      p (Set.mem_iInter.mp hp n) q (Set.mem_iInter.mp hq n) e
  intro e
  apply eq
  intro n
  exact jordanCurves_aux_fiber (jordanCurves_aux_swapNet (net n)) (fun _ _ k ↦ k.1)
    p.swap ⟨_,Set.mem_iInter.mp hp n,rfl⟩ q.swap ⟨_,Set.mem_iInter.mp hq n,rfl⟩ e

/-- Thomassen, Theorem 3.1, bounded faces. Nested products of paired
closed faces give the graph of the extension. Both projections are
onto by compactness and one-to-one by the two diameter estimates. -/
private theorem jordanCurves_aux_extendFace {U V : Set ℂ} (du : jordanCurves_aux_domain U)
    (dv : jordanCurves_aux_domain V) (f : ↥(frontier U) ≃ₜ ↥(frontier V)) :
    ∃ e : ↥(closure U) ≃ₜ ↥(closure V), ∀ x : frontier U,
      (e ⟨x.val,frontier_subset_closure x.property⟩).val = (f x).val := by
  let g (x : frontier U) := (x.val,(f x).val)
  let _ := isCompact_iff_compactSpace.mp
    (du.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have h : jordanCurves_aux_match (Set.range g) (frontier U) (frontier V) := by
    refine ⟨isCompact_range (show Continuous g by unfold g; fun_prop),?_,?_,?_⟩
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact ⟨fun e ↦ congrArg (fun z ↦ (f z).val) (Subtype.ext e),
        fun e ↦ congrArg Subtype.val (f.injective (Subtype.ext e))⟩
    · refine Set.Subset.antisymm ?_ (fun x hx ↦ ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩)
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact x.property
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact (f x).property
    intro y hy
    obtain ⟨x,e⟩ := f.surjective ⟨y,hy⟩
    exact ⟨_,⟨x,rfl⟩,congrArg Subtype.val e⟩
  obtain ⟨R,m,sub⟩ := jordanCurves_aux_limitMatch du dv h
  obtain ⟨e,he⟩ := jordanCurves_aux_homeo m
  exact ⟨e,fun x ↦ (m.single _ (he ⟨x.val,frontier_subset_closure x.property⟩)
    _ (sub (Set.mem_range_self x))).mp rfl⟩

end

section

open Filter EuclideanGeometry
open scoped Topology

private def jordanCurves_aux_inv (c : ℂ) (p : Sphere) : Sphere :=
  OnePoint.elim p (c : Sphere) fun z ↦ if z = c then OnePoint.infty else ↑(inversion c 1 z)

private theorem jordanCurves_aux_cont (c : ℂ) : Continuous (jordanCurves_aux_inv c) := by
  have e (x : ℂ) (hx : x ≠ c) : jordanCurves_aux_inv c x = ↑(inversion c 1 x) :=
    ite_eq_right hx
  have eq : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  rw [OnePoint.continuous_iff,eq]
  constructor
  · have far : Tendsto (fun z : ℂ ↦ Dist.dist z c) (Bornology.cobounded ℂ) atTop :=
      Metric.tendsto_dist_right_cobounded_atTop c
    have near : Tendsto (inversion c 1) (Bornology.cobounded ℂ) (𝓝 c) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [dist_inversion_center,one_pow,one_div] using! far.inv_tendsto_atTop
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp near).congr'
    filter_upwards [far.eventually (eventually_gt_atTop 0)] with z hz
    exact (e z (dist_pos.mp hz)).symm
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = c
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    have lim := @OnePoint.tendsto_coe_infty ℂ _
    rw [eq] at lim
    rw [show jordanCurves_aux_inv c c = OnePoint.infty from ite_eq_left rfl]
    apply (lim.comp (tendsto_inversion_nhdsNE_center_cobounded
      (c := c) (R := 1) one_ne_zero)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (e z hz).symm
  have ct : ContinuousAt (inversion c 1) x :=
    continuousAt_const.inversion continuousAt_const continuousAt_id hx
  apply (OnePoint.continuous_coe.continuousAt.comp ct).congr
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx] with z hz
  exact (e z hz).symm

private def jordanCurves_aux_inversion (c : ℂ) : Sphere ≃ₜ Sphere :=
  let h : Involutive (jordanCurves_aux_inv c) := by
    intro x
    cases x using OnePoint.rec with
    | infty => simp [jordanCurves_aux_inv]
    | coe z =>
      by_cases hz : z = c
      · subst z; simp [jordanCurves_aux_inv]
      have hn := (inversion_eq_center (R := (1 : ℝ)) one_ne_zero).not.mpr hz
      simp [jordanCurves_aux_inv,hz,hn,inversion_inversion c one_ne_zero]
  ⟨⟨_,_,h,h⟩,jordanCurves_aux_cont c,jordanCurves_aux_cont c⟩

open PlaneWall (liftPlane)
local notation "𝕊₁" => Metric.sphere (0 : ℂ) 1
local notation "𝔹₁" => Metric.ball (0 : ℂ) 1
local notation "𝔻₁" => Metric.closedBall (0 : ℂ) 1

/-- The sphere cannot itself be a simple closed curve. Deleting the two
real points of the circle separates its upper and lower halves, whereas
deleting at most two points of the plane leaves it connected. -/
private theorem jordanCurves_aux_proper (f : Sphere ≃ₜ ↥𝕊₁) : False := by
  let g (z : Sphere) := (f z).val
  have cg : Continuous g := continuous_subtype_val.comp f.continuous
  let h (z : ℂ) := g z
  have inj : Injective h := fun _ _ eq ↦ OnePoint.coe_injective (f.injective (Subtype.ext eq))
  let Z := h ⁻¹' ({1,-1} : Set ℂ)
  have fin : Z.Finite := (Set.toFinite ({1,-1} : Set ℂ)).preimage inj.injOn
  have con := fin.countable.isConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have zero (z) (hz : (h z).im = 0) : z ∈ Z := by
    have hn : ‖h z‖ = 1 := by simp [h,g]
    have sq := Complex.normSq_eq_norm_sq (h z)
    rw [Complex.normSq_apply,hz,hn] at sq
    rcases mul_eq_zero.mp (show ((h z).re - 1) * ((h z).re + 1) = 0 by nlinarith) with a|a
    · exact .inl (Complex.ext (by simp; linarith) (by simp [hz]))
    exact .inr (show h z = -1 from Complex.ext (by simp; linarith) (by simp [hz]))
  have nz (z) (hz : (h z).im ≠ 0) : z ∈ Zᶜ := by
    intro mem
    rcases (show h z = 1 ∨ h z = -1 from mem) with e|e <;> exact hz (by simp [e])
  have dense : DenseRange (fun t : ℂ ↦ (t : Sphere)) := OnePoint.denseRange_coe
  obtain ⟨u,hu⟩ := dense.exists_mem_open
    (isOpen_lt (Complex.continuous_im.comp cg) (continuous_const (y := (0:ℝ)))) (by
      refine ⟨f.symm ⟨-Complex.I,by simp⟩,?_⟩
      simp [g])
  obtain ⟨v,hv⟩ := dense.exists_mem_open
    (isOpen_lt (continuous_const (y := (0:ℝ))) (Complex.continuous_im.comp cg)) (by
      refine ⟨f.symm ⟨Complex.I,by simp⟩,?_⟩
      simp [g])
  change (h u).im < 0 at hu
  change 0 < (h v).im at hv
  obtain ⟨z,hz,ez⟩ := con.2.intermediate_value (nz u hu.ne) (nz v hv.ne')
    (Complex.continuous_im.comp (cg.comp OnePoint.continuous_coe)).continuousOn ⟨hu.le,hv.le⟩
  exact hz (zero z ez)

/-- Two disjoint connected open sets are exactly the components of their union. -/
theorem jordanCurves_aux_components {S T U : Set Sphere}
    (os : IsOpen S) (ot : IsOpen T) (cs : IsConnected S) (ct : IsConnected T)
    (dis : Disjoint S T) (eq : U = S ∪ T) : S ≠ T ∧ components U = {S,T} := by
  have side {A B : Set Sphere} (oa : IsOpen A) (ob : IsOpen B) (ca : IsConnected A)
      (d : Disjoint A B) (cover : U = A ∪ B) {z} (hz : z ∈ A) :
      connectedComponentIn U z = A := by
    have sub : A ⊆ U := by rw [cover]; exact Set.subset_union_left
    have h := mem_connectedComponentIn (sub hz)
    refine Set.Subset.antisymm ?_ (ca.2.subset_connectedComponentIn hz sub)
    rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn
        A B oa ob ((connectedComponentIn_subset U z).trans cover.subset)
        (by rw [Set.disjoint_iff_inter_eq_empty.mp d,Set.inter_empty]) with l|r
    · exact l
    exact (Set.disjoint_left.mp d hz (r h)).elim
  have left := @side S T os ot cs dis eq
  have right := @side T S ot os ct dis.symm (eq.trans (Set.union_comm ..))
  obtain ⟨s,hs⟩ := cs.1
  obtain ⟨t,ht⟩ := ct.1
  refine ⟨fun e ↦ Set.disjoint_left.mp dis hs (e ▸ hs),?_⟩
  ext W
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (eq.subset hz).imp (fun h ↦ left h) (fun h ↦ right h)
  rintro (rfl|e)
  · exact ⟨s,eq.symm.subset (.inl hs),(left hs).symm⟩
  exact ⟨t,eq.symm.subset (.inr ht),e.trans (right ht).symm⟩

private theorem jordanCurves_aux_ball :
    IsOpen (liftPlane 𝔹₁) ∧ IsConnected (liftPlane 𝔹₁) ∧
      closure (liftPlane 𝔹₁) = liftPlane 𝔻₁ ∧ frontier (liftPlane 𝔹₁) = liftPlane 𝕊₁ := by
  have op : IsOpen (liftPlane 𝔹₁) := OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball
  have cl : closure (liftPlane 𝔹₁) = liftPlane 𝔻₁ := by
    refine Set.Subset.antisymm (closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed) ?_
    rw [← closure_ball _ one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  refine ⟨op,(Metric.isConnected_ball zero_lt_one).image _ OnePoint.continuous_coe.continuousOn,cl,?_⟩
  rw [frontier,op.interior_eq,cl,← Metric.closedBall_sdiff_ball]
  exact (Set.image_sdiff OnePoint.coe_injective _ _).symm

private theorem jordanCurves_aux_partition :
    let J := jordanCurves_aux_inversion 0
    Disjoint (liftPlane 𝔹₁) (J ⁻¹' liftPlane 𝔹₁) ∧
      (liftPlane 𝕊₁)ᶜ = liftPlane 𝔹₁ ∪ J ⁻¹' liftPlane 𝔹₁ := by
  intro J
  have mem (z : ℂ) (S : Set ℂ) : (z : Sphere) ∈ liftPlane S ↔ z ∈ S :=
    OnePoint.coe_injective.mem_set_image
  have out (z : ℂ) : J z ∈ liftPlane 𝔹₁ ↔ 1 < Dist.dist z 0 := by
    by_cases hz : z = 0
    · subst z
      rw [show J (0 : ℂ) = OnePoint.infty from ite_eq_left rfl,dist_self]
      exact iff_of_false OnePoint.infty_notMem_image_coe (by norm_num)
    rw [show J z = ↑(inversion 0 1 z) from ite_eq_right hz,mem,Metric.mem_ball,
      dist_inversion_center,one_pow,one_div,inv_lt_one₀ (dist_pos.mpr hz)]
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ he
    exact (Metric.mem_ball.mp hz).not_ge ((out z).mp he).le
  ext z
  cases z using OnePoint.rec with
  | infty =>
    exact iff_of_true OnePoint.infty_notMem_image_coe
      (.inr ⟨0,Metric.mem_ball_self zero_lt_one,rfl⟩)
  | coe w =>
    rw [Set.mem_compl_iff,mem,Metric.mem_sphere,Set.mem_union,mem,Metric.mem_ball,
      Set.mem_preimage,out]
    exact ne_iff_lt_or_gt

/-- Use a plane chart with pole outside the closed face. This lets
the same grid argument handle the exterior face on the sphere. -/
private theorem jordanCurves_aux_chart {S : Set Sphere} (o : IsOpen S) (c : IsConnected S)
    (J : Sphere ≃ₜ Sphere) (pole : ∀ z ∈ closure S, J z ≠ OnePoint.infty)
    (f : ↥(frontier S) ≃ₜ ↥𝕊₁) :
    ∃ e : ↥(closure S) ≃ₜ ↥𝔻₁, ∀ z : frontier S,
      (e ⟨z.val,frontier_subset_closure z.property⟩).val = (f z).val := by
  let j := J.symm ∘ (fun z : ℂ ↦ (z : Sphere))
  have emb : Topology.IsOpenEmbedding j := J.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have sub : closure S ⊆ Set.range j := by
    intro z hz
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp (pole z hz)
    exact ⟨w,by simp [j,hw]⟩
  let U := j ⁻¹' S
  have cl : closure U = j ⁻¹' closure S :=
    (emb.isOpenMap.preimage_closure_eq_closure_preimage emb.continuous S).symm
  have fr : frontier U = j ⁻¹' frontier S :=
    (emb.isOpenMap.preimage_frontier_eq_frontier_preimage emb.continuous S).symm
  let a := (Homeomorph.setCongr cl).trans (emb.toIsEmbedding.homeomorphOfSubsetRange sub)
  let b := (Homeomorph.setCongr fr).trans (emb.toIsEmbedding.homeomorphOfSubsetRange
    (frontier_subset_closure.trans sub))
  let _ := isCompact_iff_compactSpace.mp (isClosed_closure (s := S)).isCompact
  have du : jordanCurves_aux_domain U :=
    ⟨o.preimage emb.continuous,c.preimage_of_isOpenMap emb.injective emb.isOpenMap
      (subset_closure.trans sub),isCompact_iff_compactSpace.mpr a.symm.compactSpace,⟨b.trans f⟩⟩
  have edge : frontier 𝔹₁ = 𝕊₁ := frontier_ball _ one_ne_zero
  have closed : closure 𝔹₁ = 𝔻₁ := closure_ball _ one_ne_zero
  have dv : jordanCurves_aux_domain 𝔹₁ :=
    ⟨Metric.isOpen_ball,Metric.isConnected_ball zero_lt_one,
      by rw [closed]; exact isCompact_closedBall _ _,⟨Homeomorph.setCongr edge⟩⟩
  obtain ⟨E,agree⟩ := jordanCurves_aux_extendFace du dv
    ((b.trans f).trans (Homeomorph.setCongr edge.symm))
  refine ⟨a.symm.trans (E.trans (Homeomorph.setCongr closed)),fun z ↦ ?_⟩
  obtain ⟨w,rfl⟩ := b.surjective z
  let u : closure U := ⟨w.val,frontier_subset_closure w.property⟩
  have e : (⟨(b w).val,frontier_subset_closure (b w).property⟩ : closure S) = a u := rfl
  rw [e,Homeomorph.trans_apply,a.symm_apply_apply]
  exact agree w

/-- Move the center of the disk to p while fixing its boundary.
The map on each radius is affine. The parameter of the inverse is
the unique solution of t + ‖z - t p‖ = 1. -/
private theorem jordanCurves_aux_moveCenter (p : ↥𝔻₁) (hp : ‖p.val‖ < 1) :
    ∃ e : ↥𝔻₁ ≃ₜ ↥𝔻₁, (e p).val = 0 ∧ ∀ z : ↥𝔻₁, ‖z.val‖ = 1 → e z = z := by
  let g (z : ℂ) := z + (1 - ‖z‖) • p.val
  have bound (z : ↥𝔻₁) : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  have map (z : ↥𝔻₁) : g z.val ∈ 𝔻₁ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (bound z))]
    nlinarith [bound z]
  let G (z : ↥𝔻₁) : ↥𝔻₁ := ⟨g z,map z⟩
  have c : Continuous G := by unfold G g; fun_prop
  have bi : Bijective G := by
    constructor
    · intro x y e
      have eq : x.val - y.val = (‖x.val‖ - ‖y.val‖) • p.val := by
        have h : g x.val = g y.val := congrArg Subtype.val e
        unfold g at h
        rw [show ‖x.val‖ - ‖y.val‖ = (1 - ‖y.val‖) - (1 - ‖x.val‖) by ring,sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
      apply Subtype.ext
      by_contra ne
      have q := congrArg norm eq
      rw [norm_smul,Real.norm_eq_abs] at q
      have strict := mul_lt_mul_of_pos_left hp (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
      exact (lt_irrefl ‖x.val-y.val‖) (calc
        _ = _ := q
        _ ≤ _ := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _)
        _ < _ := by simpa using strict)
    intro z
    let H (t : ℝ) := t + ‖z.val - t • p.val‖
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (show Continuous H by unfold H; fun_prop).continuousOn
      (show (1 : ℝ) ∈ Set.Icc (H 0) (H 1) by simp [H,bound z,norm_nonneg])
    change t + ‖z.val - t • p.val‖ = 1 at e
    have mem : z.val - t • p.val ∈ 𝔻₁ := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [ht.1]
    refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
    change z.val - t • p.val + (1 - ‖z.val - t • p.val‖) • p.val = z.val
    rw [show 1 - ‖z.val - t • p.val‖ = t by linarith,sub_add_cancel]
  let e := (show Continuous (Equiv.ofBijective G bi) from c).homeoOfEquivCompactToT2
  have center : (0 : ℂ) ∈ 𝔻₁ := Metric.mem_closedBall_self zero_le_one
  have zero : e ⟨0,center⟩ = p := Subtype.ext (show g 0 = p.val by simp [g])
  refine ⟨e.symm,by rw [← zero,e.symm_apply_apply],?_⟩
  intro z hz
  exact e.symm_apply_eq.mpr (Subtype.ext (show z.val = g z.val by simp [g,hz]))

private theorem jordanCurves_aux_outer {U : Set ℂ} (dom : jordanCurves_aux_domain U) :
    let A := liftPlane U
    let B := (closure A)ᶜ
    IsOpen A ∧ IsConnected A ∧ OnePoint.infty ∉ closure A ∧ frontier A = liftPlane (frontier U) ∧
    IsOpen B ∧ IsConnected B ∧ frontier B = frontier A := by
  intro A B
  let j := fun z : ℂ ↦ (z : Sphere)
  have cj : Continuous j := OnePoint.continuous_coe
  have oj : IsOpenMap j := OnePoint.isOpenEmbedding_coe.isOpenMap
  have op : IsOpen A := oj _ dom.1
  have cl : closure A = liftPlane (closure U) := Set.Subset.antisymm
    (closure_minimal (Set.image_mono subset_closure) (dom.2.2.1.image cj).isClosed)
    (image_closure_subset_closure_image cj)
  have fr : frontier A = liftPlane (frontier U) := by
    rw [op.frontier_eq,dom.1.frontier_eq,cl]
    exact (Set.image_sdiff OnePoint.coe_injective _ _).symm
  have ob : IsOpen B := isClosed_closure.isOpen_compl
  have pre : j ⁻¹' B = (closure U)ᶜ := by
    unfold B
    rw [Set.preimage_compl,cl]
    exact congrArg (fun T : Set ℂ ↦ Tᶜ) (Set.preimage_image_eq _ OnePoint.coe_injective)
  obtain ⟨_,con,edge⟩ := jordanCurves_aux_otherSide dom
  rw [← pre] at con edge
  refine ⟨op,dom.2.1.image _ cj.continuousOn,by rw [cl]; exact OnePoint.infty_notMem_image_coe,
    fr,ob,(con.image _ cj.continuousOn).subset_closure (Set.image_preimage_subset _ _) ?_,?_⟩
  · intro z hz
    apply _root_.mem_closure_iff.mpr
    intro W ow zw
    obtain ⟨x,hx,hb⟩ := OnePoint.denseRange_coe.exists_mem_open (ow.inter ob) ⟨z,zw,hz⟩
    exact ⟨_,hx,x,hb,rfl⟩
  refine Set.Subset.antisymm (by unfold B; rw [frontier_compl]; exact frontier_closure_subset) ?_
  rw [fr,← edge,← oj.preimage_frontier_eq_frontier_preimage cj]
  exact Set.image_preimage_subset _ _

private theorem jordanCurves_aux_identify {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p q : X → Sphere) (cp : Continuous p) (cq : Continuous q)
    (sp : Surjective p) (sq : Surjective q)
    (eq : ∀ a b, p a = p b ↔ q a = q b) :
    ∃ E : Sphere ≃ₜ Sphere, ∀ x, E (p x) = q x := by
  have surj := sp
  choose f hf using surj
  let g := q ∘ f
  have ev (x) : g (p x) = q x := (eq _ _).mp (hf (p x))
  have cg : Continuous g := by
    rw [(cp.isClosedMap.isQuotientMap cp sp).continuous_iff,show g ∘ p = q from funext ev]
    exact cq
  have bi : Bijective g := by
    constructor
    · intro a b h
      exact (hf a).symm.trans (((eq (f a) (f b)).mpr h).trans (hf b))
    intro b
    obtain ⟨x,rfl⟩ := sq b
    exact ⟨p x,ev x⟩
  exact ⟨(show Continuous (Equiv.ofBijective g bi) from cg).homeoOfEquivCompactToT2,ev⟩

private theorem jordanCurves_aux_glue {A B : Set Sphere} (a : IsClosed A) (b : IsClosed B)
    (cover : ∀ z, z ∈ A ∨ z ∈ B) (f : A → Sphere) (g : B → Sphere)
    (cf : Continuous f) (cg : Continuous g) (i : Injective f) (j : Injective g)
    (onto : ∀ z, z ∈ Set.range f ∨ z ∈ Set.range g)
    (joint : ∀ (x : A) (y : B), x.val = y.val ↔ f x = g y) :
    ∃ E : Sphere ≃ₜ Sphere, (∀ x : A, E x.val = f x) ∧ ∀ y : B, E y.val = g y := by
  let _ := isCompact_iff_compactSpace.mp a.isCompact
  let _ := isCompact_iff_compactSpace.mp b.isCompact
  let p : A ⊕ B → Sphere := Sum.elim Subtype.val Subtype.val
  let q := Sum.elim f g
  have sp : Surjective p := by
    intro z
    rcases cover z with h|h
    · exact ⟨.inl ⟨z,h⟩,rfl⟩
    exact ⟨.inr ⟨z,h⟩,rfl⟩
  have sq : Surjective q := by
    intro z
    rcases onto z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨.inl x,rfl⟩
    exact ⟨.inr y,rfl⟩
  have eq : ∀ x y, p x = p y ↔ q x = q y := by
    rintro (x|x) (y|y)
    · exact Subtype.val_injective.eq_iff.trans i.eq_iff.symm
    · exact joint _ _
    · exact eq_comm.trans ((joint _ _).trans eq_comm)
    exact Subtype.val_injective.eq_iff.trans j.eq_iff.symm
  obtain ⟨E,e⟩ := jordanCurves_aux_identify p q
    (continuous_subtype_val.sumElim continuous_subtype_val) (cf.sumElim cg) sp sq eq
  exact ⟨E,fun x ↦ e (.inl x),fun y ↦ e (.inr y)⟩

private theorem jordanCurves_aux_pointed {S : Set Sphere} (o : IsOpen S) (c : IsConnected S)
    (J : Sphere ≃ₜ Sphere) (pole : ∀ z ∈ closure S, J z ≠ OnePoint.infty)
    (f : ↥(frontier S) ≃ₜ ↥𝕊₁) (inf : OnePoint.infty ∈ S) :
    ∃ e : ↥(closure S) ≃ₜ ↥𝔻₁, (e ⟨OnePoint.infty,subset_closure inf⟩).val = 0 ∧
      ∀ z : frontier S, (e ⟨z.val,frontier_subset_closure z.property⟩).val = (f z).val := by
  obtain ⟨e,he⟩ := jordanCurves_aux_chart o c J pole f
  let i : closure S := ⟨OnePoint.infty,subset_closure inf⟩
  have lt : ‖(e i).val‖ < 1 := by
    have le : ‖(e i).val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (e i).property
    apply le.lt_of_ne
    intro eq
    obtain ⟨z,hz⟩ := f.surjective ⟨(e i).val,by rw [Metric.mem_sphere,dist_zero_right,eq]⟩
    have h := e.injective (Subtype.ext ((he z).trans (congrArg Subtype.val hz)))
    have zz : z.val = OnePoint.infty := congrArg Subtype.val h
    exact (o.frontier_eq.subset z.property).2 (zz.symm ▸ inf)
  obtain ⟨g,zero,fix⟩ := jordanCurves_aux_moveCenter (e i) lt
  refine ⟨e.trans g,zero,fun z ↦ ?_⟩
  rw [Homeomorph.trans_apply,fix _ (by rw [he]; simp)]
  exact he z

private theorem jordanCurves_aux_fixCircle (u : ↥𝕊₁) :
    jordanCurves_aux_inversion 0 u.val = ↑u.val := by
  have h : u.val ≠ 0 := dist_pos.mp ((Metric.mem_sphere.mp u.property).symm ▸ zero_lt_one)
  rw [show jordanCurves_aux_inversion 0 u.val = ↑(inversion 0 1 u.val) from ite_eq_right h,
    inversion_of_mem_sphere u.property]

private theorem jordanCurves_aux_caps :
    let J := jordanCurves_aux_inversion 0
    (∀ z : Sphere, z ∈ liftPlane 𝔻₁ ∨ J z ∈ liftPlane 𝔻₁) ∧
    ∀ z ∈ liftPlane 𝔻₁, J z ∈ liftPlane 𝔻₁ → z ∈ liftPlane 𝕊₁ := by
  intro J
  obtain ⟨d,eq⟩ := jordanCurves_aux_partition
  obtain ⟨op,_,cl,_⟩ := jordanCurves_aux_ball
  have sub := cl.subset.trans Set.Subset.rfl
  have inc : liftPlane 𝔹₁ ⊆ liftPlane 𝔻₁ := subset_closure.trans sub
  constructor
  · intro z
    by_cases h : z ∈ liftPlane 𝕊₁
    · exact .inl (Set.image_mono Metric.sphere_subset_closedBall h)
    exact (eq.subset h).imp (@inc _) (@inc _)
  have a : Disjoint (liftPlane 𝔻₁) (J ⁻¹' liftPlane 𝔹₁) := by
    rw [← cl]
    exact d.closure_left (op.preimage J.continuous)
  have b : Disjoint (liftPlane 𝔹₁) (J ⁻¹' liftPlane 𝔻₁) := by
    rw [← cl,J.preimage_closure]
    exact d.closure_right op
  intro z hz hj
  by_contra h
  exact (eq.subset h).elim (fun m ↦ Set.disjoint_left.mp b m hj) (Set.disjoint_left.mp a hz)

private theorem jordanCurves_aux_paste {S T C : Set Sphere}
    (cov : ∀ z, z ∈ S ∨ z ∈ T) (meet : S ∩ T = C)
    (cs : IsClosed S) (ct : IsClosed T) (f : ↥C ≃ₜ ↥𝕊₁)
    (E : S ≃ₜ ↥𝔻₁) (D : T ≃ₜ ↥𝔻₁)
    (he : ∀ z : C, ∀ h, (E ⟨z.val,h⟩).val = (f z).val)
    (hd : ∀ z : C, ∀ h, (D ⟨z.val,h⟩).val = (f z).val)
    (i : OnePoint.infty ∈ T) (hi : (D ⟨_,i⟩).val = 0) :
    ∃ H : Sphere ≃ₜ Sphere, H OnePoint.infty = OnePoint.infty ∧
      ∀ z : C, H z.val = ↑(f z).val := by
  let J := jordanCurves_aux_inversion 0
  let g (x : S) := ((E x).val : Sphere)
  let k (y : T) := J.symm ((D y).val : Sphere)
  have gi : Injective g := fun _ _ e ↦ E.injective (Subtype.ext (OnePoint.coe_injective e))
  have ki : Injective k := fun _ _ e ↦ D.injective (Subtype.ext
    (OnePoint.coe_injective (J.symm.injective e)))
  obtain ⟨all,joint⟩ := jordanCurves_aux_caps
  have onto (z) : z ∈ Set.range g ∨ z ∈ Set.range k := by
    rcases all z with ⟨u,hu,rfl⟩|⟨v,hv,eq⟩
    · obtain ⟨x,hx⟩ := E.surjective ⟨u,hu⟩
      exact .inl ⟨x,by simp [g,hx]⟩
    obtain ⟨y,hy⟩ := D.surjective ⟨v,hv⟩
    exact .inr ⟨y,by unfold k; rw [hy]; exact J.symm_apply_eq.mpr eq⟩
  have edge (x : S) (y : T) (e : x.val = y.val) : g x = k y := by
    let z : C := ⟨x.val,meet.subset ⟨x.property,e.symm ▸ y.property⟩⟩
    have eq : y = (⟨z.val,e.symm ▸ y.property⟩ : T) := Subtype.ext e.symm
    have ex : (E x).val = (f z).val := he z _
    unfold g k
    rw [eq,hd z,ex]
    exact (J.symm_apply_eq.mpr (jordanCurves_aux_fixCircle (f z)).symm).symm
  have same (x : S) (y : T) : x.val = y.val ↔ g x = k y := by
    refine ⟨edge x y,fun eq ↦ ?_⟩
    have jy : J (g x) = ↑(D y).val := (J.eq_symm_apply.mp eq)
    obtain ⟨w,hw,hg⟩ := joint (g x) ⟨_,(E x).property,rfl⟩ ⟨_,(D y).property,jy.symm⟩
    obtain ⟨z,hz⟩ := f.surjective ⟨w,hw⟩
    have zz := meet.symm.subset z.property
    let x' : S := ⟨_,zz.1⟩
    let y' : T := ⟨_,zz.2⟩
    have gx : g x' = g x := by
      unfold g
      rw [show (E x').val = _ from he z _,hz]
      exact hg
    have ey := ki ((edge x' y' rfl).symm.trans (gx.trans eq))
    exact (congrArg Subtype.val (gi gx)).symm.trans (congrArg Subtype.val ey)
  obtain ⟨H,l,r⟩ := jordanCurves_aux_glue cs ct cov g k
    (OnePoint.continuous_coe.comp (continuous_subtype_val.comp E.continuous))
    (J.symm.continuous.comp (OnePoint.continuous_coe.comp
      (continuous_subtype_val.comp D.continuous))) gi ki onto same
  refine ⟨H,?_,fun z ↦ ?_⟩
  · have eq : H OnePoint.infty = k ⟨_,i⟩ := r ⟨_,i⟩
    rw [eq]
    unfold k
    rw [hi]
    exact J.symm_apply_eq.mpr rfl
  have hz := (meet.symm.subset z.property).1
  exact (l ⟨_,hz⟩).trans (congrArg (fun w : ℂ ↦ (w : Sphere)) (he z hz))

/-- A homeomorphism fixing the point at infinity restricts to one of
the plane. -/
private theorem jordanCurves_aux_restrictPlane (H : Sphere ≃ₜ Sphere)
    (h : H OnePoint.infty = OnePoint.infty) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z : ℂ, (F z : Sphere) = H z := by
  let R := Set.range (fun z : ℂ ↦ (z : Sphere))
  let e : ℂ ≃ₜ R := OnePoint.isOpenEmbedding_coe.toIsEmbedding.toHomeomorph
  have eR : H '' R = R := by
    apply compl_injective
    rw [← H.image_compl,show Rᶜ = {OnePoint.infty} from OnePoint.compl_range_coe,
      Set.image_singleton,h]
  let G := (H.image R).trans (Homeomorph.setCongr eR)
  refine ⟨(e.trans G).trans e.symm,fun z ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (G (e z)))

/-- Thomassen, Theorem 3.1, for the unit circle as target. -/
private theorem jordanCurves_aux_Thomassen (K : Set ℂ)
    (f : ↥K ≃ₜ ↥(Metric.sphere (0 : ℂ) 1)) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ x : K, F x.val = (f x).val := by
  obtain ⟨U,V,ou,_,cu,_,dis,fu,_,_,r,_,_,outside⟩ := jordanCurves_aux_jordan f
  have compact : IsCompact (closure U) := by
    have sub : U ⊆ Metric.closedBall (0 : ℂ) r :=
      fun _ h ↦ Classical.byContradiction fun m ↦ Set.disjoint_left.mp dis h (outside m)
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal sub Metric.isClosed_closedBall)
  have dom : jordanCurves_aux_domain U :=
    ⟨ou,cu,compact,⟨(Homeomorph.setCongr fu).trans f⟩⟩
  let A := liftPlane U
  let B := (closure A)ᶜ
  obtain ⟨oa,ca,inf,fa,ob,cb,fb⟩ := jordanCurves_aux_outer dom
  rw [fu] at fa
  let i : ↥K ≃ₜ ↥(liftPlane K) := OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage K
  let g := i.symm.trans f
  obtain ⟨E,he⟩ := jordanCurves_aux_chart oa ca (Homeomorph.refl _)
    (fun z hz eq ↦ inf ((show z = OnePoint.infty from eq) ▸ hz)) ((Homeomorph.setCongr fa).trans g)
  -- Invert about a point of the bounded face to draw the other side
  -- in a bounded chart, preserving the marked point at infinity.
  obtain ⟨p,hp⟩ := cu.nonempty
  have pa : (p : Sphere) ∈ A := ⟨p,hp,rfl⟩
  have pole : ∀ z ∈ closure B, jordanCurves_aux_inversion p z ≠ OnePoint.infty := by
    intro z hz eq
    have e := (jordanCurves_aux_inversion p).injective
      (eq.trans (show jordanCurves_aux_inversion p p = OnePoint.infty from ite_eq_left rfl).symm)
    exact Set.disjoint_left.mp
      ((disjoint_compl_right.mono_left (show A ⊆ closure A from subset_closure)).closure_right oa)
      pa (e ▸ hz)
  have ib : OnePoint.infty ∈ B := inf
  obtain ⟨D,hi,hd⟩ := jordanCurves_aux_pointed ob cb _ pole
    ((Homeomorph.setCongr (fb.trans fa)).trans g) ib
  have cover (z : Sphere) : z ∈ closure A ∨ z ∈ closure B :=
    or_iff_not_imp_left.mpr fun h ↦ subset_closure (show z ∈ B from h)
  have meet : closure A ∩ closure B = liftPlane K := by
    have eq : closure A ∩ closure B = frontier B := by
      rw [ob.frontier_eq,Set.sdiff_eq,show Bᶜ = closure A from compl_compl _,Set.inter_comm]
    exact eq.trans (fb.trans fa)
  obtain ⟨H,hinf,hH⟩ := jordanCurves_aux_paste cover meet isClosed_closure isClosed_closure
    g E D (fun z _ ↦ he ⟨_,fa.symm.subset z.property⟩)
    (fun z _ ↦ hd ⟨_,(fb.trans fa).symm.subset z.property⟩) _ hi
  obtain ⟨F,hF⟩ := jordanCurves_aux_restrictPlane H hinf
  refine ⟨F,fun x ↦ OnePoint.coe_injective ?_⟩
  rw [hF]
  have eq := hH (i x)
  rw [show g (i x) = f x by simp [g]] at eq
  exact eq

/-- Move the pole off the curve, extend the boundary map in the plane,
then extend the planar homeomorphism over the point at infinity. -/
private theorem jordanCurves_aux_normalize {C : Set Sphere} (f : ↥C ≃ₜ ↥𝕊₁) :
    ∃ H : Sphere ≃ₜ Sphere, ∀ x : C, H x.val = ↑(f x).val := by
  have move : ∃ J : Sphere ≃ₜ Sphere, ∀ z ∈ C, J z ≠ OnePoint.infty := by
    by_cases inf : OnePoint.infty ∈ C
    · have gap : ∃ c : ℂ, (c : Sphere) ∉ C := by
        by_contra! all
        have eq : C = Set.univ := Set.eq_univ_of_forall (OnePoint.forall.mpr ⟨inf,all⟩)
        exact jordanCurves_aux_proper
          ((Homeomorph.Set.univ Sphere).symm.trans ((Homeomorph.setCongr eq.symm).trans f))
      obtain ⟨c,hc⟩ := gap
      refine ⟨jordanCurves_aux_inversion c,fun z hz he ↦ hc ?_⟩
      have eq := (jordanCurves_aux_inversion c).injective
        (he.trans (show jordanCurves_aux_inversion c c = OnePoint.infty from ite_eq_left rfl).symm)
      exact eq ▸ hz
    exact ⟨Homeomorph.refl _,fun z hz eq ↦ inf (eq ▸ hz)⟩
  obtain ⟨J,move⟩ := move
  let j := J.symm ∘ (fun z : ℂ ↦ (z : Sphere))
  have sub : C ⊆ Set.range j := by
    intro z hz
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp (move z hz)
    exact ⟨w,by simp [j,hw]⟩
  let e := (J.symm.isEmbedding.comp OnePoint.isOpenEmbedding_coe.toIsEmbedding).homeomorphOfSubsetRange sub
  obtain ⟨F,hF⟩ := jordanCurves_aux_Thomassen _ (e.trans f)
  refine ⟨J.trans F.onePointCongr,fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective x
  change F.onePointCongr (J (J.symm (z.val : Sphere))) = _
  rw [J.apply_symm_apply]
  exact congrArg (fun t : ℂ ↦ (t : Sphere)) (hF z)

private theorem jordanCurves_aux_preimage {C : Set Sphere} {f : ↥C ≃ₜ ↥𝕊₁}
    {H : Sphere ≃ₜ Sphere} (h : ∀ x : C, H x.val = ↑(f x).val) :
    C = H ⁻¹' liftPlane 𝕊₁ := by
  ext z
  constructor
  · intro hz
    exact ⟨_,(f ⟨z,hz⟩).property,(h ⟨z,hz⟩).symm⟩
  rintro ⟨u,hu,eq⟩
  obtain ⟨x,hx⟩ := f.surjective ⟨u,hu⟩
  have e := h x
  rw [hx] at e
  exact (H.injective (e.trans eq)) ▸ x.property

/-- Invert the exterior into the interior. Unit inversion fixes the circle
pointwise, so both restrictions realize the prescribed boundary values. -/
private theorem jordanCurves_aux_sides {C : Set Sphere} (f : ↥C ≃ₜ ↥𝕊₁) :
    (components Cᶜ).ncard = 2 ∧ ∀ S ∈ components Cᶜ,
      frontier S = C ∧ ∃ g : ↥(closure S) ≃ₜ ↥𝔻₁,
        ∀ x : C, ∃ hx : x.val ∈ closure S, (g ⟨x.val,hx⟩).val = (f x).val := by
  obtain ⟨H,hH⟩ := jordanCurves_aux_normalize f
  let J := jordanCurves_aux_inversion 0
  let K := H.trans J
  have hK (x : C) : K x.val = ↑(f x).val := by
    change J (H x.val) = _
    rw [hH]
    have h0 : (f x).val ≠ 0 := by
      have hz := Metric.mem_sphere.mp (f x).property
      exact dist_pos.mp (hz.symm ▸ zero_lt_one)
    rw [show J (f x).val = ↑(inversion 0 1 (f x).val) from ite_eq_right h0,
      inversion_of_mem_sphere (f x).property]
  obtain ⟨op,con,cl,fr⟩ := jordanCurves_aux_ball
  obtain ⟨dis,cov⟩ := jordanCurves_aux_partition
  have cover : Cᶜ = H ⁻¹' liftPlane 𝔹₁ ∪ K ⁻¹' liftPlane 𝔹₁ := by
    have eq := congrArg (fun T : Set Sphere ↦ H ⁻¹' T) cov
    rw [jordanCurves_aux_preimage hH]
    exact eq
  obtain ⟨ne,part⟩ := jordanCurves_aux_components (op.preimage H.continuous)
    (op.preimage K.continuous) (H.isConnected_preimage.mpr con) (K.isConnected_preimage.mpr con)
    (dis.preimage H) cover
  refine ⟨by rw [part,Set.ncard_pair ne],fun S hs ↦ ?_⟩
  have use : ∃ L : Sphere ≃ₜ Sphere, (∀ x : C, L x.val = ↑(f x).val) ∧
      S = L ⁻¹' liftPlane 𝔹₁ := by
    rw [part,Set.mem_insert_iff,Set.mem_singleton_iff] at hs
    exact hs.elim (fun h ↦ ⟨H,hH,h⟩) (fun h ↦ ⟨K,hK,h⟩)
  obtain ⟨L,hL,rfl⟩ := use
  have boundary : frontier (L ⁻¹' liftPlane 𝔹₁) = C := by
    rw [← L.preimage_frontier,fr]
    exact (jordanCurves_aux_preimage hL).symm
  have eq : closure (L ⁻¹' liftPlane 𝔹₁) = L ⁻¹' liftPlane 𝔻₁ := by
    rw [← L.preimage_closure,cl]
  let inc := OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage 𝔻₁
  refine ⟨boundary,(L.sets eq).trans inc.symm,fun x ↦ ?_⟩
  have mem := frontier_subset_closure (boundary.symm.subset x.property)
  let z := L.sets eq ⟨x.val,mem⟩
  refine ⟨mem,OnePoint.coe_injective ?_⟩
  exact (congrArg Subtype.val (inc.apply_symm_apply z)).trans (hL x)

end

/-- Lemma 8.11(1). A simple closed curve has two sides with that boundary.
Each side's closure extends any given boundary homeomorphism to the closed unit disk. -/
theorem jordanCurves :
    ∀ C, Curve C → (components Cᶜ).ncard = 2 ∧
      ∀ S ∈ components Cᶜ, frontier S = C ∧
        ∀ f : ↥C ≃ₜ ↥(Metric.sphere (0 : ℂ) 1),
        ∃ g : ↥(closure S) ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1),
          ∀ x : C, ∃ hx : x.val ∈ closure S, (g ⟨x.val,hx⟩).val = (f x).val := by
  rintro C ⟨f⟩
  obtain ⟨size,h⟩ := jordanCurves_aux_sides f
  exact ⟨size,fun S hs ↦ ⟨(h S hs).1,fun g ↦ ((jordanCurves_aux_sides g).2 S hs).2⟩⟩

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- One left-to-right pass with cell 23 as the zero-based index.
Register r holds the length, including in the empty case. -/
def ruralDivisions_aux_forEach (r : ℕ) (f : ruralDivisions_aux_fragment) :=
  seq (ruralDivisions_aux_assign (lit 23) (lit 0))
    (ruralDivisions_aux_whileLT 23 r (seq f (ruralDivisions_aux_incr 23)))

def ruralDivisions_aux_forCost (r n d : ℕ) :=
  (ruralDivisions_aux_assign (lit 23) (lit 0)).length +
    ruralDivisions_aux_selectTime (peek (lit 23)) (peek (lit r))
      (n*(d+(ruralDivisions_aux_incr 23).length+1))

theorem ruralDivisions_aux_effect.forEach {B r k d : ℕ}
    {f : ruralDivisions_aux_fragment} {m : ℕ → ℕ}
    (I : ℕ → (ℕ → ℕ) → Prop) (lo : 38 ≤ B) (reg : r < 7 ∨ 24 ≤ r ∧ r ≤ 38)
    (le : k ≤ B) (start : I 0 m)
    (facts : ∀ {j v}, I j v → v 2 = 1 ∧ v r = k)
    (index : ∀ {j v}, I j v → ∀ x, I j (update v 23 x))
    (step : ∀ (a : Fin k) v, I a.val v → v 23 = a.val →
      ∃ w, ruralDivisions_aux_effect f B v d w ∧ w 23 = a.val ∧ I (a.val+1) w) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_forEach r f) B m
      (ruralDivisions_aux_forCost r k d) n ∧ I k n := by
  let J (j : ℕ) (v : ℕ → ℕ) := I j v ∧ v 23 = j
  have init := ruralDivisions_aux_effect.assign (facts start).1
    (.lit (by decide) (show 23 ≤ B by omega)) (.lit (by decide) (Nat.zero_le _))
  have zero : J 0 (update m 23 0) := ⟨index start 0,Function.update_self ..⟩
  have body (j) (hj : j < k) v (h : J j v) :
      ∃ w, ruralDivisions_aux_effect (f.seq (ruralDivisions_aux_incr 23)) B v
        (d+(ruralDivisions_aux_incr 23).length) w ∧ J (j+1) w := by
    obtain ⟨w,run,pos,next⟩ := step ⟨j,hj⟩ v h.1 h.2
    have inc := ruralDivisions_aux_effect.incr (a := 23) (B := B) (facts next).1
      (by decide) (by omega) pos (hj.trans_le le)
    exact ⟨_,run.seq inc,index next _,Function.update_self ..⟩
  obtain ⟨n,run,done,_⟩ := ruralDivisions_aux_effect.whileLT (x := 23) (y := r)
    (by decide) (by omega) (by omega) (by omega) (facts zero.1).1 k zero
    (fun _ _ _ h ↦ by rw [h.2,(facts h.1).2]) body
  exact ⟨n,init.seq run,done⟩

theorem ruralDivisions_aux_forBound {k d r n : ℕ} (le : k ≤ n) (pos : 0 < n) :
    ruralDivisions_aux_forCost r k d ≤ ruralDivisions_aux_forCost r 1 d * n := by
  unfold ruralDivisions_aux_forCost ruralDivisions_aux_selectTime
  generalize (ruralDivisions_aux_assign (lit 23) (lit 0)).length = a
  generalize ((peek (lit 23)).emit 7).length = b
  generalize ((peek (lit r)).emit 8).length = c
  generalize d + (ruralDivisions_aux_incr 23).length + 1 = e
  rw [one_mul]
  nlinarith [Nat.mul_le_mul_right e le, Nat.le_mul_of_pos_right (a+(b+(c+3))) pos]

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- During the output scans, 23 is the index, 28 the next free position
and 29 the number of selected entries. -/
def ruralDivisions_aux_protected (a : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, j < a → j ≠ 23 → j ≠ 28 → j ≠ 29 → n j = m j

structure ruralDivisions_aux_written (a : ℕ) (m n : ℕ → ℕ) (l : List ℕ) : Prop where
  keep : ruralDivisions_aux_protected a m n
  cursor : n 28 = a+l.length
  cells : ∀ j : Fin l.length, n (a+j.val) = l.get j

def ruralDivisions_aux_emitWord (e : ruralDivisions_aux_expr) :=
  seq (ruralDivisions_aux_assign (peek (lit 28)) e) (ruralDivisions_aux_incr 28)

variable {a b B j x : ℕ} {m n v : ℕ → ℕ} {l r : List ℕ}

theorem ruralDivisions_aux_protected.refl : ruralDivisions_aux_protected a m m :=
  fun _ _ _ _ _ ↦ rfl

theorem ruralDivisions_aux_protected.write (h : ruralDivisions_aux_protected a m n)
    (hj : j = 23 ∨ j = 28 ∨ j = 29 ∨ a ≤ j) (x : ℕ) :
    ruralDivisions_aux_protected a m (update n j x) := by
  intro k hk l r t
  rw [Function.update_of_ne (by omega),h k hk l r t]

theorem ruralDivisions_aux_protected.trans (h : ruralDivisions_aux_protected a m n)
    (g : ruralDivisions_aux_protected b n v) (le : a ≤ b) :
    ruralDivisions_aux_protected a m v :=
  fun j hj l r t ↦ (g j (hj.trans_le le) l r t).trans (h j hj l r t)

theorem ruralDivisions_aux_written.index (h : ruralDivisions_aux_written a m n l)
    (lo : 38 < a) (x : ℕ) : ruralDivisions_aux_written a m (update n 23 x) l :=
  ⟨h.keep.write (.inl rfl) _,by simp [h.cursor],
    fun j ↦ (Function.update_of_ne (by omega) _ _).trans (h.cells j)⟩

theorem ruralDivisions_aux_written.append (h : ruralDivisions_aux_written a m n l)
    (g : ruralDivisions_aux_written (a+l.length) n v r) (lo : 38 < a) :
    ruralDivisions_aux_written a m v (l++r) := by
  refine ⟨h.keep.trans g.keep (by omega),by rw [g.cursor,List.length_append,Nat.add_assoc],?_⟩
  intro j
  have hj : j.val < l.length+r.length := j.isLt.trans_eq List.length_append
  rw [List.get_eq_getElem]
  by_cases lt : j.val < l.length
  · rw [List.getElem_append_left lt,g.keep _ (by omega) (by omega) (by omega) (by omega)]
    exact h.cells ⟨_,lt⟩
  rw [List.getElem_append_right (by omega),show a+j.val = a+l.length+(j.val-l.length) by omega]
  exact g.cells ⟨_,by omega⟩

theorem ruralDivisions_aux_effect.emit {e : ruralDivisions_aux_expr}
    (one : m 2 = 1) (lo : 38 < a) (pos : m 28 = a) (le : a+1 ≤ B)
    (read : ruralDivisions_aux_expr.read B m 8 e x) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_emitWord e) B m
      (ruralDivisions_aux_emitWord e).length n ∧ ruralDivisions_aux_written a m n [x] ∧
      n 23 = m 23 ∧ n 29 = m 29 := by
  let v := update m a x
  have store := ruralDivisions_aux_effect.assign one
    (.peek (.lit (by decide) (by omega)) (by decide) pos) read
  have inc := ruralDivisions_aux_effect.incr (a := 28)
    (show v 2 = 1 by simp [v,show 2 ≠ a by omega,one]) (by decide) (by omega)
    (show v 28 = a by simp [v,show 28 ≠ a by omega,pos]) le
  have fixed : ruralDivisions_aux_protected a m v :=
    ruralDivisions_aux_protected.refl.write (.inr (.inr (.inr le_rfl))) _
  refine ⟨_,store.seq inc,⟨fixed.write (.inr (.inl rfl)) _,Function.update_self ..,?_⟩,
    by simp [v,show 23 ≠ a by omega],by simp [v,show 29 ≠ a by omega]⟩
  intro j
  have z : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [z,Nat.add_zero,Function.update_of_ne (by omega)]
  have eq : j = ⟨0,by simp⟩ := Fin.ext z
  rw [eq]
  exact Function.update_self ..

end

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- For a path traced from the source toward the sink the two lists
use the same successor pointers. Each entry occupies three cells:
successor, edge to that successor, and distance marker. -/
private def linkAddr (r : ℕ) :=
  ruralDivisions_aux_expr.bin .add (peek (lit r)) (.bin .mul (lit 3) (peek (lit 29)))

private def linkItem (r : ℕ) (edges : Bool) :=
  if edges then peek (.bin .add (linkAddr r) (lit 1)) else peek (lit 29)

private def followLink (r : ℕ) (edges : Bool) :=
  seq (seq (ruralDivisions_aux_emitWord (lit 2)) (ruralDivisions_aux_emitWord (linkItem r edges)))
    (ruralDivisions_aux_assign (lit 29) (peek (linkAddr r)))

private def linkHeader (r s : ℕ) :=
  seq (seq (ruralDivisions_aux_emitWord (lit 4)) (ruralDivisions_aux_emitWord (peek (lit s))))
    (ruralDivisions_aux_assign (lit 29) (peek (lit (r+1))))

private def traceList (r s : ℕ) (edges : Bool) :=
  seq (linkHeader r s) (ruralDivisions_aux_forEach s (followLink r edges))

private def traceCost (r s : ℕ) (edges : Bool) (k : ℕ) :=
  (linkHeader r s).length + ruralDivisions_aux_forCost s k (followLink r edges).length

private def traceWords {k : ℕ} (v : Fin k → ℕ) (j : ℕ) :=
  [4,k] ++ ((List.finRange k).take j).flatMap (fun x ↦ [2,v x])

variable {a B p k j r s : ℕ} {m n : ℕ → ℕ} {v : Fin k → ℕ} {edges : Bool}

private theorem traceWords.next (i : Fin k) :
    traceWords v (i.val+1) = traceWords v i.val ++ [2,v i] := by
  unfold traceWords
  rw [List.take_succ_eq_append_getElem (by simp)]
  simp

private theorem traceWords.size (v : Fin k → ℕ) (le : j ≤ k) :
    (traceWords v j).length = 2+2*j := by
  induction j with
  | zero => simp [traceWords]
  | succ j ih =>
    let i : Fin k := ⟨j,le⟩
    have step := traceWords.next (v := v) i
    change traceWords v (j+1) = traceWords v j ++ [2,v i] at step
    rw [step,List.length_append,ih (by omega)]
    simp
    <;> omega

private theorem traceWords.layout (v : Fin k → ℕ) :
    GraphRAM.Layout (.vec k fun j ↦ .idx (v j)) (traceWords v k) := by
  have map : (List.finRange k).map (fun j ↦ [2,v j]) = List.ofFn (fun j ↦ [2,v j]) := by
    apply List.ext_getElem <;> simp
  rw [traceWords,List.take_of_length_le (by simp),List.flatMap_def,map]
  exact .vec (a := fun j ↦ [2,v j]) (fun _ ↦ .idx _)

private theorem traceCost.bound {u : ℕ} (le : k ≤ u) :
    traceCost r s edges k ≤ traceCost r s edges 1 * (u+1) := by
  rw [traceCost,traceCost,Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (ruralDivisions_aux_forBound (le.trans (Nat.le_succ _)) (by omega))

private theorem linkHeader.run (lo : 38 < a) (room : a+2 ≤ B)
    (unit : m 2 = 1) (pos : m 28 = a)
    (hr : 30 ≤ r ∧ r ≤ 34) (hs : 30 ≤ s ∧ s ≤ 37)
    (len : m s = k) :
    ∃ n, ruralDivisions_aux_effect (linkHeader r s) B m (linkHeader r s).length n ∧
      ruralDivisions_aux_written a m n [4,k] ∧ n 29 = m (r+1) := by
  obtain ⟨w,l,left,_,_⟩ := ruralDivisions_aux_effect.emit (B := B) unit lo pos (by omega)
    (.lit (by decide) (show 4 ≤ B by omega))
  have one := (left.keep 2 (by omega) (by decide) (by decide) (by decide)).trans unit
  have size := (left.keep s (by omega) (by omega) (by omega) (by omega)).trans len
  have endL : w 28 = a+1 := left.cursor
  obtain ⟨y,g,right,_,_⟩ := ruralDivisions_aux_effect.emit (B := B) one (by omega) endL
    (by omega) (.peek (.lit (by decide) (by omega)) (by omega) size)
  have out : ruralDivisions_aux_written a m y [4,k] := left.append right lo
  have start := ruralDivisions_aux_effect.assign (B := B)
    ((out.keep 2 (by omega) (by decide) (by decide) (by decide)).trans unit)
    (.lit (by decide) (show 29 ≤ B by omega))
    (.peek (.lit (by decide) (by omega)) (by omega)
      (out.keep (r+1) (by omega) (by omega) (by omega) (by omega)))
  exact ⟨_,(l.seq g).seq start,⟨out.keep.write (.inr (.inr (.inl rfl))) _,by simp [out.cursor],
    fun j ↦ (Function.update_of_ne (by omega) _ _).trans (out.cells j)⟩,Function.update_self ..⟩

private theorem linkAddr.read {x : ℕ} (lo : 38 < p) (room : p+3*x+1 < a) (cap : a ≤ B)
    (hr : 30 ≤ r ∧ r ≤ 34) (base : m r = p) (pos : m 29 = x) :
    ruralDivisions_aux_expr.read B m 8 (linkAddr r) (p+3*x) :=
  .plus (.peek (.lit (by decide) (by omega)) (by omega) base)
    (.times (.lit (by decide) (by omega)) (.peek (.lit (by decide) (by omega))
      (by decide) pos) (by omega)) (by omega)

private theorem followLink.run {x y z : ℕ} (lo : 38 < p) (room : p+3*x+1 < a) (cap : a+2 ≤ B)
    (hr : 30 ≤ r ∧ r ≤ 34) (one : m 2 = 1) (pos : m 28 = a) (base : m r = p)
    (current : m 29 = x) (val : (if edges then m (p+3*x+1) else x) = z)
    (next : m (p+3*x) = y) :
    ∃ n, ruralDivisions_aux_effect (followLink r edges) B m (followLink r edges).length n ∧
      ruralDivisions_aux_written a m n [2,z] ∧ n 23 = m 23 ∧ n 29 = y := by
  obtain ⟨w,l,left,idx,cur⟩ := ruralDivisions_aux_effect.emit (B := B) one (by omega) pos
    (by omega) (.lit (by decide) (show 2 ≤ B by omega))
  have unit := (left.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one
  have addr := linkAddr.read (B := B) lo room (by omega) hr
    ((left.keep r (by omega) (by omega) (by omega) (by omega)).trans base) (cur.trans current)
  have item : ruralDivisions_aux_expr.read B w 8 (linkItem r edges) z := by
    rw [← val]
    cases edges
    · exact .peek (.lit (by decide) (by omega)) (by decide) (cur.trans current)
    exact .peek (.plus addr (.lit (by decide) (by omega)) (by omega)) (by omega)
      (left.keep _ room (by omega) (by omega) (by omega))
  have endL : w 28 = a+1 := left.cursor
  obtain ⟨t,g,right,jq,jt⟩ := ruralDivisions_aux_effect.emit (B := B) unit (by omega) endL
    (by omega) item
  have out : ruralDivisions_aux_written a m t [2,z] := left.append right (by omega)
  have step := ruralDivisions_aux_effect.assign (B := B)
    ((out.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one)
    (.lit (by decide) (show 29 ≤ B by omega))
    (.peek (linkAddr.read lo room (by omega) hr
      ((out.keep r (by omega) (by omega) (by omega) (by omega)).trans base)
      (jt.trans (cur.trans current))) (by omega)
      ((out.keep (p+3*x) (by omega) (by omega) (by omega) (by omega)).trans next))
  exact ⟨_,(l.seq g).seq step,⟨out.keep.write (.inr (.inr (.inl rfl))) _,by simp [out.cursor],
    fun j ↦ (Function.update_of_ne (by omega) _ _).trans (out.cells j)⟩,
    by simp [jq,idx],Function.update_self ..⟩

private theorem traceList.run (x : ℕ → ℕ)
    (lo : 38 < a) (room : a+(2+2*k) ≤ B) (one : m 2 = 1) (pos : m 28 = a)
    (hr : 30 ≤ r ∧ r ≤ 34) (hs : 30 ≤ s ∧ s ≤ 37)
    (len : m s = k) (low : 38 < p) (base : m r = p) (first : m (r+1) = x 0)
    (links : ∀ j : Fin k, p+3*x j.val+1 < a ∧
      (if edges then m (p+3*x j.val+1) else x j.val) = v j ∧
        m (p+3*x j.val) = x (j.val+1)) :
    ∃ n, ruralDivisions_aux_effect (traceList r s edges) B m (traceCost r s edges k) n ∧
      ruralDivisions_aux_written a m n (traceWords v k) := by
  let I (j : ℕ) (w : ℕ → ℕ) :=
    ruralDivisions_aux_written a m w (traceWords v j) ∧ w 29 = x j
  obtain ⟨w,head,out,src⟩ := linkHeader.run (B := B) lo (by omega) one pos hr hs len
  have start : I 0 w := ⟨by simpa [traceWords] using out,src.trans first⟩
  have facts {j w} (h : I j w) : w 2 = 1 ∧ w s = k :=
    ⟨(h.1.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one,
      (h.1.keep s (by omega) (by omega) (by omega) (by omega)).trans len⟩
  have index {j w} (h : I j w) (t : ℕ) : I j (update w 23 t) :=
    ⟨h.1.index lo t,by simp [h.2]⟩
  have step (j : Fin k) z (h : I j.val z) (idx : z 23 = j.val) :
      ∃ w, ruralDivisions_aux_effect (followLink r edges) B z (followLink r edges).length w ∧
        w 23 = j.val ∧ I (j.val+1) w := by
    obtain ⟨addr,value,next⟩ := links j
    have size := traceWords.size v (le_of_lt j.isLt)
    have item : (if edges then z (p+3*x j.val+1) else x j.val) = v j := by
      rw [h.1.keep _ addr (by omega) (by omega) (by omega),value]
    obtain ⟨y,run,new,ix,cur⟩ := followLink.run (B := B) low (by omega)
      (show a+(traceWords v j.val).length+2 ≤ B by omega) hr (facts h).1 h.1.cursor
      ((h.1.keep r (by omega) (by omega) (by omega) (by omega)).trans base)
      h.2 item ((h.1.keep (p+3*x j.val) (by omega) (by omega) (by omega) (by omega)).trans next)
    exact ⟨_,run,ix.trans idx,by rw [traceWords.next]; exact h.1.append new lo,cur⟩
  obtain ⟨n,run,done⟩ := ruralDivisions_aux_effect.forEach I (by omega)
    (r := s) (by omega) (by omega) start facts index step
  exact ⟨n,head.seq run,done.1⟩

variable {i : ruralDivisions_aux_instance} {P Q : Path i.graph}

/-- The source, the two lengths and a pointer to the successor table.
The successor of the sink is immaterial: neither list includes a step out of it. -/
structure route (a r : ℕ) (m : ℕ → ℕ) (P : Path i.graph) : Prop where
  low : 38 < m r
  high : m r + 3*i.u ≤ a
  src : m (r+1) = (P.v 0).val
  vertices : m (r+2) = P.len+1
  edges : m (r+3) = P.len
  links : ∀ j : Fin P.len, m (m r+3*(P.v j.castSucc).val) = (P.v j.succ).val ∧
    m (m r+3*(P.v j.castSucc).val+1) = (P.e j).val

private theorem route.keep {b : ℕ} (h : route a r m P)
    (hr : 30 ≤ r ∧ r ≤ 34) (lo : 38 < a) (le : a ≤ b)
    (g : ruralDivisions_aux_protected a m n) : route b r n P := by
  have base := g r (by omega) (by omega) (by omega) (by omega)
  refine ⟨by rw [base]; exact h.low,by rw [base]; exact h.high.trans le,
    (g _ (by omega) (by omega) (by omega) (by omega)).trans h.src,
    (g _ (by omega) (by omega) (by omega) (by omega)).trans h.vertices,
    (g _ (by omega) (by omega) (by omega) (by omega)).trans h.edges,?_⟩
  intro j
  have := h.high
  have := h.low
  have := (P.v j.castSucc).isLt
  rw [base,g (m r+3*(P.v j.castSucc).val) (by omega) (by omega) (by omega) (by omega),
    g (m r+3*(P.v j.castSucc).val+1) (by omega) (by omega) (by omega) (by omega)]
  exact h.links j

private def routeWords (P : Path i.graph) :=
  [3] ++ traceWords (fun j ↦ (P.v j).val) (P.len+1) ++ traceWords (fun j ↦ (P.e j).val) P.len

private theorem routeWords.layout (P : Path i.graph) :
    GraphRAM.Layout (ruralDivisions_aux_pathCode P) (routeWords P) :=
  .pair (traceWords.layout _) (traceWords.layout _)

private theorem routeWords.size (P : Path i.graph) : (routeWords P).length = 7+4*P.len := by
  rw [routeWords,List.length_append,List.length_append,traceWords.size _ le_rfl,
    traceWords.size _ le_rfl]
  simp
  <;> omega

private def traceRoute (r : ℕ) :=
  seq (seq (ruralDivisions_aux_emitWord (lit 3)) (traceList r (r+2) false)) (traceList r (r+3) true)

private def routeTime (r : ℕ) :=
  (ruralDivisions_aux_emitWord (lit 3)).length + traceCost r (r+2) false 1 + traceCost r (r+3) true 1

private theorem route.walk (h : route a r m P) (hr : 30 ≤ r ∧ r ≤ 34)
    (lo : 38 < a) (room : a+(7+4*P.len) ≤ B) (one : m 2 = 1) (pos : m 28 = a) :
    ∃ n, ruralDivisions_aux_effect (traceRoute r) B m (routeTime r * (i.u+1)) n ∧
      ruralDivisions_aux_written a m n (routeWords P) := by
  let x (j : ℕ) := if t : j ≤ P.len then (P.v ⟨j,Nat.lt_succ_of_le t⟩).val
    else m (m r+3*(P.v (Fin.last _)).val)
  have eq (j : Fin (P.len+1)) : x j.val = (P.v j).val := by
    simp [x,show j.val ≤ P.len by omega]
  obtain ⟨w,tag,header,_,_⟩ := ruralDivisions_aux_effect.emit (B := B) one lo pos (by omega)
    (.lit (by decide) (show 3 ≤ B by omega))
  have hw := h.keep hr lo (show a ≤ a+1 by omega) header.keep
  have wr := header.keep r (by omega) (by omega) (by omega) (by omega)
  have verts (j : Fin (P.len+1)) : w r+3*x j.val+1 < a+1 ∧
      (if false then w (w r+3*x j.val+1) else x j.val) = (P.v j).val ∧
      w (w r+3*x j.val) = x (j.val+1) := by
    rw [eq]
    have := h.high
    have := h.low
    have := (P.v j).isLt
    refine ⟨by omega,rfl,?_⟩
    by_cases step : j.val < P.len
    · let t : Fin P.len := ⟨_,step⟩
      exact (hw.links t).1.trans (eq t.succ).symm
    have last : j = Fin.last _ := Fin.ext (by simp; omega)
    rw [wr,header.keep (m r+3*(P.v j).val) (by omega) (by omega) (by omega) (by omega),
      last]
    simp [x]
  obtain ⟨z,vs,wv⟩ := traceList.run (B := B) (edges := false) (v := fun j ↦ (P.v j).val)
    x (show 38 < a+1 by omega) (by omega)
    ((header.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one)
    header.cursor hr (by omega) hw.vertices hw.low rfl (hw.src.trans (eq 0).symm) verts
  have pref := header.append wv lo
  let b := a+([3] ++ traceWords (fun j ↦ (P.v j).val) (P.len+1)).length
  have sz : b = a+(1+(2+2*(P.len+1))) := by
    unfold b
    rw [List.length_append,traceWords.size _ le_rfl]
    rfl
  have hz := h.keep hr lo (show a ≤ b by omega) pref.keep
  have links (j : Fin P.len) : z r+3*x j.val+1 < b ∧
      (if true then z (z r+3*x j.val+1) else x j.val) = (P.e j).val ∧
      z (z r+3*x j.val) = x (j.val+1) := by
    rw [show x j.val = (P.v j.castSucc).val from eq j.castSucc]
    have := hz.high
    have := (P.v j.castSucc).isLt
    exact ⟨by omega,(hz.links j).2,(hz.links j).1.trans (eq j.succ).symm⟩
  obtain ⟨n,es,we⟩ := traceList.run (B := B) (edges := true) (v := fun j ↦ (P.e j).val)
    x (show 38 < b by omega) (by omega)
    ((pref.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one)
    pref.cursor hr (by omega) hz.edges hz.low rfl (hz.src.trans (eq 0).symm) links
  refine ⟨n,((tag.seq vs).seq es).mono ?_,pref.append we lo⟩
  have le : P.len+1 ≤ i.u := by simpa using Fintype.card_le_of_injective P.v P.v.injective
  rw [routeTime,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (traceCost.bound le)) (traceCost.bound (by omega))

private def writePair :=
  seq (seq (seq (ruralDivisions_aux_emitWord (lit 3)) (traceRoute 30)) (traceRoute 34))
    ruralDivisions_aux_ship

private def pairTime :=
  (ruralDivisions_aux_emitWord (lit 3)).length + routeTime 30 + routeTime 34 + (5*15+13)

private theorem writePair.run (lo : 38 < a) (sep : 15+8*i.u < a) (room : a+(15+8*i.u) ≤ B)
    (bound : ∀ j, m j ≤ B) (one : m 2 = 1) (start : m 27 = a) (pos : m 28 = a)
    (first : route a 30 m P) (second : route a 34 m Q)
    (hp : P.between (i.corners 0) (i.corners 2)) (hq : Q.between (i.corners 1) (i.corners 3))
    (dis : Disjoint (Set.range P.v) (Set.range Q.v)) :
    ∃ n, ruralDivisions_aux_runs writePair B m (pairTime*(i.u+1)) n ∧ i.pathResult true n := by
  have lp : P.len+1 ≤ i.u := by simpa using Fintype.card_le_of_injective P.v P.v.injective
  have lq : Q.len+1 ≤ i.u := by simpa using Fintype.card_le_of_injective Q.v Q.v.injective
  obtain ⟨w,tag,header,_,_⟩ := ruralDivisions_aux_effect.emit (B := B) one lo pos (by omega)
    (.lit (by decide) (show 3 ≤ B by omega))
  have src := first.keep (by decide) lo (show a ≤ a+1 by omega) header.keep
  obtain ⟨y,left,wp⟩ := src.walk (B := B) (by decide) (by omega) (by omega)
    ((header.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one) header.cursor
  have pref := header.append wp lo
  let b := a+([3] ++ routeWords P).length
  have sb : b = a+(1+(7+4*P.len)) := by
    unfold b
    rw [List.length_append,routeWords.size]
    rfl
  have dst := second.keep (by decide) lo (show a ≤ b by omega) pref.keep
  obtain ⟨z,right,wq⟩ := dst.walk (B := B) (by decide) (by omega) (by omega)
    ((pref.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one) pref.cursor
  let l := [3] ++ routeWords P ++ routeWords Q
  have written : ruralDivisions_aux_written a m z l := pref.append wq lo
  have size : l.length = 15 + 4*P.len + 4*Q.len := by
    unfold l
    rw [List.length_append,List.length_append,routeWords.size,routeWords.size]
    simp
    <;> omega
  obtain ⟨v,run,safe,agree⟩ := ((tag.seq left).seq right) m bound (fun _ _ ↦ rfl)
  obtain ⟨n,ship,result⟩ := ruralDivisions_aux_shipRun (l := l) safe
    ((agree 2 (by decide)).symm.trans ((written.keep 2 (by omega) (by decide)
      (by decide) (by decide)).trans one))
    ((agree 27 (by decide)).symm.trans ((written.keep 27 (by omega) (by decide)
      (by decide) (by decide)).trans start))
    ((agree 28 (by decide)).symm.trans written.cursor) (by omega) (by omega)
    (fun j ↦ (agree _ (.inr (by omega))).symm.trans (written.cells j))
  refine ⟨n,(run.seq ship).mono ?_,_,l,?_,.pair (routeWords.layout P) (routeWords.layout Q),result⟩
  · rw [pairTime,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.le_mul_of_pos_right _ (by omega)) le_rfl) le_rfl) (by omega)
  have yes : ruralDivisions_aux_cross i.graph i.corners := ⟨P,Q,hp,hq,dis⟩
  rw [crossAnswer,if_pos ⟨rfl,yes⟩]
  exact ⟨P,Q,hp,hq,dis,rfl⟩

def routeResult (i : ruralDivisions_aux_instance) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m 2 = 1 ∧ ((m 38 = 0 ∧ ¬ruralDivisions_aux_cross i.graph i.corners) ∨
    (m 38 = 2 ∧ 38 < m 27 ∧ 15+8*i.u < m 27 ∧ m 27+(15+8*i.u) ≤ (i.u+i.m+2)^d ∧
     m 28 = m 27 ∧ ∃ P Q : Path i.graph,
       route (m 27) 30 m P ∧ route (m 27) 34 m Q ∧
       P.between (i.corners 0) (i.corners 2) ∧ Q.between (i.corners 1) (i.corners 3) ∧
       Disjoint (Set.range P.v) (Set.range Q.v)))

private def finishRoutes :=
  let no := seq (ruralDivisions_aux_fragment.atom (.one 0)) (.atom (.sub 1 2 2))
  seq (no.unlessLT 2 38) (writePair.unlessLT 38 2)

private theorem routeResult.run {d : ℕ} (h : i.routeResult d m)
    (room : (i.u+i.m+2)^d ≤ B) (bound : ∀ j, m j ≤ B) :
    ∃ n, ruralDivisions_aux_runs finishRoutes B m ((pairTime+4)*(i.u+1)) n ∧
      i.pathResult true n := by
  rcases h with ⟨unit,⟨flag,no⟩|⟨flag,lo,sep,le,pos,P,Q,first,second,hp,hq,dis⟩⟩
  · have cap : 1 ≤ B := unit ▸ bound 2
    have init := ruralDivisions_aux_runs.write (op := .one 0) (j := 0) bound cap (fun _ ↦ rfl)
    have clear := ruralDivisions_aux_runs.write (op := .sub 1 2 2) (j := 1)
      (ruralDivisions_aux_boundedWrite (j := 0) bound cap) (Nat.zero_le _)
      (fun _ ↦ by simp [GraphRAM.step])
    have negative := ruralDivisions_aux_runs.enter (x := 2) (y := 38) bound
      (by omega) (init.seq clear)
    have skip := ruralDivisions_aux_runs.skip (x := 38) (y := 2) (a := writePair)
      (negative.finalBound bound) (by simp [flag,unit])
    refine ⟨_,(negative.seq skip).mono ?_,_,_,?_,.bit false,by simp,?_⟩
    · rw [Nat.add_mul]; omega
    · simp [crossAnswer,no]
    intro j
    have zero : j = ⟨0,by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    rw [zero]
    exact Function.update_self ..
  obtain ⟨n,write,out⟩ := writePair.run lo sep (le.trans room) bound unit rfl pos first second hp hq dis
  refine ⟨n,((ruralDivisions_aux_runs.skip (x := 2) (y := 38) bound (by omega)).seq
    (.enter bound (by omega) write)).mono ?_,out⟩
  rw [Nat.add_mul]
  omega

theorem completeRoutes
    (program : ∃ d, ruralDivisions_aux_fromLabels (fun i ↦ i.routeResult d)) :
    ruralDivisions_aux_fromLabels (fun i ↦ i.pathResult true) := by
  obtain ⟨d,f,k,b,h⟩ := program
  refine ⟨f.seq finishRoutes,k+(pairTime+4),max b d,?_⟩
  intro i B room m bound state
  obtain ⟨w,run,res⟩ := h i B
    ((Nat.pow_le_pow_right (by omega) (le_max_left b d)).trans room) m bound state
  obtain ⟨n,write,out⟩ := res.run
    ((Nat.pow_le_pow_right (by omega) (le_max_right b d)).trans room) (run.finalBound bound)
  refine ⟨n,(run.seq write).mono ?_,out⟩
  rw [Nat.add_mul k (pairTime+4),Nat.add_mul (k*(i.u+1))]
  exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ (show 0 < i.m+i.u+1 by omega))

open Shared Shared.WallGraph Shared.Torso

/-- In reversing the third reduction of the undirected two-paths algorithm,
it suffices to suppress the retained vertices outside the prescribed side.
The subpaths on either side of a visit to a deleted component each contain
an attachment, and simplicity makes these attachments distinct. -/
private theorem traceInside {Z X : Set (Fin i.u)}
    (start : P.v 0 ∈ Z) (finish : P.v (Fin.last _) ∈ Z)
    (side : ∀ x ∈ Set.range P.v, x ∈ Z → x ∈ X) :
    Set.range P.v ⊆ ruralDivisions_aux_enlarge i.graph Z X := by
  rintro _ ⟨j,rfl⟩
  by_cases h : P.v j ∈ Z
  · exact .inl (side _ ⟨j,rfl⟩ h)
  obtain ⟨T,region,inside⟩ := ruralDivisions_aux_regionAt
    (show P.v j ∈ Set.univ \ Z from ⟨trivial,h⟩) i.graph.tail i.graph.head Set.univ
  have walk : Walk i.graph.tail i.graph.head Set.univ P.v :=
    ⟨P.v.injective,fun k ↦ ⟨P.e k,trivial,P.step k⟩⟩
  have hit (l r : Fin (P.len+1)) (ord : l ≤ r) (mid : j ∈ Set.Icc l r)
      (term : ∃ k ∈ Set.Icc l r, P.v k ∈ Z) :
      ∃ k ∈ Set.Icc l r, P.v k ∈ X ∩ fringe i.graph.tail i.graph.head Set.univ Z T := by
    by_contra miss
    have conn := traceWalk _ _ _ _ _ walk l r ord
    have sub : P.v '' Set.Icc l r ⊆ T := by
      apply conn.closed T ⟨j,mid,rfl⟩ inside
      rintro x _ xt _ ⟨k,hk,rfl⟩ link
      apply region.full _ xt _ ⟨trivial,?_⟩ link
      exact fun hz ↦ miss ⟨k,hk,side _ ⟨k,rfl⟩ hz,hz,x,xt,link⟩
    obtain ⟨k,hk,hz⟩ := term
    exact (region.inside (sub ⟨k,hk,rfl⟩)).2 hz
  obtain ⟨l,hl,left⟩ := hit 0 j (Fin.zero_le _) ⟨Fin.zero_le _,le_rfl⟩
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,start⟩
  obtain ⟨r,hr,right⟩ := hit j (Fin.last _) (Fin.le_last _) ⟨le_rfl,Fin.le_last _⟩
    ⟨_,⟨Fin.le_last _,le_rfl⟩,finish⟩
  refine .inr ⟨T,region,⟨_,left,_,right,?_⟩,inside⟩
  intro eq
  have lr := P.v.injective eq
  have lj : l = j := le_antisymm hl.2 (lr.symm ▸ hr.1)
  exact h (lj ▸ left.2.1)

theorem liftedApart {X Y : Set (Fin i.u)}
    (red : ruralDivisions_aux_reduced i.graph i.corners (i.coreAt i.u) X Y)
    (hp : P.between (i.corners 0) (i.corners 2)) (hq : Q.between (i.corners 1) (i.corners 3))
    (left : ∀ x ∈ Set.range P.v, x ∈ i.coreAt i.u → x ∈ X)
    (right : ∀ x ∈ Set.range Q.v, x ∈ i.coreAt i.u → x ∈ Y) :
    Disjoint (Set.range P.v) (Set.range Q.v) := by
  have keep (j) := (coreAt.properties i).1 (Set.mem_range_self j)
  have dis := (ruralDivisions_aux_shortcuts (coreAt.properties i).2.1 red).2.2.2.2.1
  exact dis.mono
    (traceInside (P := P) (hp.1.symm ▸ keep 0) (hp.2.symm ▸ keep 2) left)
    (traceInside (P := Q) (hq.1.symm ▸ keep 1) (hq.2.symm ▸ keep 3) right)

/-- A positive distance marker is one more than the length of a path
to the sink. Pointers of reached vertices are never overwritten. -/
def depth (m : ℕ → ℕ) (p : ℕ) (x : Fin i.u) := m (p+3*x.val+2)

structure recorded (p : ℕ) (m : ℕ → ℕ) (P : Path i.graph) : Prop where
  mark : ∀ j, depth (i := i) m p (P.v j) = P.len+1-j.val
  next : ∀ j : Fin P.len, m (p+3*(P.v j.castSucc).val) = (P.v j.succ).val ∧
    m (p+3*(P.v j.castSucc).val+1) = (P.e j).val

def forest (i : ruralDivisions_aux_instance) (p : ℕ)
    (A : Set (Fin i.u)) (t : Fin i.u) (m : ℕ → ℕ) : Prop :=
  ∀ x, 0 < depth (i := i) m p x →
    ∃ P : Path i.graph, P.between x t ∧ Set.range P.v ⊆ A ∧ recorded p m P

variable {x y t : Fin i.u} {e : Fin i.m} {A : Set (Fin i.u)}

private theorem recorded.pos (h : recorded p m P) (j) :
    0 < depth (i := i) m p (P.v j) := by rw [h.mark]; omega

theorem recorded.start (h : recorded p m P) (hp : P.between x t) :
    depth (i := i) m p x = P.len+1 := by rw [← hp.1,h.mark]; rfl

theorem forest.limit (h : i.forest p A t m) (x : Fin i.u) :
    depth (i := i) m p x ≤ i.u := by
  by_cases pos : 0 < depth (i := i) m p x
  · obtain ⟨P,hp,_,recP⟩ := h x pos
    rw [recP.start hp]
    simpa using Fintype.card_le_of_injective P.v P.v.injective
  omega

private theorem recorded.keep (h : recorded p m P)
    (same : ∀ x : Fin i.u, 0 < depth (i := i) m p x →
      ∀ j, p+3*x.val ≤ j → j < p+3*x.val+3 → n j = m j) :
    recorded p n P := by
  constructor
  · intro j
    unfold depth
    rw [same _ (h.pos j) _ (by omega) (by omega)]
    exact h.mark j
  intro j
  rw [same _ (h.pos j.castSucc) (p+3*(P.v j.castSucc).val) le_rfl (by omega),
    same _ (h.pos j.castSucc) (p+3*(P.v j.castSucc).val+1) (by omega) (by omega)]
  exact h.next j

theorem forest.keep (h : i.forest p A t m)
    (same : ∀ j, p ≤ j → j < p+3*i.u → n j = m j) : i.forest p A t n := by
  intro x hx
  unfold depth at hx
  rw [same _ (by omega) (by omega)] at hx
  obtain ⟨P,hp,sub,recP⟩ := h x hx
  exact ⟨P,hp,sub,recP.keep (fun _ _ j _ _ ↦ same j (by omega) (by omega))⟩

theorem forest.seed (ht : t ∈ A) (data : ∀ x : Fin i.u,
    depth (i := i) m p x = if x = t then 1 else 0) : i.forest p A t m := by
  intro x hx
  rw [data] at hx
  have eq : x = t := by by_contra h; simp [h] at hx
  subst x
  let v : Fin 1 ↪ Fin i.u := ⟨fun _ ↦ t,fun _ _ _ ↦ Subsingleton.elim ..⟩
  let P : Path i.graph := ⟨0,v,⟨Fin.elim0,fun x ↦ Fin.elim0 x⟩,fun x ↦ Fin.elim0 x⟩
  refine ⟨P,⟨rfl,rfl⟩,?_,⟨?_,fun j ↦ Fin.elim0 j⟩⟩
  · rintro _ ⟨_,rfl⟩; exact ht
  intro j
  have zero : j = 0 := Subsingleton.elim (α := Fin 1) j _
  rw [zero]
  change depth (i := i) m p t = 1
  simp [data]

theorem forest.extend (h : i.forest p A t m) (allowed : x ∈ A)
    (new : depth (i := i) m p x = 0) (old : 0 < depth (i := i) m p y)
    (edge : i.graph.joins e x y)
    (outside : ∀ j, j < p+3*x.val ∨ p+3*x.val+3 ≤ j → n j = m j)
    (ptr : n (p+3*x.val) = y.val) (label : n (p+3*x.val+1) = e.val)
    (dist : depth (i := i) n p x = depth (i := i) m p y+1) : i.forest p A t n := by
  have same (z : Fin i.u) (hz : 0 < depth (i := i) m p z) (j : ℕ)
      (le : p+3*z.val ≤ j) (lt : j < p+3*z.val+3) : n j = m j := by
    have ne : z ≠ x := fun eq ↦ (show 0 < depth (i := i) m p x from eq ▸ hz).ne' new
    apply outside
    omega
  intro z hz
  by_cases eq : z = x
  · subst z
    obtain ⟨P,ends,sub,recP⟩ := h y old
    have miss : x ∉ Set.range P.v := by
      rintro ⟨j,rfl⟩
      exact (recP.pos j).ne' new
    let v : Fin (P.len+1+1) → Fin i.u := Fin.cons x P.v
    let f : Fin (P.len+1) → Fin i.m := Fin.cons e P.e
    have inj : Injective v := Fin.cons_injective_of_injective miss P.v.injective
    have link (j : Fin (P.len+1)) : i.graph.joins (f j) (v j.castSucc) (v j.succ) := by
      cases j using Fin.cases with
      | zero =>
        change i.graph.joins e x (v (Fin.succ 0))
        rw [show v (Fin.succ 0) = P.v 0 from Fin.cons_succ ..,ends.1]
        exact edge
      | succ j =>
        change i.graph.joins (f j.succ) (v j.castSucc.succ) (v j.succ.succ)
        simpa [f,v] using P.step j
    let Q : Path i.graph := ⟨P.len+1,⟨v,inj⟩,⟨f,ruralDivisions_aux_edgesInj
      (G := i.graph) inj link⟩,link⟩
    have kept := recP.keep same
    refine ⟨Q,⟨rfl,?_⟩,?_,⟨?_,?_⟩⟩
    · change v (Fin.last P.len).succ = t
      exact (Fin.cons_succ ..).trans ends.2
    · rintro _ ⟨j,rfl⟩
      change v j ∈ A
      cases j using Fin.cases with
      | zero => exact allowed
      | succ j =>
        rw [show v j.succ = P.v j from Fin.cons_succ ..]
        exact sub ⟨j,rfl⟩
    · intro j
      change depth (i := i) n p (v j) = P.len+1+1-j.val
      cases j using Fin.cases with
      | zero =>
        change depth (i := i) n p x = P.len+1+1
        rw [dist,recP.start ends]
      | succ j =>
        rw [show v j.succ = P.v j from Fin.cons_succ ..,kept.mark,Fin.val_succ]
        omega
    intro j
    change n (p+3*(v j.castSucc).val) = (v j.succ).val ∧
      n (p+3*(v j.castSucc).val+1) = (f j).val
    cases j using Fin.cases with
    | zero =>
      change n (p+3*x.val) = (v (Fin.succ 0)).val ∧ n (p+3*x.val+1) = e.val
      rw [show v (Fin.succ 0) = P.v 0 from Fin.cons_succ ..,ends.1]
      exact ⟨ptr,label⟩
    | succ j =>
      rw [show j.succ.castSucc = j.castSucc.succ from rfl,
        show v j.castSucc.succ = P.v j.castSucc from Fin.cons_succ ..,
        show v j.succ.succ = P.v j.succ from Fin.cons_succ ..,
        show f j.succ = P.e j from Fin.cons_succ ..]
      exact kept.next j
  unfold depth at hz
  rw [outside _ (by omega)] at hz
  obtain ⟨P,hp,sub,recP⟩ := h z hz
  exact ⟨P,hp,sub,recP.keep same⟩

end ruralDivisions_aux_instance
end Disk
end GroupOptimization.DeltaModularIP
end
