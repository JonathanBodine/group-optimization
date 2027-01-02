import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.CylindricalGridsHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.DrawingTheNodeGraph
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.GridInTheNodeGraph
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.ReservedGrid
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.SeparationInTheCompass
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.WidthOfGrids
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.WorkingSquarePerimeter
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.ApexPreparationsHelpers.Supported

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set Real
open scoped ComplexConjugate
open PlaneWall (TopArc)

private theorem deepDiskOrApexGrid_aux_cut {x z : ℂ} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (ne : z ≠ x) :
    -(z/x) ∈ Complex.slitPlane ∧ Deep.angle 0 x z = (-(z/x)).arg + π := by
  have h : ‖z/x‖ = 1 := by rw [norm_div,hx,hz,div_one]
  have x0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have nz : (z/x).arg ≠ 0 := by
    intro he
    have eq := Complex.norm_mul_exp_arg_mul_I (z/x)
    rw [h,he] at eq
    exact ne ((div_eq_one_iff_eq x0).mp (by simpa using eq.symm))
  have pos := Real.pi_pos
  have low := Complex.neg_pi_lt_arg (z/x)
  have top := Complex.arg_le_pi (z/x)
  rw [Complex.mem_slitPlane_iff_arg]
  have off : -(z/x) ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))
  simp only [Deep.angle,sub_zero]
  by_cases lt : (z/x).arg < 0
  · rw [ite_eq_left lt,Complex.arg_neg_eq_arg_add_pi_of_im_neg (Complex.arg_neg_iff.mp lt)]
    exact ⟨⟨by linarith,off⟩,by ring⟩
  have arg : (-(z/x)).arg = (z/x).arg - π := by
    apply Complex.arg_neg_eq_arg_sub_pi_iff.mpr
    have h₀ := mt Complex.arg_neg_iff.mpr lt
    rcases (not_lt.mp h₀).eq_or_lt with eq|gt
    · exact .inr ⟨eq.symm,lt_of_not_ge fun le ↦ nz (Complex.arg_eq_zero_iff.mpr ⟨le,eq.symm⟩)⟩
    exact .inl gt
  rw [ite_eq_right lt,arg]
  exact ⟨⟨by linarith,off⟩,by ring⟩

private theorem deepDiskOrApexGrid_aux_interval {A : Set ℂ} {x y z v : ℂ}
    (arc : TopArc A x y) (unit : ∀ a ∈ A, ‖a‖ = 1)
    (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (off : v ∉ A)
    (miss : z ∉ A) :
    let f := fun a : ℂ ↦ (-(a/v)).arg
    f z ∉ Set.uIcc (f x) (f y) := by
  intro f
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨q,hx,hy⟩ := arc
  have conn : IsPreconnected A := isPreconnected_iff_preconnectedSpace.mpr
    (q.surjective.denseRange.preconnectedSpace q.continuous)
  have cont : ContinuousOn f A := by
    intro a ha
    have h := (deepDiskOrApexGrid_aux_cut hv (unit _ ha) (by rintro rfl; exact off ha)).1
    exact ((Complex.continuousAt_arg h).comp (f := fun t ↦ -(t/v)) (by fun_prop)).continuousWithinAt
  have a : x ∈ A := hx ▸ (q 0).property
  have b : y ∈ A := hy ▸ (q 1).property
  intro h
  have mem : f z ∈ f '' A := by
    rcases mem_uIcc.mp h with h|h
    · exact conn.intermediate_value a b cont h
    exact conn.intermediate_value b a cont h
  obtain ⟨u,hu,eq⟩ := mem
  have id (w : ℂ) (hw : ‖w‖ = 1) : Complex.exp ((f w : ℂ)*Complex.I) = -(w/v) := by
    simpa [f,norm_div,hw,hv] using Complex.norm_mul_exp_arg_mul_I (-(w/v))
  have same : -(u/v) = -(z/v) := by rw [← id _ (unit _ hu),← id _ hz,eq]
  have eq' : u = z := by
    have e := neg_injective same
    simpa [v0] using congrArg (· * v) e
  exact miss (eq' ▸ hu)

/-- The two middle arcs determine the orientation, by cutting the unit
circle at its first marked point. -/
private theorem deepDiskOrApexGrid_aux_order {c : Fin 4 → ℂ} (circ : PlaneWall.Circular c) :
    (∀ i, ‖c i‖ = 1) ∧ ∃ g : ℂ → ℂ, Continuous g ∧ Injective g ∧
      (∀ x, ‖g x‖ = ‖x‖) ∧ StrictMono (fun i ↦ Deep.angle 0 (g (c 0)) (g (c i))) := by
  obtain ⟨inj,A,arc,cover,meet⟩ := circ
  have left (i) : c i ∈ A i := by
    obtain ⟨q,h,_⟩ := arc i
    exact h ▸ (q 0).property
  have unit (i) (x) (h : x ∈ A i) : ‖x‖ = 1 := by
    have mem := cover.subset (mem_iUnion.mpr ⟨i,h⟩)
    simpa using mem
  have norm (i) := unit i _ (left i)
  have avoid (i j) (h : i ≠ j) (k : i+1 ≠ j) : c j ∉ A i := by
    intro mem
    rcases (meet i j h (show c j ∈ A i ∩ A j from ⟨mem,left j⟩)).1 with eq|eq
    · exact h (inj eq).symm
    exact k (inj eq).symm
  let f (i : Fin 4) := (- (c i / c 0)).arg
  have one : f 1 ∉ uIcc (f 2) (f 3) := deepDiskOrApexGrid_aux_interval (arc 2) (unit 2)
    (norm 0) (norm 1) (avoid 2 0 (by decide) (by decide)) (avoid 2 1 (by decide) (by decide))
  have three : f 3 ∉ uIcc (f 1) (f 2) := deepDiskOrApexGrid_aux_interval (arc 1) (unit 1)
    (norm 0) (norm 3) (avoid 1 0 (by decide) (by decide)) (avoid 1 3 (by decide) (by decide))
  have dir : f 1 < f 2 ∧ f 2 < f 3 ∨ f 3 < f 2 ∧ f 2 < f 1 := by
    simp only [mem_uIcc] at one three
    grind
  have cut (i : Fin 4) (hi : i ≠ 0) := deepDiskOrApexGrid_aux_cut (norm 0) (norm i) (inj.ne hi)
  have start : c 0 ≠ 0 := by intro h; simpa [h] using norm 0
  refine ⟨norm,?_⟩
  rcases dir with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨id,continuous_id,injective_id,fun _ ↦ rfl,?_⟩
    have eq (i) (hi : i ≠ 0) : Deep.angle 0 (c 0) (c i) = f i + π := (cut i hi).2
    have z : Deep.angle 0 (c 0) (c 0) = 0 := by simp [Deep.angle,div_self start]
    have low : -π < f 1 := Complex.neg_pi_lt_arg _
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [z,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)] <;> linarith
  refine ⟨conj,Complex.continuous_conj,(starRingEnd ℂ).injective,Complex.norm_conj,?_⟩
  have eq (i : Fin 4) (hi : i ≠ 0) : Deep.angle 0 (conj (c 0)) (conj (c i)) = -f i + π := by
    have h := (deepDiskOrApexGrid_aux_cut (by simpa using norm 0 : ‖conj (c 0)‖ = 1)
      (by simpa using norm i : ‖conj (c i)‖ = 1) ((starRingEnd ℂ).injective.ne (inj.ne hi))).2
    rw [h,← map_div₀,← map_neg,Complex.arg_conj,ite_eq_right (Complex.slitPlane_arg_ne_pi (cut i hi).1)]
  have z : Deep.angle 0 (conj (c 0)) (conj (c 0)) = 0 := by
    simp [Deep.angle,div_self (show conj (c 0) ≠ 0 by simp [start])]
  have high : f 1 < π := lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.slitPlane_arg_ne_pi (cut 1 (by decide)).1)
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [z,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)] <;> linarith

end

section

open Set
open scoped Sym2
open PlaneWall (liftPlane)

private theorem deepDiskOrApexGrid_aux_draw (R : Deep.Compass U E I) (L : Drawing (incidence R.nd))
    (corners : ∀ i, R.H.corner i ∈ R.nodes)
    (sub : L.image ⊆ liftPlane (Metric.closedBall 0 1))
    (order : Circular (liftPlane (Metric.sphere 0 1))
      (fun i ↦ L.atV (.inr ⟨R.H.corner i,corners i⟩))) : R.InDisk := by
  let N := {e : I × U | e.2 ∈ R.nd e.1}
  have left (e : N) : R.incidence.IsLink e.val (.inl e.val.1) (.inr e.val.2) :=
    ⟨.inl ⟨_,rfl⟩,.inr ⟨_,mem_iUnion.mpr ⟨_,e.property⟩,rfl⟩,e.property,rfl⟩
  have ok (e) (h : e ∈ R.incidence.edgeSet) : e ∈ N := by
    obtain ⟨_,_,a⟩ := h
    exact a.2.2.1
  -- The ambient drawing has values off its vertex set. Restrict every claim
  -- about these values to the image of the flaps and nodes.
  let emb : I ⊕ ↥R.nodes → I ⊕ U := Sum.map id Subtype.val
  have injEmb : Injective emb := by
    rintro (a|a) (b|b) <;> simp [emb, Subtype.ext_iff]
  have active : ∀ x ∈ R.incidence.vertexSet, ∃ y, emb y = x := by
    rintro x (⟨i,rfl⟩ | ⟨v,hv,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr ⟨v,hv⟩,rfl⟩
  choose point norm hpoint using fun i ↦ sub (.inl (mem_range_self i))
  let p := Function.extend emb point (fun _ ↦ (0 : ℂ))
  have hp (i) : (p (emb i) : Sphere) = L.atV i := by
    rw [show p (emb i) = point i from injEmb.extend_apply _ _ i]
    exact hpoint i
  let c := fun i ↦ p (.inr (R.H.corner i))
  have h : Circular (liftPlane (Metric.sphere 0 1)) (fun i ↦ (c i : Sphere)) := by
    change Circular _ (fun i ↦ (p (emb (.inr ⟨R.H.corner i,corners i⟩)) : Sphere))
    simp only [hp]
    exact order
  obtain ⟨unit,g,cont,inj,iso,dir⟩ := deepDiskOrApexGrid_aux_order (apexCompasses_aux_circle h)
  let d := g ∘ p
  let B (e : I × U) := if he : e ∈ N then
    g '' ((fun z : ℂ ↦ (z : Sphere)) ⁻¹' L.edge ⟨e,he⟩) else ∅
  have eq (e : N) (z) : z ∈ B e.val ↔
      ∃ a : ℂ, (a : Sphere) ∈ L.edge e ∧ g a = z := by
    simp only [B,dite_eq_left e.property]
    rfl
  have edge (e : N) (a : ℂ) (ha : (a : Sphere) ∈ L.edge e) :
      a ∈ Metric.closedBall (0 : ℂ) 1 := by
    obtain ⟨w,hw,h⟩ := sub (.inr (mem_iUnion.mpr ⟨e,ha⟩))
    exact OnePoint.coe_injective h ▸ hw
  have shape (e : N) : ∃ q : _root_.Path (d (.inl e.val.1)) (d (.inr e.val.2)),
      Injective q ∧ range q = B e.val := by
    have ar : Arc (L.edge e) (p (.inl e.val.1)) (p (.inr e.val.2)) := by
      change Arc _ (p (emb (.inl e.val.1))) (p (emb (.inr
        ⟨e.val.2,mem_iUnion.mpr ⟨_,e.property⟩⟩)))
      rw [hp,hp]
      have h := L.shape e
      rw [ite_eq_right (show (incidence R.nd).tail e ≠ (incidence R.nd).head e by
        simp [incidence])] at h
      exact h
    obtain ⟨q,qs,qt⟩ := apexCompasses_aux_arc ar (by
      intro x hx
      obtain ⟨z,_,he⟩ := sub (.inr (mem_iUnion.mpr ⟨e,hx⟩))
      exact ⟨z,he⟩)
    refine ⟨⟨⟨fun t ↦ g (q t).val,cont.comp (continuous_subtype_val.comp q.continuous)⟩,
      congrArg g qs,congrArg g qt⟩,inj.comp (Subtype.val_injective.comp q.injective),?_⟩
    ext z
    rw [eq]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,(q t).property,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨q.symm ⟨a,ha⟩,congrArg g (congrArg Subtype.val (q.apply_symm_apply _))⟩
  have inc (e : N) (x) (hx : d (emb x) ∈ B e.val) :
      R.incidence.Inc e.val (emb x) := by
    obtain ⟨a,ha,h⟩ := (eq e _).mp hx
    obtain rfl : a = p (emb x) := inj h
    rw [hp] at ha
    rcases L.vertices e x ha with rfl|rfl
    · exact (left e).inc_left
    exact (left e).inc_right
  refine ⟨⟨d,B,?_,?_,?_,?_⟩,?_,?_,fun i ↦ (iso _).trans (unit i),dir⟩
  · intro x hx y hy hxy
    obtain ⟨a,rfl⟩ := active x hx
    obtain ⟨b,rfl⟩ := active y hy
    exact congrArg emb (L.atV.injective ((hp a).symm.trans
      ((congrArg (OnePoint.some : ℂ → Sphere) (inj hxy)).trans (hp b))))
  · intro e x y link
    obtain ⟨q,hi,hq⟩ := shape ⟨e,link.2.2.1⟩
    rcases Sym2.eq_iff.mp link.2.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨q,hi,hq⟩
    exact ⟨q.symm,fun _ _ he ↦ unitInterval.symm_bijective.injective (hi he),
      q.symm_range.trans hq⟩
  · intro e he x hx
    obtain ⟨v,rfl⟩ := active x hx
    exact inc ⟨_,ok e he⟩ v
  · rintro e he f hf ne z ⟨ha,hb⟩
    obtain ⟨a,ua,rfl⟩ := (eq ⟨e,ok e he⟩ _).mp ha
    obtain ⟨b,ub,h⟩ := (eq ⟨f,ok f hf⟩ _).mp hb
    obtain rfl := inj h
    obtain ⟨x,hx⟩ := L.intersections _ _ (fun h ↦ ne (congrArg Subtype.val h)) ⟨ua,ub⟩
    have same : d (emb x) = _ := congrArg g (OnePoint.coe_injective ((hp x).trans hx))
    exact ⟨emb x,inc ⟨e,ok e he⟩ _ (same.symm ▸ ha),inc ⟨f,ok f hf⟩ _ (same.symm ▸ hb),same⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := active x hx
    change ‖g (p (emb v))‖ ≤ 1
    rw [iso, show p (emb v) = point v from injEmb.extend_apply _ _ v]
    simpa using norm v
  intro e he z hz
  obtain ⟨a,h,rfl⟩ := (eq ⟨e,ok e he⟩ z).mp hz
  simpa [iso] using edge ⟨e,ok e he⟩ _ h

end

section

open Set
open scoped Sym2

private def deepDiskOrApexGrid_aux_on (G : Graph U E) (X : Set U) (Y : Set E) :=
  Deep.graphOn X (· ∈ Y) (fun e ↦ s(G.tail e,G.head e))

private theorem deepDiskOrApexGrid_aux_link {X : Set U} {Y : Set E} {e : E} {x y : U} :
    (deepDiskOrApexGrid_aux_on G X Y).IsLink e x y ↔ x ∈ X ∧ y ∈ X ∧ e ∈ Y ∧ G.joins e x y := by
  simp only [deepDiskOrApexGrid_aux_on,Deep.graphOn,Sym2.eq_iff,Graph.joins]

private theorem deepDiskOrApexGrid_aux_edges {X : Set U} {Y : Set E} (sub : Y ⊆ G.induced X) :
    (deepDiskOrApexGrid_aux_on G X Y).edgeSet = Y := by
  ext e
  constructor
  · rintro ⟨x,y,h⟩
    exact h.2.2.1
  exact fun h ↦ ⟨_,_,(sub h).1,(sub h).2,h,rfl⟩

private def deepDiskOrApexGrid_aux_path (P : Path G) {X : Set U} {Y : Set E}
    (vx : range P.v ⊆ X) (ed : range P.e ⊆ Y) : Deep.GraphPath (deepDiskOrApexGrid_aux_on G X Y) where
  length := P.len
  vertex := P.v
  edge := P.e
  mem i := vx (mem_range_self i)
  follows i := deepDiskOrApexGrid_aux_link.mpr ⟨vx (mem_range_self _),vx (mem_range_self _),
    ed (mem_range_self _),P.step i⟩

private theorem deepDiskOrApexGrid_aux_flap {X : Set U} {Y : Set E} (sub : Y ⊆ G.induced X)
    {x y : U} (hx : x ∈ X) {P : Path G} (ends : P.between x y) (ed : range P.e ⊆ Y) :
    range P.v ⊆ X := by
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero => rwa [ends.1]
  | succ j =>
    have h := sub (ed (mem_range_self j))
    rcases P.step j with ⟨_,b⟩|⟨a,_⟩
    · exact b ▸ h.2
    exact a ▸ h.1

private def deepDiskOrApexGrid_aux_shift (even : Even h) (p : ↥(Deep.wallPoints h)) : Point (h+1) :=
  ⟨(p.val.1+1,p.val.2+1),by
    have hp := p.property
    simp only [Deep.wallPoints,mem_ofPred_eq,ne_eq,Prod.ext_iff] at hp
    simp only [Nat.even_add_one,even,not_true_eq_false,ite_false,ne_eq,Prod.mk.injEq]
    omega⟩

private theorem deepDiskOrApexGrid_aux_shifts (even : Even h) : Bijective (deepDiskOrApexGrid_aux_shift even) := by
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    simp only [deepDiskOrApexGrid_aux_shift,Prod.mk.injEq,Nat.add_right_cancel_iff] at e
    exact Subtype.ext (Prod.ext e.1 e.2)
  intro x
  have hx := x.property
  simp only [Nat.even_add_one,even,not_true_eq_false,ite_false,ne_eq,Prod.ext_iff] at hx
  refine ⟨⟨(x.val.1-1,x.val.2-1),?_⟩,?_⟩
  · simp only [Deep.wallPoints,mem_ofPred_eq,ne_eq,Prod.mk.injEq]
    omega
  apply Subtype.ext
  simp only [deepDiskOrApexGrid_aux_shift,Prod.ext_iff]
  omega

private def deepDiskOrApexGrid_aux_edge {H : Wall G (h+1)} (full : fullWall H) (e : Deep.WallEdge h) :
    ↥(H.omittedᶜ) := by
  refine ⟨⟨(deepDiskOrApexGrid_aux_shift full.2.1 ⟨e.p,e.start⟩,deepDiskOrApexGrid_aux_shift full.2.1 ⟨e.q,e.finish⟩),?_⟩,by
    simp [full.2.2]⟩
  rcases e.step with s|⟨s,i,hi⟩
  · left
    simp [deepDiskOrApexGrid_aux_shift,s]
  right
  exact ⟨by simp [deepDiskOrApexGrid_aux_shift,s],i+1,by simp only [deepDiskOrApexGrid_aux_shift]; omega⟩

private theorem deepDiskOrApexGrid_aux_bij {H : Wall G (h+1)} (full : fullWall H) :
    Bijective (deepDiskOrApexGrid_aux_edge full) := by
  constructor
  · intro e f eq
    have he := congrArg (fun u : ↥(H.omittedᶜ) ↦ u.val.val) eq
    have a : e.p = f.p := congrArg Subtype.val ((deepDiskOrApexGrid_aux_shifts full.2.1).1 (congrArg Prod.fst he))
    have b : e.q = f.q := congrArg Subtype.val ((deepDiskOrApexGrid_aux_shifts full.2.1).1 (congrArg Prod.snd he))
    cases e
    cases f
    congr
  intro e
  obtain ⟨p,hp⟩ := (deepDiskOrApexGrid_aux_shifts full.2.1).2 e.val.val.1
  obtain ⟨q,hq⟩ := (deepDiskOrApexGrid_aux_shifts full.2.1).2 e.val.val.2
  refine ⟨⟨p.val,q.val,p.property,q.property,?_⟩,Subtype.ext (Subtype.ext (Prod.ext hp hq))⟩
  have step := e.val.property
  dsimp only at step
  rw [← hp,← hq] at step
  simp only [deepDiskOrApexGrid_aux_shift,Prod.ext_iff,Nat.odd_iff] at step ⊢
  omega

private def deepDiskOrApexGrid_aux_site (H : Wall G (h+1)) (full : fullWall H) (p : ℕ × ℕ) : U :=
  if hp : p ∈ Deep.wallPoints h then H.vertex (deepDiskOrApexGrid_aux_shift full.2.1 ⟨p,hp⟩)
  else H.vertex ⟨(2,1),by have := full.1; simp; split_ifs <;> omega⟩

private theorem deepDiskOrApexGrid_aux_at (H : Wall G (h+1)) (full : fullWall H) {p} (hp : p ∈ Deep.wallPoints h) :
    deepDiskOrApexGrid_aux_site H full p = H.vertex (deepDiskOrApexGrid_aux_shift full.2.1 ⟨p,hp⟩) := dite_eq_left hp

private def deepDiskOrApexGrid_aux_wall (H : Wall G (h+1)) (full : fullWall H) :
    Deep.Wall (deepDiskOrApexGrid_aux_on G univ univ) where
  h := h
  even := full.2.1
  height := full.1
  point := deepDiskOrApexGrid_aux_site H full
  distinct := by
    intro x hx y hy he
    rw [deepDiskOrApexGrid_aux_at H full hx,deepDiskOrApexGrid_aux_at H full hy] at he
    exact congrArg Subtype.val ((deepDiskOrApexGrid_aux_shifts full.2.1).1 (H.vertex.injective he))
  path e := deepDiskOrApexGrid_aux_path (H.route (deepDiskOrApexGrid_aux_edge full e)) (subset_univ _) (subset_univ _)
  ends e := by
    rw [deepDiskOrApexGrid_aux_at H full e.start,deepDiskOrApexGrid_aux_at H full e.finish]
    exact H.ends _
  internal e := by
    refine (H.fresh (deepDiskOrApexGrid_aux_edge full e)).mono_right ?_
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,(deepDiskOrApexGrid_aux_at H full hq).symm⟩
  separate e f ne := H.apart (fun h ↦ ne ((deepDiskOrApexGrid_aux_bij full).1 h))

end

section

open Set

variable {H : Wall G (h+1)}

private def deepDiskOrApexGrid_aux_border (p : Point r) :=
  p.val.2 = 1 ∨ p.val.2 = r ∨ p.val.1 ≤ 2 ∨ 2*r ≤ p.val.1+1

private def deepDiskOrApexGrid_aux_side (e : WallEdge r) :=
  let x := e.val.1.val
  let y := e.val.2.val
  (x.2 = y.2 ∧ (x.2 = 1 ∨ x.2 = r)) ∨ y.1 ≤ 2 ∨ 2*r ≤ x.1+1

private theorem deepDiskOrApexGrid_aux_touch (e : WallEdge r) (h : deepDiskOrApexGrid_aux_side e) :
    deepDiskOrApexGrid_aux_border e.val.1 ∧ deepDiskOrApexGrid_aux_border e.val.2 := by
  have st := e.property
  simp only [deepDiskOrApexGrid_aux_border,deepDiskOrApexGrid_aux_side,Prod.ext_iff] at h st ⊢
  omega

private theorem deepDiskOrApexGrid_aux_place (hr : 3 ≤ r) (u : Point r) (hu : deepDiskOrApexGrid_aux_border u) :
    ∃ e : WallEdge r, deepDiskOrApexGrid_aux_side e ∧ (u = e.val.1 ∨ u = e.val.2) := by
  obtain ⟨⟨x,y⟩,site⟩ := u
  simp only [Nat.even_iff] at site
  let i := if (x ≤ 2 ∧ (x = 1 ∨ y = 1 ∨ y = r)) ∨ (x+1 = 2*r ∧ 1 < y ∧ y < r)
    then x else x-1
  have hl : ((i,y),(i+1,y)) ∈ PlaneWall.links r := by
    refine ⟨?_,?_,.inl rfl⟩ <;>
      simp only [i,PlaneWall.sites,mem_ofPred_eq,ne_eq,Prod.mk.injEq] at site ⊢ <;>
      split_ifs at site ⊢ <;> omega
  refine ⟨⟨(apexCompasses_aux_point _ hl.1,apexCompasses_aux_point _ hl.2.1),.inl rfl⟩,?_,?_⟩
  · change y = 1 ∨ y = r ∨ x ≤ 2 ∨ 2*r ≤ x+1 at hu
    change (y = y ∧ (y = 1 ∨ y = r)) ∨ i+1 ≤ 2 ∨ 2*r ≤ i+1
    have sx : 1 ≤ x ∧ x ≤ 2*r ∧ 1 ≤ y ∧ y ≤ r :=
      ⟨site.1,site.2.1,site.2.2.1,site.2.2.2.1⟩
    unfold i
    split_ifs <;> omega
  by_cases eq : x = i
  · exact .inl (Subtype.ext (Prod.ext eq rfl))
  right
  have hx := site.1
  exact Subtype.ext (Prod.ext (by dsimp only [apexCompasses_aux_point] at hx ⊢; unfold i at eq ⊢; split_ifs at eq ⊢ <;> omega) rfl)

private theorem deepDiskOrApexGrid_aux_rim (full : fullWall H) : (deepDiskOrApexGrid_aux_wall H full).C = H.rim := by
  have side (e : Deep.WallEdge h) : e.OnPerimeter ↔ deepDiskOrApexGrid_aux_side (deepDiskOrApexGrid_aux_edge full e).val := by
    simp only [Deep.WallEdge.OnPerimeter,deepDiskOrApexGrid_aux_side,deepDiskOrApexGrid_aux_edge,deepDiskOrApexGrid_aux_shift]
    omega
  ext v
  constructor
  · intro hv
    obtain ⟨e,he,hv⟩ := mem_iUnion₂.mp hv
    let a := deepDiskOrApexGrid_aux_edge full e
    have bd : deepDiskOrApexGrid_aux_side a.val := (side e).mp he
    by_cases h : v ∈ ({(H.route a).v 0,(H.route a).v (Fin.last _)} : Set U)
    · rcases h with h|h
      · exact .inl ⟨_,(deepDiskOrApexGrid_aux_touch _ bd).1,((show v = _ from h).trans (H.ends a).1).symm⟩
      exact .inl ⟨_,(deepDiskOrApexGrid_aux_touch _ bd).2,((show v = _ from h).trans (H.ends a).2).symm⟩
    exact .inr ⟨a,⟨hv,h⟩,bd⟩
  have index (a : ↥(H.omittedᶜ)) (bd : deepDiskOrApexGrid_aux_side a.val) : range (H.route a).v ⊆
      (deepDiskOrApexGrid_aux_wall H full).C := by
    obtain ⟨e,rfl⟩ := (deepDiskOrApexGrid_aux_bij full).2 a
    exact fun _ hx ↦ mem_iUnion₂.mpr ⟨e,(side e).mpr bd,hx⟩
  rintro (⟨u,hu,rfl⟩|⟨e,hx,hd⟩)
  · obtain ⟨e,he,s⟩ := deepDiskOrApexGrid_aux_place (Nat.succ_le_succ full.1) u hu
    let a : ↥(H.omittedᶜ) := ⟨e,by simp [full.2.2]⟩
    apply index a he
    rcases s with rfl|rfl
    · exact ⟨_,(H.ends a).1⟩
    exact ⟨_,(H.ends a).2⟩
  exact index e hd hx.1

private theorem deepDiskOrApexGrid_aux_corners (full : fullWall H) {c : Fin 4 → U} (corners : H.corners c) :
    (deepDiskOrApexGrid_aux_wall H full).corner = c := by
  funext i
  obtain ⟨p,hp,ep⟩ := corners i
  rw [hp]
  have high := full.1
  have even := full.2.1
  have odd : ¬Even (h+1) := by simp only [Nat.even_add_one,even,not_true_eq_false,not_false_eq_true]
  simp only [ite_eq_right odd] at ep
  fin_cases i <;>
    simp [Deep.Wall.corner,deepDiskOrApexGrid_aux_wall] at ep ⊢ <;>
    rw [deepDiskOrApexGrid_aux_at H full (by simp [Deep.wallPoints,Prod.ext_iff]; omega)] <;>
    apply H.vertex.injective.eq_iff.mpr <;> apply Subtype.ext <;>
    simp only [deepDiskOrApexGrid_aux_shift,Prod.ext_iff] at ep ⊢ <;> omega

end

section

open Set

variable {X : Set U} {Y : Set E} {x y z : U} {H : Wall G (h+1)}

private theorem deepDiskOrApexGrid_aux_run (P : Path G) (i j : Fin (P.len+1))
    (hi : P.v i ∈ X) (hj : P.v j ∈ X) (sub : P.internal ⊆ X) :
    G.reaches X univ (P.v i) (P.v j) := by
  wlog h : i ≤ j generalizing i j
  · exact deepDiskOrApexGrid_aux_rev (this j i hj hi (le_of_not_ge h))
  have mem (l) (a : i ≤ l) (b : l ≤ j) : P.v l ∈ X := by
    rcases a.eq_or_lt with rfl|a
    · exact hi
    rcases b.eq_or_lt with rfl|b
    · exact hj
    apply sub
    refine ⟨mem_range_self l,?_⟩
    simp only [mem_insert_iff,mem_singleton_iff,P.v.injective.eq_iff]
    exact not_or.mpr ⟨ne_of_gt ((Fin.zero_le _).trans_lt a), ne_of_lt (b.trans_le (Fin.le_last _))⟩
  suffices ∀ n, ∀ l : Fin (P.len+1), l.val = i.val+n → l ≤ j →
      G.reaches X univ (P.v i) (P.v l) from this (j.val-i.val) j (by omega) le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl _
    obtain rfl : i = l := Fin.ext (by omega)
    exact ⟨hi,hi,.refl⟩
  | succ n ih =>
    intro l hl le
    let k : Fin P.len := ⟨i.val+n,by omega⟩
    have eq : k.succ = l := Fin.ext (by simp only [Fin.val_succ,k]; omega)
    rw [← eq] at le ⊢
    have prev := ih k.castSucc rfl (le_trans (Fin.castSucc_le_succ k) le)
    have next := mem _ (by simp only [Fin.le_def,Fin.val_succ,k]; omega) le
    exact ⟨hi,next,prev.2.2.tail ⟨prev.2.1,next,P.e k,trivial,P.step k⟩⟩

private theorem deepDiskOrApexGrid_aux_clear (p : Point (h+1)) : H.vertex p ∉ H.rim ↔ ¬ deepDiskOrApexGrid_aux_border p := by
  constructor
  · exact fun a b ↦ a (.inl ⟨p,b,rfl⟩)
  rintro hn (⟨q,hq,he⟩|⟨e,he,_⟩)
  · exact hn (H.vertex.injective he ▸ hq)
  exact disjoint_left.mp (H.fresh e) he (mem_range_self _)

private theorem deepDiskOrApexGrid_aux_inner (e : ↥(H.omittedᶜ)) (n : ¬deepDiskOrApexGrid_aux_side e.val) :
    (H.route e).internal ⊆ H.rimᶜ := by
  rintro x hx (ho|⟨f,hf,hd⟩)
  · exact disjoint_left.mp (H.fresh e) hx (image_subset_range _ _ ho)
  by_cases he : e = f
  · exact n (he.symm ▸ hd)
  exact disjoint_left.mp (H.apart he) hx hf

private theorem deepDiskOrApexGrid_aux_step (full : fullWall H) (p q : Point (h+1))
    (a : ¬deepDiskOrApexGrid_aux_border p) (b : ¬deepDiskOrApexGrid_aux_border q)
    (step : q.val = (p.val.1+1,p.val.2) ∨ (q.val = (p.val.1,p.val.2+1) ∧ Odd (p.val.1+p.val.2))) :
    G.reaches H.rimᶜ univ (H.vertex p) (H.vertex q) := by
  let e : ↥(H.omittedᶜ) := ⟨⟨(p,q),step⟩,by simp [full.2.2]⟩
  have s : (H.route e).v 0 = H.vertex p := (H.ends e).1
  have t : (H.route e).v (Fin.last _) = H.vertex q := (H.ends e).2
  rw [← s,← t]
  exact deepDiskOrApexGrid_aux_run _ _ _ (s.symm ▸ (deepDiskOrApexGrid_aux_clear p).mpr a)
    (t.symm ▸ (deepDiskOrApexGrid_aux_clear q).mpr b) (deepDiskOrApexGrid_aux_inner e (fun h ↦ a (deepDiskOrApexGrid_aux_touch _ h).1))

end

section

open Set

variable {H : Wall G (h+1)}

private theorem deepDiskOrApexGrid_aux_rows (full : fullWall H) :
    ∃ x, x ∉ H.rim ∧ ∀ p, ¬deepDiskOrApexGrid_aux_border p → G.reaches H.rimᶜ univ x (H.vertex p) := by
  have hh := full.1
  let good (x y : ℕ) := 3 ≤ x ∧ x ≤ 2*h ∧ 2 ≤ y ∧ y ≤ h
  let p (x y : ℕ) (ok : good x y) : Point (h+1) :=
    ⟨(x,y),by unfold good at ok; simp only [ne_eq,Prod.mk.injEq]; split_ifs <;> omega⟩
  have off (x y) (ok : good x y) : ¬deepDiskOrApexGrid_aux_border (p x y ok) := by
    simp only [p,deepDiskOrApexGrid_aux_border]
    unfold good at ok
    omega
  have row (x y) (ok : good x y) :
      G.reaches H.rimᶜ univ (H.vertex (p 3 y (by unfold good at *; omega))) (H.vertex (p x y ok)) := by
    have start := ok.1
    induction x, start using Nat.le_induction with
    | base =>
      have h := (deepDiskOrApexGrid_aux_clear (H := H) _).mpr (off 3 y ok)
      exact ⟨h,h,.refl⟩
    | succ x ge ih =>
      have mid : good x y := by unfold good at *; omega
      exact deepDiskOrApexGrid_aux_then (ih mid) (deepDiskOrApexGrid_aux_step full _ _ (off _ _ mid) (off _ _ ok) (.inl rfl))
  let a := p 3 2 (by unfold good; omega)
  have out : H.vertex a ∉ H.rim := (deepDiskOrApexGrid_aux_clear _).mpr (off 3 2 (by unfold good; omega))
  have rise (y) (low : 2 ≤ y) : ∀ ok : good 3 y,
      G.reaches H.rimᶜ univ (H.vertex a) (H.vertex (p 3 y ok)) := by
    induction y, low using Nat.le_induction with
    | base => exact fun _ ↦ ⟨out,out,.refl⟩
    | succ y ge ih =>
      intro ok
      have high := ok.2.2.2
      obtain ⟨x,lo,hi,odd⟩ : ∃ x, 3 ≤ x ∧ x ≤ 4 ∧ Odd (x+y) := by
        by_cases he : y % 2 = 0
        · exact ⟨3,by omega,by omega,y/2+1,by omega⟩
        exact ⟨4,by omega,by omega,y/2+2,by omega⟩
      have u : good x y := by unfold good; omega
      have v : good x (y+1) := by unfold good; omega
      exact deepDiskOrApexGrid_aux_then (deepDiskOrApexGrid_aux_then (ih (by unfold good; omega)) (row _ _ u))
        (deepDiskOrApexGrid_aux_then (deepDiskOrApexGrid_aux_step full _ _ (off _ _ u) (off _ _ v) (.inr ⟨rfl,odd⟩))
          (deepDiskOrApexGrid_aux_rev (row _ _ v)))
  refine ⟨H.vertex a,out,?_⟩
  rintro ⟨⟨x,y⟩,mem⟩ n
  have ok : good x y := by
    simp only [deepDiskOrApexGrid_aux_border] at n
    dsimp only at mem
    unfold good
    omega
  exact deepDiskOrApexGrid_aux_then (rise y ok.2.2.1 (by unfold good at *; omega)) (row x y ok)

private theorem deepDiskOrApexGrid_aux_connected (comp : isCompass H) : G.connected H.rimᶜ univ := by
  obtain ⟨x,hx,orig⟩ := deepDiskOrApexGrid_aux_rows comp.1
  have wall (y) (hy : y ∈ H.vertices \ H.rim) : G.reaches H.rimᶜ univ x y := by
    obtain ⟨hv,ho⟩ := hy
    rcases hv with ⟨p,rfl⟩|hs
    · exact orig p ((deepDiskOrApexGrid_aux_clear p).mp ho)
    obtain ⟨e,hi⟩ := mem_iUnion.mp hs
    have n : ¬deepDiskOrApexGrid_aux_side e.val := fun a ↦ ho (.inr ⟨e,hi,a⟩)
    have near : ¬deepDiskOrApexGrid_aux_border e.val.val.1 ∨ ¬deepDiskOrApexGrid_aux_border e.val.val.2 := by
      have hh := comp.1.1
      have s := e.val.property
      have a := e.val.val.1.property
      have b := e.val.val.2.property
      simp only [deepDiskOrApexGrid_aux_side,deepDiskOrApexGrid_aux_border,Prod.ext_iff] at s n a b ⊢
      omega
    obtain ⟨j,rfl⟩ := hi.1
    suffices ∃ i, G.reaches H.rimᶜ univ x ((H.route e).v i) by
      obtain ⟨i,walk⟩ := this
      exact deepDiskOrApexGrid_aux_then walk (deepDiskOrApexGrid_aux_run (H.route e) i j walk.2.1 ho (deepDiskOrApexGrid_aux_inner e n))
    rcases near with a|b
    · exact ⟨0,by rw [(H.ends e).1]; exact orig _ a⟩
    exact ⟨Fin.last _,by rw [(H.ends e).2]; exact orig _ b⟩
  have all (y) (hy : y ∉ H.rim) : G.reaches H.rimᶜ univ x y := by
    have mem : y ∈ H.compass univ := comp.2.symm.subset (mem_univ _)
    obtain ⟨z,hz,h⟩ := mem.resolve_left hy
    exact deepDiskOrApexGrid_aux_then (wall z hz) h
  exact ⟨⟨x,hx⟩,fun u hu v hv ↦ deepDiskOrApexGrid_aux_then (deepDiskOrApexGrid_aux_rev (all _ hu)) (all _ hv)⟩

private theorem deepDiskOrApexGrid_aux_delete (comp : isCompass H) :
    Deep.Connected ((deepDiskOrApexGrid_aux_on G univ univ).deleteVerts (deepDiskOrApexGrid_aux_wall H comp.1).C) := by
  rw [deepDiskOrApexGrid_aux_rim]
  obtain ⟨⟨v,hv⟩,join⟩ := deepDiskOrApexGrid_aux_connected comp
  refine ⟨⟨v,trivial,hv⟩,?_⟩
  intro x hx y hy
  obtain ⟨P,ends,vs,_⟩ := findingRuralCompassWithApex_aux_path (join x hx.2 y hy.2)
  refine ⟨⟨P.len,P.v,P.e,fun i ↦ ⟨trivial,vs (mem_range_self _)⟩,?_⟩,ends⟩
  intro i
  exact (_root_.Graph.deleteVerts_isLink _ _).mpr
    ⟨deepDiskOrApexGrid_aux_link.mpr ⟨trivial,trivial,trivial,P.step i⟩,vs (mem_range_self _),vs (mem_range_self _)⟩

end

section

open Set

variable {H : Wall G (h+1)} {c : Fin 4 → U} {Z : Flaps U E}

def deepDiskOrApexGrid_aux_compass [Fintype U] [Fintype E] (comp : isCompass H) (Z : Flaps U E) :
    Deep.Compass U E (Fin Z.count) where
  K := deepDiskOrApexGrid_aux_on G univ univ
  finiteVertices := toFinite _
  finiteEdges := toFinite _
  H := deepDiskOrApexGrid_aux_wall H comp.1
  component := deepDiskOrApexGrid_aux_delete comp
  flap i := deepDiskOrApexGrid_aux_on G (Z.verts i) (Z.edges i)

private theorem deepDiskOrApexGrid_aux_rural [Fintype U] [Fintype E] (comp : isCompass H)
    (hc : H.corners c) (hr : rural G c Z) : (deepDiskOrApexGrid_aux_compass comp Z).Rural := by
  obtain ⟨⟨vs,es,dis,inj,inter,valid⟩,drawing⟩ := hr
  let R := deepDiskOrApexGrid_aux_compass comp Z
  have edges (i) : (R.flap i).edgeSet = Z.edges i := deepDiskOrApexGrid_aux_edges (valid i).1
  have corners : R.H.corner = c := deepDiskOrApexGrid_aux_corners comp.1 hc
  have nodes : R.nd = Z.nodes G c := by
    funext i
    ext x
    simp only [Deep.Compass.nd,mem_ofPred_eq,corners,edges,Flaps.nodes,mem_inter_iff,
      mem_union,mem_image,mem_compl_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro (h|⟨e,he,y,hy⟩)
      · exact .inl (.inl h)
      rcases (deepDiskOrApexGrid_aux_link.mp hy).2.2.2 with ⟨a,_⟩|⟨_,b⟩
      · exact .inl (.inr ⟨e,he,a⟩)
      exact .inr ⟨e,he,b⟩
    rintro ((h|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · exact .inl h
    · exact .inr ⟨e,he,G.head e,deepDiskOrApexGrid_aux_link.mpr ⟨trivial,trivial,trivial,.inl ⟨rfl,rfl⟩⟩⟩
    exact .inr ⟨e,he,G.tail e,deepDiskOrApexGrid_aux_link.mpr ⟨trivial,trivial,trivial,.inr ⟨rfl,rfl⟩⟩⟩
  change R.Rural
  refine ⟨fun i ↦ ⟨subset_univ _,fun _ _ _ h ↦ ⟨trivial,trivial,trivial,h.2.2.2⟩⟩,
    vs.symm.subset,?_,?_,?_,nodes.symm ▸ inj,?_,?_,?_,?_,?_⟩
  · simp only [edges,es,subset_univ]
  · intro i j ne
    rw [edges,edges]
    exact dis ne
  · intro i j ne
    rw [nodes]
    exact inter i j ne
  · intro i
    rw [nodes]
    exact (valid i).2.1
  · intro i
    rw [edges]
    exact (valid i).2.2.1
  · intro i
    rw [nodes,corners]
    obtain ⟨P,d,h⟩ := (valid i).2.2.2.1
    refine ⟨fun x ↦ deepDiskOrApexGrid_aux_path (P x) (subset_univ _) (subset_univ _),?_,d⟩
    intro x
    obtain ⟨j,a,b⟩ := h x
    exact ⟨a,j,b.symm⟩
  · intro i
    rw [nodes]
    intro x hx y hy ne
    obtain ⟨P,a,s,d⟩ := (valid i).2.2.2.2 x hx y hy ne
    exact ⟨deepDiskOrApexGrid_aux_path P (deepDiskOrApexGrid_aux_flap (valid i).1 hx.1 a s) s,a.1,a.2,d⟩
  rw [← nodes,← corners] at drawing
  obtain ⟨mem,L,s,o⟩ := drawing
  exact deepDiskOrApexGrid_aux_draw R L mem s o

end

section

open Set

variable {X : Type} {V : BinarySpace X} {H : Wall G (h+1)} {c : Fin 4 → U} {Z : Flaps U E}

-- The three coordinate blocks of Appendix D.8, in their original labelling.
theorem deepDiskOrApexGrid_aux_convert [Fintype U] [Fintype E] [Fintype I] [Fintype F]
    (comp : isCompass H) (hc : H.corners c) (hr : rural G c Z)
    (v : I → U) (l : (E ⊕ I) ⊕ F ≃ X)
    (ex : extraReadings V (addApex G v) (insert none (some '' H.rim)) l) :
    ∃ R : Deep.RuralCompass U E (Fin Z.count), R.toCompass = deepDiskOrApexGrid_aux_compass comp Z ∧
      range (fun i ↦ (R.apexEnd i).val) = range v ∧
      ∃ q : ↥R.K.edgeSet ⊕ Fin R.apexEdges ⊕ Fin R.extras ≃ X,
        (∀ e, q (.inl e) = l (.inl (.inl e.val))) ∧ R.V = V.map (read (ZMod 2) q) := by
  obtain ⟨M,VF,locality,zero,spec⟩ := ex
  let C := deepDiskOrApexGrid_aux_compass comp Z
  let i := (Fintype.equivFin I).symm
  let j := (Fintype.equivFin F).symm
  let e : ↥C.K.edgeSet ≃ E := {
    toFun := Subtype.val
    invFun := fun a ↦ ⟨a,G.tail a,G.head a,trivial,trivial,trivial,rfl⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  let q := (Equiv.sumCongr e (Equiv.sumCongr i j)).trans
    ((Equiv.sumAssoc E I F).symm.trans l)
  let N := (read (ZMod 2) j).comp M
  let T := VF.map (read (ZMod 2) j)
  let W := V.map (read (ZMod 2) q)
  let u (a) : ↥C.K.vertexSet := ⟨v (i a),trivial⟩
  have loc (a b : Bits (Option U)) (h : a none = b none)
      (k : ∀ x ∈ C.H.C, a (some x) = b (some x)) :
      N a = N b := by
    change ∀ x ∈ (deepDiskOrApexGrid_aux_wall H comp.1).C, _ at k
    rw [deepDiskOrApexGrid_aux_rim] at k
    apply congrArg (read (ZMod 2) j)
    apply locality
    rintro x (rfl|⟨y,hy,rfl⟩)
    · exact h
    exact k _ hy
  have swap (a b : ZMod 2) : a - b = b - a := by
    simp only [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  suffices s : ∀ y, y ∈ W ↔ ∃ (a : Bits (Option U)) (z : Bits (Fin (Fintype.card F))), z ∈ T ∧
      (∀ e : ↥C.K.edgeSet, ∀ x x', C.K.IsLink e.val x x' →
        y (.inl e) = a (some x) - a (some x')) ∧
      (∀ r, y (.inr (.inl r)) = a none - a (some (u r).val)) ∧
      (∀ r, y (.inr (.inr r)) = N a r + z r) by
    let R : Deep.RuralCompass U E (Fin Z.count) :=
      ⟨C,deepDiskOrApexGrid_aux_rural comp hc hr,_,u,_,N,loc,fun c ↦ by simp [N,zero],T,W,s⟩
    refine ⟨R,rfl,?_,q,fun _ ↦ rfl,rfl⟩
    exact Subset.antisymm (by rintro _ ⟨a,rfl⟩; exact ⟨i a,rfl⟩) (by
      rintro _ ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := i.surjective a
      exact ⟨b,rfl⟩)
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,h⟩ := (spec x).mp hx
    refine ⟨a,_,⟨_,h,rfl⟩,?_,?_,?_⟩
    · intro b w w' hb
      change x (l (.inl (.inl b.val))) = _
      rw [ha]
      change a (some (G.head b.val)) - a (some (G.tail b.val)) = _
      rcases (deepDiskOrApexGrid_aux_link.mp hb).2.2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂,swap]
      rw [h₁,h₂]
    · intro b
      exact (ha (.inr (i b))).trans (swap _ _)
    intro r
    exact (add_sub_cancel _ _).symm
  rintro ⟨a,_,⟨z,hz,rfl⟩,ha,hi,hj⟩
  let x := y ∘ q.symm
  have val (d) : x (q d) = y d := congrArg y (q.symm_apply_apply d)
  refine ⟨x,(spec x).mpr ⟨a,?_,?_⟩,funext val⟩
  · rintro (b|b)
    · exact (val (.inl (e.symm b))).trans
        (ha _ (G.head b) (G.tail b) (deepDiskOrApexGrid_aux_link.mpr ⟨trivial,trivial,trivial,.inr ⟨rfl,rfl⟩⟩))
    obtain ⟨r,rfl⟩ := i.surjective b
    exact (val (.inr (.inl r))).trans ((hi r).trans (swap _ _))
  have eq : (fun f ↦ x (l (.inr f)) - M a f) = z := by
    funext f
    obtain ⟨r,rfl⟩ := j.surjective f
    exact sub_eq_iff_eq_add'.mpr ((val (.inr (.inr r))).trans (hj r))
  rw [eq]
  exact hz

end
end GroupOptimization.DeltaModularIP.Disk

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep Relation Set
open PlaneWall (Sphere)

variable {α β ι : Type}

variable {R : RuralCompass α β ι} {t : ℤ}

private lemma deepDiskOrApexGrid_aux_wall (R : RuralCompass α β ι) (F : α → Prop)
    (start : F (R.H.corner 0))
    (step : ∀ x ∈ R.H.C, ∀ y ∈ R.H.C, R.K.Adj x y → F x → F y) :
    ∀ v ∈ R.H.C, F v := by
  let H := R.H
  let h := H.h
  have height : 2 ≤ h := H.height
  let X := R.K.induce H.C
  have along {x y} (w : ReflTransGen X.Adj x y) (hx : F x) : F y := by
    induction w with
    | refl => exact hx
    | tail _ e ih =>
      obtain ⟨a, ha, u, v⟩ := e
      exact step _ u _ v ha.adj ih
  have path (e : WallEdge h) (per : e.OnPerimeter) (i) :
      ReflTransGen X.Adj (H.point e.p) ((H.path e).vertex i) := by
    have mem (j) : (H.path e).vertex j ∈ H.C :=
      Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨per, j, rfl⟩⟩
    rw [← (H.ends e).1]
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨_, (H.path e).follows i, mem _, mem _⟩
  have edge (e : WallEdge h) (per : e.OnPerimeter) : F (H.point e.p) ↔ F (H.point e.q) := by
    have w := path e per (Fin.last _)
    change ReflTransGen X.Adj _ (H.path e).last at w
    rw [(H.ends e).2] at w
    exact ⟨along w, along (GridPathFacts.rev w)⟩
  have row (x y) (hw : (x,y) ∈ wallPoints h) (hy : y = 0 ∨ y = h) :
      (y = h → F (H.point (0,h))) → F (H.point (x,y)) := by
    intro upper
    let a := if y = 0 then 1 else 0
    have ha : a ≤ x := by
      simp [wallPoints, Prod.ext_iff] at hw
      unfold a
      split <;> omega
    induction x, ha using Nat.le_induction with
    | base =>
      rcases hy with rfl | rfl
      · exact start
      simp only [a, ite_eq_right (show h ≠ 0 by omega)]
      exact upper rfl
    | succ x hx ih =>
      have mid : (x,y) ∈ wallPoints h := by
        simp [wallPoints, Prod.ext_iff] at hw ⊢
        unfold a at hx
        split at hx <;> omega
      let e : WallEdge h := ⟨(x,y), (x+1,y), mid, hw, .inl rfl⟩
      exact (edge e (.inl ⟨rfl,hy⟩)).mp (ih mid)
  have band (l y : ℕ) (hl : l = 0 ∨ l = 2*h) (hy : y < h) :
      ∀ x, (x = l ∨ x = l+1) → (x,y) ∈ wallPoints h → F (H.point (x,y)) := by
    induction y with
    | zero => exact fun x _ hw ↦ row x 0 hw (.inl rfl) (by intro e; omega)
    | succ y ih =>
      obtain ⟨z, hz, odd⟩ : ∃ z, (z = l ∨ z = l+1) ∧ Odd (z+y) := by
        by_cases e : (l+y)%2 = 0
        · exact ⟨_, Or.inr rfl, ⟨(l+y)/2, by omega⟩⟩
        exact ⟨_, Or.inl rfl, ⟨(l+y)/2, by omega⟩⟩
      have start : (z,y) ∈ wallPoints h := by
        obtain ⟨k,hk⟩ := odd
        simp [wallPoints, Prod.ext_iff]
        omega
      have next (w) (hw : w = l ∨ w = l+1) : (w,y+1) ∈ wallPoints h := by
        simp [wallPoints, Prod.ext_iff]
        omega
      let e : WallEdge h := ⟨(z,y), (z,y+1), start, next _ hz, .inr ⟨rfl, odd⟩⟩
      have atZ : F (H.point (z,y+1)) := (edge e (by
        simp only [e, WallEdge.OnPerimeter]; omega)).mp (ih (by omega) z hz start)
      let f : WallEdge h := ⟨(l,y+1), (l+1,y+1), next _ (.inl rfl),
        next _ (.inr rfl), .inl rfl⟩
      have both : F (H.point (l,y+1)) ↔ F (H.point (l+1,y+1)) :=
        edge f (by simp only [f, WallEdge.OnPerimeter]; omega)
      rintro x (rfl | rfl) _
      all_goals rcases hz with rfl | rfl <;> tauto
  have top : F (H.point (0,h)) := by
    have odd : Odd (0 + (h-1)) := by
      have ev : Even h := H.even
      rw [Nat.even_iff] at ev
      rw [Nat.odd_iff]
      omega
    have a : (0,h-1) ∈ wallPoints h := by simp [wallPoints,Prod.ext_iff]; omega
    have b : (0,h) ∈ wallPoints h := by simp [wallPoints,Prod.ext_iff]; omega
    let e : WallEdge h := ⟨_,_,a,b,.inr ⟨Prod.ext rfl (by dsimp; omega),odd⟩⟩
    exact (edge e (.inr (.inl (by simp [e])))).mp (band 0 _ (.inl rfl)
      (by omega) 0 (.inl rfl) a)
  intro v hv
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
  obtain ⟨per, i, rfl⟩ := Set.mem_iUnion.mp he
  refine along (path e per i) ?_
  change F (H.point (e.p.1,e.p.2))
  have he : e.p ∈ wallPoints h := e.start
  by_cases hy : e.p.2 = 0 ∨ e.p.2 = h
  · exact row _ _ he hy (fun _ ↦ top)
  have xmax := he.1
  have ymax := he.2.1
  have link := e.step
  simp only [WallEdge.OnPerimeter, Prod.ext_iff] at per link
  have same : R.H.h = h := rfl
  by_cases l : e.p.1 ≤ 1
  · exact band 0 e.p.2 (.inl rfl) (by omega) e.p.1 (by omega) he
  exact band (2*h) e.p.2 (.inr rfl) (by omega) e.p.1 (by omega) he

private lemma deepDiskOrApexGrid_aux_rimPath (R : RuralCompass α β ι) (x) (hx : x ∈ R.H.C) :
    ∃ P : GraphPath R.K, P.first = x ∧ P.last = R.H.corner 0 ∧ P.vertices ⊆ R.H.C := by
  let J := R.K.induce R.H.C
  have w : ReflTransGen J.Adj (R.H.corner 0) x :=
    deepDiskOrApexGrid_aux_wall R (ReflTransGen J.Adj (R.H.corner 0)) .refl (by
      rintro a ha b hb ⟨e,he⟩ p
      exact p.tail ⟨e,he,ha,hb⟩) _ hx
  obtain ⟨P,a,b⟩ := GridPathFacts.path (G := J) hx (GridPathFacts.rev w)
  have sub : J ≤ R.K := by
    apply Graph.induce_le
    intro v hv
    obtain ⟨e,_,i,rfl⟩ := mem_iUnion₂.mp hv
    exact (R.H.path e).mem i
  exact ⟨⟨P.length,P.vertex,P.edge,fun i ↦ sub.1 (P.mem i),
    fun i ↦ sub.2 (P.follows i)⟩,a,b,by rintro _ ⟨i,rfl⟩; exact P.mem i⟩

private lemma deepDiskOrApexGrid_aux_avoid (M : GridModel R t) (S : Square) :
    Disjoint R.H.C (M.Q S).vertexSet := by
  apply disjoint_left.mpr
  intro x hx hq
  have node := (GridPathFacts.sub M S).1 hq
  have avoid (q) (m : x ∈ (M.Y q).vertexSet) := disjoint_left.mp (M.nodeAvoids q) m ⟨hx,node⟩
  obtain ⟨e,h,inc⟩ := hq
  rcases h with ⟨l,_,_,rfl⟩|⟨q,_,_,_,P,_,_,i,rfl⟩
  · obtain ⟨a,ha,b,hb,s⟩ := M.nodeJoins l
    rcases inc.eq_or_eq_of_isLink s with h|h
    · exact avoid _ (h.symm ▸ ha)
    exact avoid _ (h.symm ▸ hb)
  rcases inc.eq_or_eq_of_isLink ((P.follows i).mono (M.nodeSubgraph q)) with h|h
  · exact avoid q (h.symm ▸ P.mem _)
  exact avoid q (h.symm ▸ P.mem _)

private lemma deepDiskOrApexGrid_aux_outside (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (ht : t = ((R.H.h : ℤ) - 20) / 40) (M : GridModel R t) (S : Square) (valid : S.Valid t)
    (out : D.pos (R.H.corner 0) ∉ M.disk D S) :
    R.H.C ∩ R.nodes ⊆ nodesIn D (M.disk D S)ᶜ := by
  rintro x ⟨hx,hn⟩
  refine ⟨hn,fun hin ↦ ?_⟩
  have dis := deepDiskOrApexGrid_aux_avoid M S
  have inner : D.pos x ∈ interior (M.disk D S) := by
    by_contra no
    exact disjoint_left.mp dis hx (GridPathFacts.vertex D (GridPathFacts.sub M S) hn
      ((squareCycles R D hD t ht M S valid).2.1.1.subset ⟨subset_closure hin,no⟩))
  obtain ⟨P,a,b,p⟩ := deepDiskOrApexGrid_aux_rimPath R _ hx
  have node := (flapsAndNodes R).2.2.2.1 (mem_range_self 0)
  obtain ⟨z,hz,m⟩ := separationInTheCompass R D hD t ht M S valid P
    (a.symm ▸ Or.inl ⟨hn,inner⟩) (b.symm ▸ Or.inl ⟨node,out⟩)
  exact disjoint_left.mp dis (p hz) m

lemma deepDiskOrApexGrid_aux_squares (R : RuralCompass α β ι) (large : 420 ≤ R.H.h) :
    Nonempty (WorkingSquares R) := by
  let t := ((R.H.h : ℤ) - 20) / 40
  have ht : 10 ≤ t := by unfold t; omega
  obtain ⟨M⟩ := gridInTheNodeGraph R
  obtain ⟨D,hD⟩ := drawingTheNodeGraph R
  let s := workingSide t
  let A : Square := ⟨2,2,s⟩
  let B : Square := ⟨4+s,2,s⟩
  have ha : A.Valid t := by
    simp only [A,s,workingSide,Square.Valid,Square.points,subset_def,mem_Icc,Prod.le_def]
    exact ⟨by omega,fun _ _ ↦ by omega⟩
  have hb : B.Valid t := by
    simp only [B,s,workingSide,Square.Valid,Square.points,subset_def,mem_Icc,Prod.le_def]
    exact ⟨by omega,fun _ _ ↦ by omega⟩
  have apart : Disjoint B.points A.points := by
    simp only [A,B,Square.points,disjoint_left,mem_Icc,Prod.le_def]
    exact fun _ _ _ ↦ by omega
  have dis := ((squareCycles R D hD t rfl M A ha).2.2.1 B hb).2 apart
  by_cases h : D.pos (R.H.corner 0) ∈ M.disk D A
  · exact ⟨⟨t,rfl,ht,M,D,hD,B,A,.inr ⟨rfl,rfl⟩,
      deepDiskOrApexGrid_aux_outside D hD rfl M B hb (disjoint_right.mp dis h)⟩⟩
  exact ⟨⟨t,rfl,ht,M,D,hD,A,B,.inl ⟨rfl,rfl⟩,deepDiskOrApexGrid_aux_outside D hD rfl M A ha h⟩⟩

def deepDiskOrApexGrid_aux_clean (W : WorkingSquares R) (S : Square) :=
  ∀ A, (R.nd A ∩ nodesIn W.D (W.M.disk W.D S)).Nonempty →
    ∀ i, (R.apexEnd i).val ∉ (R.flap A).vertexSet

-- Select the two cases at a prescribed depth.
private lemma deepDiskOrApexGrid_aux_cases (W : WorkingSquares R) (n : ℕ) (hn : 1 ≤ n)
    (room : (n : ℤ) * (5 * n + 8 + 30) + 14 ≤ workingSide W.t) :
    (∃ S, W.Working S ∧ 5 * (n : ℤ) + 8 ≤ S.s ∧ deepDiskOrApexGrid_aux_clean W S) ∨
      ∃ B : CaseB W, n ≤ B.n := by
  by_cases clean : ∃ S, W.Working S ∧ 5 * (n : ℤ) + 8 ≤ S.s ∧ deepDiskOrApexGrid_aux_clean W S
  · exact .inl clean
  right
  let τ := 5*n + 8
  have near : ∀ S, W.Working S → (τ : ℤ) ≤ S.s →
      ∃ A, (R.nd A ∩ nodesIn W.D (W.M.disk W.D S)).Nonempty ∧
        ∃ e, (R.apexEnd e).val ∈ (R.flap A).vertexSet := by
    intro S valid big
    by_contra! none
    exact clean ⟨S,valid,by unfold τ at big; omega,none⟩
  have value : W.w.s = workingSide W.t := by
    have h := W.choice
    dsimp only at h
    rcases h with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
  let a : ℤ := τ + (30 : ℤ)
  have pos : 0 < a := by unfold a; omega
  let m := ((W.w.s - 14) / a).toNat
  have eq (i : ℕ) : (i : ℤ) ≤ (W.w.s - 14) / a ↔ (i : ℤ)*a+14 ≤ W.w.s := by
    rw [Int.le_ediv_iff_mul_le pos]
    omega
  have low := (eq n).mpr (by rw [value]; unfold a τ; push_cast; exact room)
  have great : IsGreatest {i : ℕ | (i : ℤ) * (τ + 30) + 14 ≤ W.w.s} m := by
    refine ⟨(eq m).mp (by unfold m; omega),fun i hi ↦ ?_⟩
    have := (eq i).mpr hi
    unfold m
    omega
  have high : n ≤ m := by unfold m; omega
  exact ⟨⟨τ,by unfold τ; omega,near,m,hn.trans high,great⟩,high⟩

theorem deepDiskOrApexGrid_aux_minor (W : WorkingSquares R) (S : Square) (valid : S.Valid W.t)
    (n : ℕ) (sz : (n : ℤ) ≤ S.s) (Y : Set (NodeEdge α ι))
    (a b : Y → α) (he : ∀ e, R.nodeGraph.IsLink e.val (a e) (b e))
    (keep : ∀ e ∈ R.nodeGraph.edgeSet, W.D.edge e ⊆ W.M.region W.D S.points → e ∈ Y) :
    HasGridMinor a b n := by
  have bridge (l : GridLink W.t) (h : l.q.val ∈ S.points) (h' : l.q'.val ∈ S.points) :
      ∃ e : Y,
        (a e ∈ (W.M.Y l.q).vertexSet ∧ b e ∈ (W.M.Y l.q').vertexSet) ∨
        (a e ∈ (W.M.Y l.q').vertexSet ∧ b e ∈ (W.M.Y l.q).vertexSet) := by
    obtain ⟨x,hx,y,hy,g⟩ := W.M.nodeJoins l
    let e : Y := ⟨_,keep _ g.edge_mem (fun _ z ↦ .inr
      (mem_iUnion.mpr ⟨l,mem_iUnion₂.mpr ⟨h,h',z⟩⟩))⟩
    refine ⟨e,?_⟩
    rcases (he e).eq_and_eq_or_eq_and_eq g with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨l.symm ▸ hx,r.symm ▸ hy⟩
    exact .inr ⟨l.symm ▸ hy,r.symm ▸ hx⟩
  let shift (v : GridVertex n) : ℤ × ℤ := (S.i + v.1.val, S.j + v.2.val)
  have fit (v : GridVertex n) : shift v ∈ S.points := by
    have h₁ := v.1.isLt
    have h₂ := v.2.isLt
    simp only [shift,Square.points,mem_Icc,Prod.le_def]
    omega
  let q (v : GridVertex n) : Index W.t := ⟨shift v, by
    have := valid.2 (fit v)
    simp only [mem_Icc,Prod.le_def] at this ⊢
    omega⟩
  have inj : Function.Injective q := by
    intro v u eq
    have e : shift v = shift u := congrArg Subtype.val eq
    simpa [shift,Prod.ext_iff,Fin.ext_iff] using e
  refine ⟨fun v ↦ (W.M.Y (q v)).vertexSet,?_,fun v ↦ (W.M.trees _).1.1,?_,?_⟩
  · intro i j x hi hj
    by_contra ne
    exact disjoint_left.mp (W.M.nodeDisjoint (inj.ne ne)) hi hj
  · intro v c hc x hx y hy
    obtain ⟨P,rfl,rfl⟩ := ((W.M.trees (q v)).1.2 x hx y hy).exists
    apply GridPathFacts.along P (fun z ↦ c P.first = c z) rfl _
    intro i h
    have f := (P.follows i).mono (W.M.nodeSubgraph _)
    let e : Y := ⟨_,keep _ f.edge_mem (fun _ z ↦ .inl
      (mem_iUnion₂.mpr ⟨q v,fit v,.inr (mem_iUnion₂.mpr ⟨_,(P.follows i).edge_mem,z⟩)⟩))⟩
    apply h.trans
    rcases (he e).eq_and_eq_or_eq_and_eq f with ⟨l,r⟩|⟨l,r⟩
    · rw [← l,← r]
      exact hc e (l.symm ▸ P.mem _) (r.symm ▸ P.mem _)
    rw [← l,← r]
    exact (hc e (l.symm ▸ P.mem _) (r.symm ▸ P.mem _)).symm
  intro e
  let l : GridLink W.t := ⟨q (Deep.start n e),q (Deep.finish n e),by
    cases e with
    | inl e =>
      left
      simp [q,shift,Deep.start,Deep.finish,Disk.grid,add_assoc]
    | inr e =>
      right
      simp [q,shift,Deep.start,Deep.finish,Disk.grid,add_assoc]⟩
  exact bridge l (fit _) (fit _)

end GroupOptimization.DeltaModularIP

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set

def deepDiskOrApexGrid_aux_size (w : ℕ) := 23*(w+1)

def deepDiskOrApexGrid_aux_result {X : Type} [Fintype X] (V : BinarySpace X) (w : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (D : Compression X Y) (W : BinarySpace Y)
    (S : Set Y) (n : ℕ),
    deepDiskOrApexGrid_aux_size w ≤ n ∧ (∀ j, w < branchWidth (proj V {e | D.tag e ≠ some j})) ∧
    D.Realizes V W ∧ (DeepDisk W S n ∨ ApexGrid W S n) ∧
    w < branchWidth (proj W S) ∧ w < branchWidth (proj W Sᶜ)

theorem deepDiskOrApexGrid_aux_noDevices {X : Type} [Fintype X] {V : BinarySpace X} {S : Set X}
    {w : ℕ} (a : ApexGrid V S n) (hn : deepDiskOrApexGrid_aux_size w ≤ n)
    (inner : w < branchWidth (proj V S)) (outer : w < branchWidth (proj V Sᶜ)) :
    deepDiskOrApexGrid_aux_result V w := by
  let D : Compression X X := {
    count := 0
    tag := fun _ ↦ none
    device := fun i ↦ Fin.elim0 i
    coord := {
      toFun := Sum.elim Subtype.val (fun s ↦ Fin.elim0 s.1)
      invFun := fun e ↦ .inl ⟨e,rfl⟩
      left_inv := by rintro (e|⟨i,_⟩); · rfl
                     exact Fin.elim0 i
      right_inv := fun _ ↦ rfl } }
  refine ⟨X,inferInstance,D,V,S,n,hn,fun i ↦ Fin.elim0 i,?_,.inr a,inner,outer⟩
  refine ⟨fun _ _ i ↦ Fin.elim0 i,fun x ↦ ⟨fun hx ↦ ⟨x,hx,fun _ ↦ rfl,fun i ↦ Fin.elim0 i⟩,?_⟩⟩
  rintro ⟨y,hy,h,_⟩
  have eq : y = x := funext fun e ↦ h ⟨e,rfl⟩
  exact eq ▸ hy

def deepDiskOrApexGrid_aux_layout {R : Deep.RuralCompass U E I}
    (W : Deep.WorkingSquares R) (w : ℕ) : Prop :=
  (∃ S, W.Working S ∧ 5 * (deepDiskOrApexGrid_aux_size w : ℤ) + 8 ≤ S.s ∧ deepDiskOrApexGrid_aux_clean W S) ∨
    ∃ B : Deep.CaseB W, deepDiskOrApexGrid_aux_size w ≤ B.n

def deepDiskOrApexGrid_aux_threshold (w : ℕ) :=
  let n := deepDiskOrApexGrid_aux_size w
  80 * (n * (5*n + 38) + 14) + 260

theorem deepDiskOrApexGrid_aux_large (w : ℕ) (hh : deepDiskOrApexGrid_aux_threshold w ≤ h)
    (R : Deep.RuralCompass U E I) (eq : R.H.h = h) (W : Deep.WorkingSquares R) :
    deepDiskOrApexGrid_aux_layout W w := by
  let n := deepDiskOrApexGrid_aux_size w
  let a : ℕ := n * (5*n + 8 + 30) + 14
  have bound : 80*a + 260 ≤ h := hh
  apply deepDiskOrApexGrid_aux_cases W n (by unfold n deepDiskOrApexGrid_aux_size; omega)
  rw [W.height,eq]
  have q : (a : ℤ) ≤ Deep.workingSide (((h : ℤ) - 20) / 40) := by
    unfold Deep.workingSide
    omega
  unfold a at q
  push_cast at q
  exact q

end

section

open Set

variable {X : Type} [Fintype X] {V : BinarySpace X}

theorem deepDiskOrApexGrid_aux_width [Fintype U] (V : BinarySpace X) (q : E ↪ X)
    (a b : E → U) (w k : ℕ) (large : deepDiskOrApexGrid_aux_size w ≤ k+1) (grid : Deep.HasGridMinor a b k)
    (project : ∀ x ∈ V, ∃ p : Bits U, ∀ e, x (q e) = p (a e) + p (b e))
    (lift : ∀ p : Bits U, ∃ x ∈ V, ∀ e, x (q e) = p (a e) + p (b e))
    (S : Set X) (sub : ∀ e, q e ∈ S) : w < branchWidth (proj V S) := by
  let r := Equiv.ofInjective q q.injective
  let u := a ∘ r.symm
  let v := b ∘ r.symm
  have eq : proj V (range q) = Deep.cut u v := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨p,hp⟩ := project x hx
      refine ⟨p,?_⟩
      funext e
      obtain ⟨i,rfl⟩ := r.surjective e
      change p (a (r.symm (r i))) + p (b (r.symm (r i))) = x (q i)
      rw [r.symm_apply_apply,hp]
    rintro _ ⟨p,rfl⟩
    obtain ⟨x,hx,h⟩ := lift p
    refine ⟨x,hx,?_⟩
    funext e
    obtain ⟨i,rfl⟩ := r.surjective e
    change x (q i) = p (a (r.symm (r i))) + p (b (r.symm (r i)))
    rw [r.symm_apply_apply,h]
  have minor : Deep.HasGridMinor u v k := by
    obtain ⟨B,dis,ne,conn,links⟩ := grid
    refine ⟨B,dis,ne,fun i c h ↦ conn i c (fun e ↦ ?_),?_⟩
    · simpa only [u,v,comp_apply,r.symm_apply_apply] using h (r e)
    intro e
    obtain ⟨f,hf⟩ := links e
    refine ⟨r f,?_⟩
    simpa only [u,v,comp_apply,r.symm_apply_apply] using hf
  have hn : 23*((w : ℝ) + 1) ≤ ((k+1 : ℕ) : ℝ) := by
    unfold deepDiskOrApexGrid_aux_size at large
    exact_mod_cast large
  have gt := (widthOfGrids w (k+1) (by positivity) hn).2 V (range q) u v eq minor S
    (range_subset_iff.mpr sub)
  exact_mod_cast gt

end

section

open Set

variable {X : Type} {R : Deep.RuralCompass U E I}

abbrev deepDiskOrApexGrid_aux_coords (R : Deep.RuralCompass U E I) :=
  ↥R.K.edgeSet ⊕ Fin R.apexEdges ⊕ Fin R.extras

def deepDiskOrApexGrid_aux_letters (R : Deep.RuralCompass U E I) (a : Bits (Option U))
    (z : Bits (Fin R.extras)) : Bits (deepDiskOrApexGrid_aux_coords R) :=
  Sum.elim (fun e ↦
    let h := _root_.Graph.exists_isLink_of_mem_edgeSet e.property
    a (some h.choose) - a (some h.choose_spec.choose))
    (Sum.elim (fun i ↦ a none - a (some (R.apexEnd i).val)) (R.M a + z))

theorem deepDiskOrApexGrid_aux_readEq (a : Bits (Option U)) (z : Bits (Fin R.extras))
    (e : ↥R.K.edgeSet) (u v : U) (h : R.K.IsLink e.val u v) :
    deepDiskOrApexGrid_aux_letters R a z (.inl e) = a (some u) + a (some v) := by
  let H := _root_.Graph.exists_isLink_of_mem_edgeSet e.property
  change a (some H.choose) - a (some H.choose_spec.choose) = _
  rcases H.choose_spec.choose_spec.eq_and_eq_or_eq_and_eq h with ⟨p,q⟩|⟨p,q⟩ <;>
    rw [q,p] <;> simp only [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

theorem deepDiskOrApexGrid_aux_read (V : BinarySpace X) (q : deepDiskOrApexGrid_aux_coords R ≃ X)
    (eq : R.V = V.map (read (ZMod 2) q)) (x : Bits X) :
    x ∈ V ↔ ∃ a z, z ∈ R.VF ∧ (∀ e, x (q e) = deepDiskOrApexGrid_aux_letters R a z e) := by
  have mem : x ∈ V ↔ read (ZMod 2) q x ∈ R.V := by
    rw [eq]
    refine ⟨fun h ↦ ⟨_,h,rfl⟩,?_⟩
    rintro ⟨y,hy,h⟩
    have same : y = x := funext fun e ↦ by
      obtain ⟨i,rfl⟩ := q.surjective e
      exact congrFun h i
    exact same ▸ hy
  rw [mem,R.space]
  constructor
  · rintro ⟨a,z,hz,ordinary,apex,extra⟩
    refine ⟨a,z,hz,?_⟩
    rintro (e|i|j)
    · obtain ⟨u,v,h⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet e.property
      rw [deepDiskOrApexGrid_aux_readEq a z e u v h]
      simpa only [sub_eq_add_neg,CharTwo.neg_eq,read,LinearMap.coe_mk,AddHom.coe_mk,
        comp_apply] using ordinary e u v h
    · exact apex i
    exact extra j
  rintro ⟨a,z,hz,h⟩
  refine ⟨a,z,hz,?_,fun i ↦ h (.inr (.inl i)),fun j ↦ h (.inr (.inr j))⟩
  intro e u v he
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact (h (.inl e)).trans (deepDiskOrApexGrid_aux_readEq a z e _ _ he)

theorem deepDiskOrApexGrid_aux_reserved [Fintype X] [Fintype U] (W : Deep.WorkingSquares R)
    (V : BinarySpace X) (q : deepDiskOrApexGrid_aux_coords R ≃ X) (eq : R.V = V.map (read (ZMod 2) q))
    (w : ℕ) (large : deepDiskOrApexGrid_aux_size w ≤ (Deep.workingSide W.t).toNat + 1)
    (S : Set X) (sub : ∀ e : ↥R.K.edgeSet, e.val ∈ W.reserved.edgeSet → q (.inl e) ∈ S) :
    w < branchWidth (proj V S) := by
  obtain ⟨⟨a,b,ends,model⟩,_⟩ := reservedGrid W
  have incl : W.reserved ≤ R.K := by
    refine le_trans (_root_.Graph.induce_le ?_) _root_.Graph.restrict_le
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact (W.M.subgraph _).1 hi
  let t := Set.inclusion (_root_.Graph.IsSubgraph.edgeSet_mono incl)
  let f : ↥W.reserved.edgeSet ↪ X := ⟨fun e ↦ q (.inl (t e)),
    fun _ _ h ↦ Set.inclusion_injective _ (Sum.inl.inj (q.injective h))⟩
  apply deepDiskOrApexGrid_aux_width V f a b w _ large model _ _ S (fun e ↦ sub (t e) e.property)
  · intro x hx
    obtain ⟨p,z,_,h⟩ := (deepDiskOrApexGrid_aux_read V q eq x).mp hx
    exact ⟨p ∘ some,fun e ↦ (h _).trans (deepDiskOrApexGrid_aux_readEq p z (t e) _ _ (incl.2 (ends e)))⟩
  intro p
  let u : Bits (Option U) := fun s ↦ Option.elim s 0 p
  let x := deepDiskOrApexGrid_aux_letters R u 0 ∘ q.symm
  have val (e) : x (q e) = deepDiskOrApexGrid_aux_letters R u 0 e := congrArg _ (q.symm_apply_apply e)
  exact ⟨x,(deepDiskOrApexGrid_aux_read V q eq x).mpr ⟨u,0,R.VF.zero_mem,val⟩,fun e ↦
    (val _).trans (deepDiskOrApexGrid_aux_readEq u 0 (t e) _ _ (incl.2 (ends e)))⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I}

abbrev deepDiskOrApexGrid_aux_form := Bits (Fin 2) →ₗ[ZMod 2] ZMod 2

-- Fix the potential at a node of the flap. Input coordinates left over
-- after numbering the other nodes remain unrestricted.
structure deepDiskOrApexGrid_aux_code (N : Set U) where
  root : U
  mem : root ∈ N
  row : U → deepDiskOrApexGrid_aux_form
  zero : row root = 0
  full : ∀ p : Bits U, ∃ z, ∀ x ∈ N, row x z = p x - p root

def deepDiskOrApexGrid_aux_number [Fintype U] (R : Deep.RuralCompass U E I) (i : I) :
    deepDiskOrApexGrid_aux_code (R.nd i) := by
  let N := R.nd i
  let h := ((flapsAndNodes R).2.2.2.2 i).2
  let r := h.choose
  have hr : r ∈ N := h.choose_spec
  let S := N \ {r}
  have small : S.ncard < N.ncard := ncard_lt_ncard
    ⟨sdiff_subset,fun sub ↦ (sub hr).2 rfl⟩ (toFinite _)
  have card : N.ncard ≤ 3 := R.rural.small i
  let j : S ↪ Fin 2 := (Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin 2) by rw [disjointNonsingularBlocks_aux_card,Fintype.card_fin]; omega)).some
  let f (u : U) : deepDiskOrApexGrid_aux_form :=
    if hu : u ∈ S then LinearMap.proj (j ⟨u,hu⟩) else 0
  refine ⟨r,hr,f,dite_eq_right (fun h : r ∈ S ↦ h.2 rfl),?_⟩
  intro p
  let a : Bits S := fun u ↦ p u.val - p r
  refine ⟨findingRuralCompassWithApex_aux_put j a,?_⟩
  intro u hu
  by_cases e : u = r
  · subst u
    simp [f,S]
  have us : u ∈ S := ⟨hu,e⟩
  rw [show f u = LinearMap.proj (j ⟨u,us⟩) from dite_eq_left us]
  exact findingRuralCompassWithApex_aux_putHere j a ⟨u,us⟩

def deepDiskOrApexGrid_aux_eval (K : _root_.Graph U E) (e : E) (p : Bits U) :=
  if h : e ∈ K.edgeSet then
    let w := _root_.Graph.exists_isLink_of_mem_edgeSet h
    p w.choose - p w.choose_spec.choose
  else 0

theorem deepDiskOrApexGrid_aux_val {K : _root_.Graph U E} {e x y} (h : K.IsLink e x y) (p : Bits U) :
    deepDiskOrApexGrid_aux_eval K e p = p x - p y := by
  unfold deepDiskOrApexGrid_aux_eval
  rw [dite_eq_left h.edge_mem]
  let k := _root_.Graph.exists_isLink_of_mem_edgeSet h.edge_mem
  change p k.choose - p k.choose_spec.choose = _
  rcases k.choose_spec.choose_spec.eq_and_eq_or_eq_and_eq h with ⟨s,t⟩|⟨s,t⟩
  · rw [t,s]
  rw [t,s]
  simp only [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

private def deepDiskOrApexGrid_aux_device (R : Deep.RuralCompass U E I) (i : I)
    (d : deepDiskOrApexGrid_aux_code (R.nd i)) (f : J → E) : Device J where
  rel := {
    carrier := {w | ∃ p : Bits U, (∀ x ∈ R.nd i, p x = d.row x w.1) ∧
      ∀ e x y, (R.flap i).IsLink (f e) x y → w.2 e = p x - p y}
    zero_mem' := ⟨0,fun x _ ↦ (map_zero _).symm,by simp⟩
    add_mem' := by
      rintro a b ⟨p,hp,ha⟩ ⟨q,hq,hb⟩
      refine ⟨p+q,fun x hx ↦ ?_,fun e x y he ↦ ?_⟩
      · exact (congrArg₂ (· + ·) (hp _ hx) (hq _ hx)).trans (map_add _ _ _).symm
      change a.2 e + b.2 e = p x + q x - (p y + q y)
      rw [ha _ _ _ he,hb _ _ _ he]
      abel
    smul_mem' := by
      rintro c a ⟨p,hp,ha⟩
      refine ⟨c • p,fun x hx ↦ ?_,fun e x y he ↦ ?_⟩
      · exact (congrArg (c • ·) (hp _ hx)).trans (map_smul _ _ _).symm
      exact (congrArg (c • ·) (ha e x y he)).trans (smul_sub _ _ _) }
  total z :=
    ⟨fun e ↦ deepDiskOrApexGrid_aux_eval (R.flap i) (f e) (fun x ↦ d.row x z),fun x ↦ d.row x z,
      fun _ _ ↦ rfl,fun _ _ _ h ↦ deepDiskOrApexGrid_aux_val h (fun x ↦ d.row x z)⟩

private theorem deepDiskOrApexGrid_aux_difference {N : Set U} (d : deepDiskOrApexGrid_aux_code N) {x y}
    (hx : x ∈ N) (hy : y ∈ N) (ne : x ≠ y) : d.row x - d.row y ≠ 0 := by
  obtain ⟨z,h⟩ := d.full (fun u ↦ if x = u then 1 else 0)
  intro eq
  have e : d.row x z = d.row y z := DFunLike.congr_fun (sub_eq_zero.mp eq) z
  rw [h x hx,h y hy,sub_left_inj,ite_eq_left rfl,ite_eq_right ne] at e
  exact one_ne_zero e

theorem deepDiskOrApexGrid_aux_pin {i : I} (d : deepDiskOrApexGrid_aux_code (R.nd i)) {f : J → E}
    (onto : (R.flap i).edgeSet ⊆ range f) {x y}
    (hx : x ∈ R.nd i) (hy : y ∈ R.nd i) (ne : x ≠ y) :
    d.row x - d.row y ∈ (deepDiskOrApexGrid_aux_device R i d f).marks := by
  obtain ⟨P,rfl,rfl,avoid⟩ := R.rural.within i x hx y hy ne
  refine ⟨deepDiskOrApexGrid_aux_difference d hx hy ne, f ⁻¹' range P.edge,fun z ↦ ?_⟩
  rw [LinearMap.sub_apply,sub_eq_zero]
  constructor
  · intro eq
    let p (u) := if u ∈ P.vertices then d.row P.first z else d.row u z
    refine ⟨fun j ↦ deepDiskOrApexGrid_aux_eval (R.flap i) (f j) p,⟨p,?_,fun _ _ _ h ↦ deepDiskOrApexGrid_aux_val h p⟩,?_⟩
    · intro u hu
      unfold p
      split
      next hm =>
        have h : u ∈ ({P.first,P.last} : Set U) := by
          by_contra n
          exact disjoint_left.mp avoid ⟨hm,n⟩ hu
        rcases h with rfl|h
        · rfl
        rw [mem_singleton_iff.mp h,eq]
      rfl
    rintro j ⟨a,h⟩
    dsimp only
    rw [← h,deepDiskOrApexGrid_aux_val (P.follows a)]
    simp only [p,Deep.GraphPath.vertices,mem_range_self,ite_true,sub_self]
  rintro ⟨u,⟨p,he,reads⟩,pins⟩
  have same (a : Fin (P.length+1)) : p P.first = p (P.vertex a) := by
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      obtain ⟨j,hj⟩ := onto (P.follows a).edge_mem
      have link : (R.flap i).IsLink (f j) _ _ := hj.symm ▸ P.follows a
      exact ih.trans (sub_eq_zero.mp ((reads _ _ _ link).symm.trans (pins j ⟨a,hj.symm⟩)))
  rw [← he _ hx,← he _ hy]
  exact same (Fin.last _)

end

section

open Set

variable {R : Deep.RuralCompass U E I} {i : I}

-- Pins can impose only equalities between nodes in the same component.
theorem deepDiskOrApexGrid_aux_marks (d : deepDiskOrApexGrid_aux_code (R.nd i)) (f : J → E) (j : deepDiskOrApexGrid_aux_form)
    (hj : j ∈ (deepDiskOrApexGrid_aux_device R i d f).marks) :
    ∃ x ∈ R.nd i, ∃ y ∈ R.nd i, x ≠ y ∧ j = d.row x - d.row y := by
  obtain ⟨nz,P,ker⟩ := hj
  let ok (p : Bits U) := ∀ e ∈ P, ∀ x y, (R.flap i).IsLink (f e) x y → p x = p y
  let tie (x y : U) := ∀ p : Bits U, ok p → p x = p y
  have pair : ∃ x ∈ R.nd i, ∃ y ∈ R.nd i, x ≠ y ∧ tie x y := by
    by_contra avoid
    apply nz
    apply LinearMap.ext
    intro z
    apply (ker z).mpr
    let S (x) := ∃ y ∈ R.nd i, tie x y
    let p (x) := if h : S x then d.row h.choose z else 0
    have agrees (x) (hx : x ∈ R.nd i) : p x = d.row x z := by
      have h : S x := ⟨x,hx,fun _ _ ↦ rfl⟩
      have e : x = h.choose := by
        by_contra ne
        exact avoid ⟨x,hx,_,h.choose_spec.1,ne,h.choose_spec.2⟩
      simpa only [p,dite_eq_left h] using congrArg (fun u ↦ d.row u z) e.symm
    have same (x y) (e : tie x y) : p x = p y := by
      have flip (u) : tie x u ↔ tie y u := ⟨fun a v h ↦ (e v h).symm.trans (a v h),
        fun a v h ↦ (e v h).trans (a v h)⟩
      have iff : S x ↔ S y := by simp only [S,flip]
      by_cases a : S x
      · have b := iff.mp a
        have eq : a.choose = b.choose := by
          by_contra ne
          exact avoid ⟨_,a.choose_spec.1,_,b.choose_spec.1,ne,fun v h ↦
            (((flip _).mp a.choose_spec.2) v h).symm.trans (b.choose_spec.2 v h)⟩
        unfold p
        rw [dite_eq_left a,dite_eq_left b,eq]
      simp only [p,dite_eq_right a,dite_eq_right (mt iff.mpr a)]
    refine ⟨fun e ↦ deepDiskOrApexGrid_aux_eval (R.flap i) (f e) p,⟨p,agrees,fun _ _ _ h ↦ deepDiskOrApexGrid_aux_val h p⟩,?_⟩
    intro e he
    dsimp only
    by_cases h : f e ∈ (R.flap i).edgeSet
    · obtain ⟨x,y,link⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet h
      rw [deepDiskOrApexGrid_aux_val link]
      exact sub_eq_zero.mpr (same x y (fun _ hp ↦ hp e he _ _ link))
    exact dite_eq_right h
  obtain ⟨x,hx,y,hy,ne,t⟩ := pair
  let k := d.row x - d.row y
  have incl (z) (h : j z = 0) : k z = 0 := by
    obtain ⟨u,⟨p,a,b⟩,pins⟩ := (ker z).mp h
    have c : ok p := fun e he _ _ link ↦ sub_eq_zero.mp
      ((b _ _ _ link).symm.trans (pins e he))
    exact sub_eq_zero.mpr ((a _ hx).symm.trans ((t p c).trans (a _ hy)))
  refine ⟨x,hx,y,hy,ne,?_⟩
  have ex : ∃ v, k v ≠ 0 := by
    by_contra! h
    exact deepDiskOrApexGrid_aux_difference d hx hy ne (LinearMap.ext h)
  obtain ⟨v,hv⟩ := ex
  have two : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have jv := (two (j v)).resolve_left (mt (incl v) hv)
  have kv := (two (k v)).resolve_left hv
  change j = k
  apply LinearMap.ext
  intro z
  rcases two (j z) with a|a
  · exact a.trans (incl z a).symm
  have b := incl (z-v) (by rw [map_sub,jv,a,sub_self])
  rw [map_sub,kv,sub_eq_zero] at b
  exact a.trans b.symm

end

section

open Set

variable {X : Type} {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}

structure deepDiskOrApexGrid_aux_plan (R : Deep.RuralCompass U E I) (q : deepDiskOrApexGrid_aux_coords R ≃ X) where
  n : ℕ
  cell : Fin n ↪ I
  tag : X → Option (Fin n)
  tags : ∀ x j, tag x = some j ↔
    ∃ e : ↥R.K.edgeSet, q (.inl e) = x ∧ e.val ∈ (R.flap (cell j)).edgeSet
  clear : ∀ j, Disjoint (R.flap (cell j)).vertexSet R.H.C
  free : ∀ j k, (R.apexEnd k).val ∉ (R.flap (cell j)).vertexSet

private theorem deepDiskOrApexGrid_aux_choose [Fintype I] (q : deepDiskOrApexGrid_aux_coords R ≃ X) (A : Set I)
    (clear : ∀ i ∈ A, Disjoint (R.flap i).vertexSet R.H.C)
    (free : ∀ i ∈ A, ∀ k, (R.apexEnd k).val ∉ (R.flap i).vertexSet) :
    ∃ P : deepDiskOrApexGrid_aux_plan R q, range P.cell = A := by
  let e := (Fintype.equivFin A).symm
  let g : Fin (Fintype.card A) ↪ I := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let owns (x : X) (j) := ∃ a : ↥R.K.edgeSet,
    q (.inl a) = x ∧ a.val ∈ (R.flap (g j)).edgeSet
  let tag (x) := if h : ∃ j, owns x j then some h.choose else none
  have tags (x j) : tag x = some j ↔ owns x j := by
    unfold tag
    split
    next h =>
      rw [Option.some.injEq]
      refine ⟨fun eq ↦ eq ▸ h.choose_spec,?_⟩
      rintro ⟨b,hb,m⟩
      obtain ⟨a,ha,l⟩ := h.choose_spec
      obtain rfl := Sum.inl.inj (q.injective (ha.trans hb.symm))
      by_contra n
      exact disjoint_left.mp (R.rural.separate (g.injective.ne n)) l m
    next h => exact iff_of_false (by simp) (fun a ↦ h ⟨j,a⟩)
  refine ⟨⟨_,g,tag,tags,fun j ↦ clear _ (e j).property,fun j ↦ free _ (e j).property⟩,?_⟩
  exact Subset.antisymm (by rintro _ ⟨j,rfl⟩; exact (e j).property) (by
    intro i hi
    obtain ⟨j,h⟩ := e.surjective ⟨i,hi⟩
    exact ⟨j,congrArg Subtype.val h⟩)

variable (P : deepDiskOrApexGrid_aux_plan R q)

def deepDiskOrApexGrid_aux_phys (j : Fin P.n) (x : {x // P.tag x = some j}) : ↥R.K.edgeSet :=
  ((P.tags x.val j).mp x.property).choose

private theorem deepDiskOrApexGrid_aux_exact (j : Fin P.n) (x : {x // P.tag x = some j}) :
    q (.inl (deepDiskOrApexGrid_aux_phys P j x)) = x.val ∧ (deepDiskOrApexGrid_aux_phys P j x).val ∈ (R.flap (P.cell j)).edgeSet :=
  ((P.tags x.val j).mp x.property).choose_spec

theorem deepDiskOrApexGrid_aux_onto (j : Fin P.n) : (R.flap (P.cell j)).edgeSet ⊆
    range (fun x ↦ (deepDiskOrApexGrid_aux_phys P j x).val) := by
  intro e he
  let a : ↥R.K.edgeSet := ⟨e,_root_.Graph.IsSubgraph.edgeSet_mono (R.rural.subgraph _) he⟩
  let x : {x // P.tag x = some j} := ⟨q (.inl a),(P.tags _ _).mpr ⟨a,rfl,he⟩⟩
  have eq : deepDiskOrApexGrid_aux_phys P j x = a := Sum.inl.inj (q.injective (deepDiskOrApexGrid_aux_exact P j x).1)
  exact ⟨x,congrArg Subtype.val eq⟩

end

section

open Set

variable {X : Type} [Fintype U] {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}
  (P : deepDiskOrApexGrid_aux_plan R q)

abbrev deepDiskOrApexGrid_aux_block (j : Fin P.n) :=
  deepDiskOrApexGrid_aux_device R (P.cell j) (deepDiskOrApexGrid_aux_number R (P.cell j)) (fun e ↦ (deepDiskOrApexGrid_aux_phys P j e).val)

abbrev deepDiskOrApexGrid_aux_short :=
  {x // P.tag x = none} ⊕ (Σ j : Fin P.n, ↥(deepDiskOrApexGrid_aux_block P j).marks)

def deepDiskOrApexGrid_aux_compress : Compression X (deepDiskOrApexGrid_aux_short P) :=
  ⟨P.n,P.tag,deepDiskOrApexGrid_aux_block P,Equiv.refl _⟩

def deepDiskOrApexGrid_aux_fit (y : Bits (deepDiskOrApexGrid_aux_short P)) (a : Bits (Option U)) (z : Bits (Fin R.extras)) :=
  (∀ x : {x // P.tag x = none}, y (.inl x) = deepDiskOrApexGrid_aux_letters R a z (q.symm x.val)) ∧
  ∀ (j : Fin P.n) (u v : U), u ∈ R.nd (P.cell j) → v ∈ R.nd (P.cell j) →
    ∀ m : ↥(deepDiskOrApexGrid_aux_block P j).marks,
      m.val = (deepDiskOrApexGrid_aux_number R (P.cell j)).row u - (deepDiskOrApexGrid_aux_number R (P.cell j)).row v →
      y (.inr ⟨j,m⟩) = a (some u) - a (some v)

def deepDiskOrApexGrid_aux_space : BinarySpace (deepDiskOrApexGrid_aux_short P) where
  carrier := {y | ∃ a z, z ∈ R.VF ∧ deepDiskOrApexGrid_aux_fit P y a z}
  zero_mem' := by
    refine ⟨0,0,R.VF.zero_mem,fun e ↦ ?_,by simp⟩
    cases q.symm e.val with
    | inl => simp [deepDiskOrApexGrid_aux_letters]
    | inr i => cases i <;> simp [deepDiskOrApexGrid_aux_letters]
  add_mem' := by
    rintro y w ⟨a,b,hb,f,g⟩ ⟨u,v,hv,k,l⟩
    refine ⟨a+u,b+v,R.VF.add_mem hb hv,fun e ↦ ?_,fun j x z hx hz m hm ↦ ?_⟩
    · rw [Pi.add_apply,f,k]
      rcases q.symm e.val with i|i|i <;> simp [deepDiskOrApexGrid_aux_letters] <;> abel
    rw [Pi.add_apply,g _ _ _ hx hz m hm,l _ _ _ hx hz m hm,Pi.add_apply,Pi.add_apply]
    abel
  smul_mem' := by
    rintro c y ⟨a,b,hb,f,g⟩
    refine ⟨c • a,c • b,R.VF.smul_mem c hb,fun e ↦ ?_,fun j x z hx hz m hm ↦ ?_⟩
    · rw [Pi.smul_apply,f]
      rcases q.symm e.val with i|i|i <;> simp [deepDiskOrApexGrid_aux_letters,mul_sub,mul_add]
    rw [Pi.smul_apply,g _ _ _ hx hz m hm,smul_sub]
    rfl

theorem deepDiskOrApexGrid_aux_exists (a : Bits (Option U)) (z : Bits (Fin R.extras)) :
    ∃ y, deepDiskOrApexGrid_aux_fit P y a z := by
  choose b hb using fun j : Fin P.n ↦ (deepDiskOrApexGrid_aux_number R (P.cell j)).full (a ∘ some)
  refine ⟨Sum.elim (fun e ↦ deepDiskOrApexGrid_aux_letters R a z (q.symm e.val))
    (fun m ↦ m.2.val (b m.1)),fun _ ↦ rfl,?_⟩
  intro j u v hu hv m hm
  change m.val (b j) = _
  rw [hm,LinearMap.sub_apply,hb j u hu,hb j v hv]
  simp only [comp_apply]
  abel

private theorem deepDiskOrApexGrid_aux_match {y a z} (fit : deepDiskOrApexGrid_aux_fit P y a z) (j : Fin P.n) :
    ∃ b, (∀ u ∈ R.nd (P.cell j), (deepDiskOrApexGrid_aux_number R (P.cell j)).row u b =
        a (some u) - a (some (deepDiskOrApexGrid_aux_number R (P.cell j)).root)) ∧
      ∀ m : ↥(deepDiskOrApexGrid_aux_block P j).marks, y (.inr ⟨j,m⟩) = m.val b := by
  obtain ⟨b,hb⟩ := (deepDiskOrApexGrid_aux_number R (P.cell j)).full (a ∘ some)
  refine ⟨b,hb,?_⟩
  intro m
  obtain ⟨u,hu,v,hv,_,hm⟩ := deepDiskOrApexGrid_aux_marks _ _ _ m.property
  rw [fit.2 _ _ _ hu hv m hm,hm,LinearMap.sub_apply,hb u hu,hb v hv]
  simp only [comp_apply]
  abel

end

section

open Set

variable {X : Type} [Fintype U] {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}
  (P : deepDiskOrApexGrid_aux_plan R q)

private theorem deepDiskOrApexGrid_aux_normalize {y a z} (fit : deepDiskOrApexGrid_aux_fit P y a z) (j : Fin P.n)
    {b : Bits (Fin 2)} {x : Bits X}
    (localWord : (b,fun e ↦ x e.val) ∈ (deepDiskOrApexGrid_aux_block P j).rel)
    (matchWord : ∀ m : ↥(deepDiskOrApexGrid_aux_block P j).marks, y (.inr ⟨j,m⟩) = m.val b) :
    ∃ p : Bits U, (∀ u ∈ R.nd (P.cell j), p u = a (some u)) ∧
      ∀ e u v, (R.flap (P.cell j)).IsLink (deepDiskOrApexGrid_aux_phys P j e).val u v →
        x e.val = p u - p v := by
  let d := deepDiskOrApexGrid_aux_number R (P.cell j)
  obtain ⟨p,node,read⟩ := localWord
  refine ⟨fun u ↦ p u + a (some d.root),?_,?_⟩
  · intro u hu
    have same : p u = d.row u b := node u hu
    dsimp only
    rw [same]
    by_cases h : u = d.root
    · rw [h,d.zero,LinearMap.zero_apply,zero_add]
    let m : ↥(deepDiskOrApexGrid_aux_block P j).marks :=
      ⟨d.row u - d.row d.root,deepDiskOrApexGrid_aux_pin d (deepDiskOrApexGrid_aux_onto P j) hu d.mem h⟩
    have eq := (matchWord m).symm.trans (fit.2 j u d.root hu d.mem m rfl)
    change (d.row u - d.row d.root) b = _ at eq
    rw [d.zero,sub_zero] at eq
    rw [eq,sub_add_cancel]
  intro e u v h
  rw [add_sub_add_right_eq_sub]
  exact read e u v h

omit [Fintype U] in
private theorem deepDiskOrApexGrid_aux_glue (p : Fin P.n → Bits U) (a : Bits (Option U))
    (node : ∀ j, ∀ x ∈ R.nd (P.cell j), p j x = a (some x)) :
    ∃ b : Bits (Option U), b none = a none ∧ R.M b = R.M a ∧
      (∀ k, b (some (R.apexEnd k).val) = a (some (R.apexEnd k).val)) ∧
      (∀ j, ∀ x ∈ (R.flap (P.cell j)).vertexSet, b (some x) = p j x) ∧
      ∀ e : ↥R.K.edgeSet, P.tag (q (.inl e)) = none →
        ∀ x, R.K.Inc e.val x → b (some x) = a (some x) := by
  let inside (x : U) (j : Fin P.n) := x ∈ (R.flap (P.cell j)).vertexSet ∧ x ∉ R.nodes
  let f (x : U) := if h : ∃ j, inside x j then p h.choose x else a (some x)
  let b : Bits (Option U) := fun s ↦ Option.elim s (a none) f
  have keep (x) (off : ∀ j, ¬inside x j) : b (some x) = a (some x) :=
    dite_eq_right (not_exists.mpr off)
  refine ⟨b,rfl,R.reads _ _ rfl (fun x hx ↦ keep x (fun j h ↦ disjoint_left.mp (P.clear j) h.1 hx)),
    fun k ↦ keep _ (fun j h ↦ P.free j k h.1),?_,?_⟩
  · intro j x hx
    by_cases hn : x ∈ R.nodes
    · exact (keep x (fun _ h ↦ h.2 hn)).trans
        (node j x ((flapsAndNodes R).2.1 _ hn _ hx)).symm
    have ex : ∃ k, inside x k := ⟨j,hx,hn⟩
    have eq : ex.choose = j := by
      apply P.cell.injective
      exact ((flapsAndNodes R).1 x ((R.rural.subgraph _).1 hx) hn).1.unique
        ex.choose_spec.1 hx
    change f x = _
    unfold f
    rw [dite_eq_left ex,eq]
  intro e tag x hx
  apply keep
  rintro j ⟨mem,off⟩
  have le := ((flapsAndNodes R).1 x hx.vertex_mem off).2 _ mem _ hx
  have some := (P.tags _ j).mpr ⟨e,rfl,le⟩
  rw [tag] at some
  contradiction

end

section

open Set

variable {X : Type} [Fintype U] {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}
  (P : deepDiskOrApexGrid_aux_plan R q)

private theorem deepDiskOrApexGrid_aux_realizes (V : BinarySpace X) (eq : R.V = V.map (read (ZMod 2) q)) :
    (deepDiskOrApexGrid_aux_compress P).Realizes V (deepDiskOrApexGrid_aux_space P) := by
  constructor
  · rintro y ⟨a,z,_,fit⟩ j
    obtain ⟨b,_,marks⟩ := deepDiskOrApexGrid_aux_match P fit j
    exact ⟨b,marks⟩
  intro x
  rw [deepDiskOrApexGrid_aux_read V q eq x]
  constructor
  · rintro ⟨a,z,hz,hx⟩
    obtain ⟨y,fit⟩ := deepDiskOrApexGrid_aux_exists P a z
    refine ⟨y,⟨a,z,hz,fit⟩,?_,?_⟩
    · intro e
      exact (fit.1 e).trans ((hx _).symm.trans (congrArg x (q.apply_symm_apply _)))
    intro j
    obtain ⟨b,nodes,marks⟩ := deepDiskOrApexGrid_aux_match P fit j
    let d := deepDiskOrApexGrid_aux_number R (P.cell j)
    refine ⟨b,?_,marks⟩
    change (b,fun e ↦ x e.val) ∈ (deepDiskOrApexGrid_aux_block P j).rel
    refine ⟨fun u ↦ a (some u) - a (some d.root),fun u hu ↦ (nodes u hu).symm,?_⟩
    intro e u v he
    have link : R.K.IsLink (deepDiskOrApexGrid_aux_phys P j e).val u v := (R.rural.subgraph _).2 he
    change x e.val = _
    rw [← (deepDiskOrApexGrid_aux_exact P j e).1,hx,deepDiskOrApexGrid_aux_readEq _ _ _ _ _ link,sub_sub_sub_cancel_right,
      sub_eq_add_neg,CharTwo.neg_eq]
  rintro ⟨y,⟨a,z,hz,fit⟩,old,new⟩
  have can (j : Fin P.n) : ∃ p : Bits U, (∀ u ∈ R.nd (P.cell j), p u = a (some u)) ∧
      ∀ e u v, (R.flap (P.cell j)).IsLink (deepDiskOrApexGrid_aux_phys P j e).val u v →
        x e.val = p u - p v := by
    obtain ⟨b,loc,h⟩ := new j
    exact deepDiskOrApexGrid_aux_normalize P fit j (b := b) loc h
  choose p node ed using can
  obtain ⟨b,b0,M,apex,inside,rest⟩ := deepDiskOrApexGrid_aux_glue P p a node
  have saved (i) (hi : P.tag (q i) = none) : x (q i) = deepDiskOrApexGrid_aux_letters R a z i :=
    ((old ⟨q i,hi⟩).symm.trans (fit.1 _)).trans
      (congrArg (deepDiskOrApexGrid_aux_letters R a z) (q.symm_apply_apply _))
  have free (i : Fin R.apexEdges ⊕ Fin R.extras) : P.tag (q (.inr i)) = none := by
    cases h : P.tag (q (.inr i)) with
    | none => rfl
    | some j =>
      obtain ⟨e,k,_⟩ := (P.tags _ _).mp h
      cases q.injective k
  refine ⟨b,z,hz,?_⟩
  rintro (e|k|k)
  · cases h : P.tag (q (.inl e)) with
    | none =>
      obtain ⟨u,v,link⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet e.property
      rw [saved _ h,deepDiskOrApexGrid_aux_readEq _ _ _ _ _ link,deepDiskOrApexGrid_aux_readEq _ _ _ _ _ link,
        rest e h _ link.inc_left,rest e h _ link.inc_right]
    | some j =>
      let t : {x // P.tag x = some j} := ⟨q (.inl e),h⟩
      have he : deepDiskOrApexGrid_aux_phys P j t = e := Sum.inl.inj (q.injective (deepDiskOrApexGrid_aux_exact P j t).1)
      obtain ⟨u,v,link⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (deepDiskOrApexGrid_aux_exact P j t).2
      have main : R.K.IsLink e.val u v := he ▸ (R.rural.subgraph _).2 link
      rw [deepDiskOrApexGrid_aux_readEq _ _ _ _ _ main,inside j _ link.left_mem,inside j _ link.right_mem]
      simpa only [sub_eq_add_neg,CharTwo.neg_eq] using ed j t u v link
  · rw [saved _ (free _)]
    change a none - a (some (R.apexEnd k).val) = b none - b (some (R.apexEnd k).val)
    rw [b0,apex]
  rw [saved _ (free _)]
  change (R.M a + z) k = (R.M b + z) k
  rw [M]

end

section

open Set

variable {X : Type} {R : Deep.RuralCompass U E I}

theorem deepDiskOrApexGrid_aux_workSide (W : Deep.WorkingSquares R) :
    W.w.Valid W.t ∧ W.w.s = Deep.workingSide W.t := by
  have ht := W.large
  have h := W.choice
  dsimp only at h
  rcases h with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] <;>
    simp only [Deep.Square.Valid,Deep.Square.points,subset_def,mem_Icc,Prod.le_def,
      Deep.workingSide] <;> exact ⟨⟨by omega,fun _ _ ↦ by omega⟩,trivial⟩

def deepDiskOrApexGrid_aux_cells (W : Deep.WorkingSquares R) (S : Deep.Square) : Set I :=
  {i | (R.nd i ∩ Deep.nodesIn W.D (W.M.disk W.D S)).Nonempty}

theorem deepDiskOrApexGrid_aux_setup [Fintype X] [Fintype I] [Fintype U]
    (W : Deep.WorkingSquares R) (S : Deep.Square) (work : W.Working S)
    (clean : deepDiskOrApexGrid_aux_clean W S) (w : ℕ) (size : 5*(deepDiskOrApexGrid_aux_size w : ℤ)+8 ≤ S.s)
    (V : BinarySpace X) (q : deepDiskOrApexGrid_aux_coords R ≃ X) (eq : R.V = V.map (read (ZMod 2) q)) :
    ∃ P : deepDiskOrApexGrid_aux_plan R q, range P.cell = deepDiskOrApexGrid_aux_cells W (S.expand (-1)) ∧
      (deepDiskOrApexGrid_aux_compress P).Realizes V (deepDiskOrApexGrid_aux_space P) ∧
      ∀ j, w < branchWidth (proj V {e | P.tag e ≠ some j}) := by
  let C := S.expand (-1)
  have vs := work.1
  have vc : C.Valid W.t := by
    refine ⟨by dsimp [C,Deep.Square.expand]; omega,Subset.trans ?_ vs.2⟩
    simp only [C,Deep.Square.expand,Deep.Square.points,subset_def,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  have inner := ((squareCycles R W.D W.polygonal W.t W.height W.M S vs).2.2.1 C vc).1
    (Subset.rfl)
  have member : deepDiskOrApexGrid_aux_cells W C ⊆ deepDiskOrApexGrid_aux_cells W S := by
    rintro i ⟨x,hx,n,d⟩
    exact ⟨x,hx,n,interior_subset (inner d)⟩
  obtain ⟨P,rangeP⟩ := deepDiskOrApexGrid_aux_choose q (deepDiskOrApexGrid_aux_cells W C)
    (fun i hi ↦ (((workingSquarePerimeter W).2 S work).2 i (member hi)).2.1)
    (fun i hi ↦ clean i (member hi))
  refine ⟨P,rangeP,deepDiskOrApexGrid_aux_realizes P V eq,?_⟩
  have bound : deepDiskOrApexGrid_aux_size w ≤ (Deep.workingSide W.t).toNat + 1 := by
    have a := work.2 (show (S.i,S.j) ∈ S.points by
      simp only [Deep.Square.points,mem_Icc,Prod.le_def]; omega)
    have b := work.2 (show (S.i+S.s,S.j+S.s) ∈ S.points by
      simp only [Deep.Square.points,mem_Icc,Prod.le_def]; omega)
    simp only [Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def] at a b
    have s := (deepDiskOrApexGrid_aux_workSide W).2
    omega
  have nest := ((squareCycles R W.D W.polygonal W.t W.height W.M W.w
    (deepDiskOrApexGrid_aux_workSide W).1).2.2.1 S vs).1 work.2
  intro j
  apply deepDiskOrApexGrid_aux_reserved W V q eq w bound
  intro e he tag
  obtain ⟨e',hh,h'⟩ := (P.tags _ _).mp tag
  obtain rfl := Sum.inl.inj (q.injective hh)
  obtain ⟨i,hi,r⟩ := (reservedGrid W).2.2.2.1 _ he
  have same : i = P.cell j := by
    by_contra ne
    exact disjoint_left.mp (R.rural.separate ne) hi h'
  subst i
  obtain ⟨u,hu,node,h⟩ := member (rangeP.subset (mem_range_self j))
  exact disjoint_left.mp r.2 hu ⟨node,nest h⟩

end

section

open Set

private theorem deepDiskOrApexGrid_aux_boundary {B C : Set Sphere} (closed : IsClosed B)
    (disk : Deep.ClosedDisk B C) : Curve C := by
  obtain ⟨fr,g,h⟩ := disk
  have sub : C ⊆ B := fr ▸ closed.frontier_subset
  let f (x : C) : ↥(Metric.sphere (0 : ℂ) 1) :=
    ⟨(g (Set.inclusion sub x)).val,by simpa using (h _).mp x.property⟩
  let t (x : ↥(Metric.sphere (0 : ℂ) 1)) : ↥(Metric.closedBall (0 : ℂ) 1) :=
    ⟨x.val,Metric.sphere_subset_closedBall x.property⟩
  let k (x) : C := ⟨(g.symm (t x)).val,(h _).mpr (by
    rw [g.apply_symm_apply]; simp [t])⟩
  refine ⟨⟨⟨f,k,?_,?_⟩,?_,?_⟩⟩
  · intro x
    have e : t (f x) = g (Set.inclusion sub x) := rfl
    exact Subtype.ext (congrArg (Subtype.val : B → Sphere)
      ((congrArg g.symm e).trans (g.symm_apply_apply _)))
  · intro x
    exact Subtype.ext (congrArg (Subtype.val : ↥(Metric.closedBall (0 : ℂ) 1) → ℂ)
      (g.apply_symm_apply (t x)))
  · exact (continuous_subtype_val.comp
      (g.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  exact (continuous_subtype_val.comp
    (g.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

private theorem deepDiskOrApexGrid_aux_times {f : ℝ → Sphere} (hi : InjOn f (Ico 0 2))
    {Z : Set Sphere} (hz : Z.Finite) (start : f 0 ∈ Z) (stop : f 2 = f 0)
    (extra : ∃ x ∈ Z, x ∈ f '' Icc 0 2 ∧ x ≠ f 0) :
    ∃ (k : ℕ) (l : Fin (k+1+1) → ℝ), 1 ≤ k ∧ StrictMono l ∧ l 0 = 0 ∧
      l (Fin.last _) = 2 ∧ (∀ i, f (l i) ∈ Z) ∧
      (∀ i : Fin (k+1), ∀ t ∈ Ioo (l i.castSucc) (l i.succ), f t ∉ Z) := by
  let M := Ico (0 : ℝ) 2 ∩ f ⁻¹' Z
  have fin : M.Finite := Set.Finite.of_finite_image
    (hz.subset (image_subset_iff.mpr inter_subset_right)) (hi.mono inter_subset_left)
  let S := insert 2 fin.toFinset
  have mem (t) : t ∈ S ↔ t = 2 ∨ t ∈ M := by simp [S]
  have bound (t) (h : t ∈ S) : t ∈ Icc (0 : ℝ) 2 ∧ f t ∈ Z := by
    rcases (mem t).mp h with rfl | h
    · exact ⟨by norm_num,stop.symm ▸ start⟩
    exact ⟨Ico_subset_Icc_self h.1,h.2⟩
  have zero := (mem 0).mpr (.inr ⟨by norm_num,start⟩)
  have endpt := (mem 2).mpr (.inl rfl)
  have big : 3 ≤ S.card := by
    obtain ⟨_,h,⟨u,hu,rfl⟩,ne⟩ := extra
    have nz : u ≠ 0 := fun e ↦ ne (congrArg f e)
    have nt : u ≠ 2 := fun e ↦ ne ((congrArg f e).trans stop)
    have a := (mem u).mpr (.inr ⟨⟨hu.1,lt_of_le_of_ne hu.2 nt⟩,h⟩)
    have sub : ({u,0,2} : Finset ℝ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨a,zero,endpt⟩
    simpa [Finset.card_insert_of_notMem,nz,nt] using Finset.card_le_card sub
  let k := S.card-2
  have hk : S.card = k+1+1 := by unfold k; omega
  let e := S.orderIsoOfFin hk
  let l := fun i ↦ (e i).val
  have mono : StrictMono l := fun _ _ h ↦ e.strictMono h
  have hits (t) (h : t ∈ S) : ∃ i, l i = t :=
    ⟨e.symm ⟨t,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have first : l 0 = 0 := by
    obtain ⟨i,eq⟩ := hits _ zero
    exact le_antisymm ((mono.monotone (Fin.zero_le i)).trans_eq eq) (bound _ (e 0).property).1.1
  have last : l (Fin.last _) = 2 := by
    obtain ⟨i,eq⟩ := hits _ endpt
    exact le_antisymm (bound _ (e _).property).1.2 (eq ▸ mono.monotone (Fin.le_last i))
  refine ⟨k,l,by omega,mono,first,last,fun i ↦ (bound _ (e i).property).2,?_⟩
  intro i t ht h
  have h' : t ∈ S := (mem t).mpr (.inr ⟨⟨(bound _ (e i.castSucc).property).1.1.trans ht.1.le,
    ht.2.trans_le (bound _ (e i.succ).property).1.2⟩,h⟩)
  obtain ⟨j,rfl⟩ := hits _ h'
  have h₁ : i.val < j.val := mono.lt_iff_lt.mp ht.1
  have h₂ : j.val < i.val + 1 := mono.lt_iff_lt.mp ht.2
  omega

private theorem deepDiskOrApexGrid_aux_between [Fintype E] (L : Drawing G) (closed : ∀ e, IsClosed (L.edge e))
    {f : ℝ → Sphere} (cont : Continuous f) {s t : ℝ} (lt : s < t)
    (sub : f '' Icc s t ⊆ L.image)
    (gap : ∀ a ∈ Ioo s t, f a ∉ range L.atV) :
    ∃ e, f '' Icc s t ⊆ L.edge e := by
  let T := f '' Ioo s t
  have con : IsPreconnected T := isPreconnected_Ioo.image _ cont.continuousOn
  have cover (z) (hz : z ∈ T) : z ∉ range L.atV ∧ ∃ e, z ∈ L.edge e := by
    obtain ⟨a,h,rfl⟩ := hz
    exact ⟨gap a h,mem_iUnion.mp ((sub ⟨a,Ioo_subset_Icc_self h,rfl⟩).resolve_left (gap a h))⟩
  obtain ⟨x,hx⟩ := (nonempty_Ioo.mpr lt).image f
  obtain ⟨e,he⟩ := (cover _ hx).2
  suffices h : T ⊆ L.edge e by
    refine ⟨e,?_⟩
    rw [← closure_Ioo lt.ne]
    exact (image_closure_subset_closure_image cont).trans (closure_minimal h (closed e))
  let A := ⋃ b ∈ ({e}ᶜ : Set E), L.edge b
  have ca : IsClosed A := (toFinite _).isClosed_biUnion (fun b _ ↦ closed b)
  have cov : T ⊆ L.edge e ∪ A := by
    intro z hz
    obtain ⟨b,hb⟩ := (cover _ hz).2
    by_cases h : b = e
    · exact .inl (h ▸ hb)
    exact .inr (mem_iUnion₂.mpr ⟨b,h,hb⟩)
  intro y hy
  by_contra h
  obtain ⟨w,hw,a,b⟩ := isPreconnected_closed_iff.mp con _ _ (closed e) ca cov ⟨x,hx,he⟩
    ⟨y,hy,(cov hy).resolve_left h⟩
  obtain ⟨b,ne,hb⟩ := mem_iUnion₂.mp b
  exact (cover w hw).1 (L.intersections _ _ (Ne.symm ne) ⟨a,hb⟩)

end

section

open Set

-- Traverse the boundary once, cutting at precisely the vertices met.
private theorem deepDiskOrApexGrid_aux_trace [Fintype U] [Fintype E] (L : Drawing G)
    (closed : ∀ e, IsClosed (L.edge e)) {C : Set Sphere}
    (hc : Curve C) (sub : C ⊆ L.image)
    {x y} (hx : L.atV x ∈ C) (hy : L.atV y ∈ C) (ne : x ≠ y) :
    ∃ B : Cycle G, 2 ≤ B.last + 1 ∧ B.trace L = C := by
  obtain ⟨f,c,i,start,stop,onto⟩ := DrawingFacts.loop hc hx
  have extra : ∃ z ∈ range L.atV, z ∈ f '' Icc 0 2 ∧ z ≠ f 0 := by
    rw [onto,start]
    exact ⟨_,mem_range_self y,hy,L.atV.injective.ne ne.symm⟩
  obtain ⟨k,l,hk,mono,zero,last,mem,off⟩ :=
    deepDiskOrApexGrid_aux_times i (finite_range _) (start.symm ▸ mem_range_self x) (stop.trans start.symm) extra
  choose v hv using fun a : Fin (k+1) ↦ mem a.castSucc
  have bound (a) : l a ∈ Icc (0 : ℝ) 2 :=
    ⟨zero ▸ mono.monotone (Fin.zero_le a),last ▸ mono.monotone (Fin.le_last a)⟩
  have mid (a : Fin (k+1)) : l a.castSucc ∈ Ico (0 : ℝ) 2 :=
    ⟨(bound _).1,(mono (Fin.castSucc_lt_last a)).trans_eq last⟩
  have inj : Injective v := by
    intro a b eq
    exact Fin.castSucc_injective _ (mono.injective (i (mid a) (mid b)
      ((hv a).symm.trans ((congrArg L.atV eq).trans (hv b)))))
  have nxt (a : Fin (k+1)) : L.atV (v (next k a)) = f (l a.succ) := by
    cases a using Fin.lastCases with
    | last =>
      simp only [next,Fin.lastCases_last,Fin.succ_last,hv,Fin.castSucc_zero,last,zero,start,stop]
    | cast j =>
      simpa only [next,Fin.lastCases_castSucc,Fin.succ_castSucc] using hv j.succ
  let T (a : Fin (k+1)) := Icc (l a.castSucc) (l a.succ)
  have lt (a : Fin (k+1)) := mono a.castSucc_lt_succ
  have subT (a) : T a ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc (bound _).1 (bound _).2
  have edge (a) : ∃ e, G.joins e (v a) (v (next k a)) ∧ L.edge e = f '' T a := by
    obtain ⟨e,h⟩ := deepDiskOrApexGrid_aux_between L closed c (lt a)
      ((image_mono (subT a)).trans (onto.subset.trans sub)) (off a)
    have u : L.atV (v a) ∈ f '' T a := ⟨_,left_mem_Icc.mpr (lt a).le,(hv a).symm⟩
    have w : L.atV (v (next k a)) ∈ f '' T a := ⟨_,right_mem_Icc.mpr (lt a).le,(nxt a).symm⟩
    have diff : v a ≠ v (next k a) := by
      apply inj.ne
      cases a using Fin.lastCases with
      | last => simp [next]; omega
      | cast j => simp [next,Fin.ext_iff]
    have link : G.joins e (v a) (v (next k a)) := by
      have p := L.vertices e _ (h u)
      have q := L.vertices e _ (h w)
      unfold Graph.joins
      grind
    exact ⟨e,link,Subset.antisymm (DrawingFacts.arcMin (DrawingFacts.edge L link diff) h
      (isPreconnected_Icc.image _ c.continuousOn) u w) h⟩
  choose e link label using edge
  have ei : Injective e := by
    intro a b he
    obtain ⟨s,hs,ht⟩ := exists_between (lt a)
    have h : f s ∈ f '' T b := by
      rw [← label,← he,label]
      exact ⟨s,⟨hs.le,ht.le⟩,rfl⟩
    obtain ⟨t,h,eq⟩ := h
    have s0 := (bound _).1.trans_lt hs
    have s2 := ht.trans_le (bound _).2
    have ht' : t ∈ Ico (0 : ℝ) 2 := by
      have ht := subT _ h
      refine ⟨ht.1,lt_of_le_of_ne ht.2 ?_⟩
      rintro rfl
      exact s0.ne (i (by norm_num) ⟨s0.le,s2⟩ (start.trans (stop.symm.trans eq)))
    obtain rfl := i ht' ⟨s0.le,s2⟩ eq
    have p := mono.lt_iff_lt.mp (h.1.trans_lt ht)
    have r := mono.lt_iff_lt.mp (hs.trans_le h.2)
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at p r
    omega
  let B : Cycle G := ⟨k,⟨v,inj⟩,⟨e,ei⟩,link⟩
  refine ⟨B,Nat.succ_le_succ hk,Subset.antisymm ?_ ?_⟩
  · apply iUnion_subset
    intro a
    exact (label a).subset.trans ((image_mono (subT _)).trans onto.subset)
  have cover (a : Fin (k+1+1)) (t : ℝ) (lo : 0 ≤ t) (high : t ≤ l a) : f t ∈ B.trace L := by
    induction a using Fin.induction with
    | zero =>
      exact mem_iUnion.mpr ⟨0,(label 0).symm.subset
        ⟨t,⟨by simpa only [Fin.castSucc_zero,zero] using lo,high.trans (mono.monotone (Fin.zero_le _))⟩,rfl⟩⟩
    | succ a ih =>
      rcases le_total t (l a.castSucc) with h|h
      · exact ih h
      exact mem_iUnion.mpr ⟨a,(label a).symm.subset ⟨t,⟨h,high⟩,rfl⟩⟩
  intro z hz
  obtain ⟨t,h,rfl⟩ := onto.symm.subset hz
  exact cover (Fin.last _) _ h.1 (last.symm ▸ h.2)

end

section

open Set

variable {K' : _root_.Graph U E} (D : Deep.Drawing K') (B : Set Sphere)

def deepDiskOrApexGrid_aux_nodes := {x ∈ K'.vertexSet | D.pos x ∈ B}

def deepDiskOrApexGrid_aux_drawn := {e ∈ K'.edgeSet | D.edge e ⊆ B}

theorem deepDiskOrApexGrid_aux_arcEdge {e x y} (link : K'.IsLink e x y) :
    Arc (D.edge e) (D.pos x) (D.pos y) := by
  obtain ⟨p,inj,h⟩ := D.joins _ _ _ link
  let g (s : unitInterval) : Sphere := ↑(p s)
  have hi : Injective g := OnePoint.coe_injective.comp inj
  have eq : range g = D.edge e := by
    rw [Deep.Drawing.edge,← h,← range_comp]; rfl
  let f := Equiv.ofInjective g hi
  have cont : Continuous f :=
    (OnePoint.continuous_coe.comp p.continuous).subtype_mk _
  exact ⟨cont.homeoOfEquivCompactToT2.trans (Homeomorph.setCongr eq),
    congrArg (OnePoint.some : ℂ → Sphere) p.source,congrArg (OnePoint.some : ℂ → Sphere) p.target⟩

private theorem deepDiskOrApexGrid_aux_drawnEnd {e x} (he : e ∈ deepDiskOrApexGrid_aux_drawn D B) (h : K'.Inc e x) :
    x ∈ deepDiskOrApexGrid_aux_nodes D B := ⟨h.vertex_mem,he.2 (DrawingFacts.arc (deepDiskOrApexGrid_aux_arcEdge D h.isLink_other)).1⟩

def deepDiskOrApexGrid_aux_graph : Graph (deepDiskOrApexGrid_aux_nodes D B) (deepDiskOrApexGrid_aux_drawn D B) where
  tail e :=
    let h := (_root_.Graph.exists_isLink_of_mem_edgeSet e.property.1).choose_spec.choose_spec
    ⟨_,deepDiskOrApexGrid_aux_drawnEnd D B e.property h.inc_left⟩
  head e :=
    let h := (_root_.Graph.exists_isLink_of_mem_edgeSet e.property.1).choose_spec.choose_spec
    ⟨_,deepDiskOrApexGrid_aux_drawnEnd D B e.property h.inc_right⟩

theorem deepDiskOrApexGrid_aux_ends (e : ↥(deepDiskOrApexGrid_aux_drawn D B)) :
    K'.IsLink e.val ((deepDiskOrApexGrid_aux_graph D B).tail e).val ((deepDiskOrApexGrid_aux_graph D B).head e).val :=
  (_root_.Graph.exists_isLink_of_mem_edgeSet e.property.1).choose_spec.choose_spec

theorem deepDiskOrApexGrid_aux_adj (e : ↥(deepDiskOrApexGrid_aux_drawn D B)) (x y : ↥(deepDiskOrApexGrid_aux_nodes D B))
    (link : K'.IsLink e.val x.val y.val) : (deepDiskOrApexGrid_aux_graph D B).joins e x y :=
  ((deepDiskOrApexGrid_aux_ends D B e).eq_and_eq_or_eq_and_eq link).imp
    (fun h ↦ ⟨Subtype.ext h.1,Subtype.ext h.2⟩) (fun h ↦ ⟨Subtype.ext h.1,Subtype.ext h.2⟩)

def deepDiskOrApexGrid_aux_drawing : Drawing (deepDiskOrApexGrid_aux_graph D B) where
  atV := ⟨fun x ↦ D.pos x.val,fun x y h ↦ Subtype.ext
    (D.distinct x.property.1 y.property.1 (OnePoint.coe_injective h))⟩
  edge e := D.edge e.val
  shape e := by
    have arc := deepDiskOrApexGrid_aux_arcEdge D (deepDiskOrApexGrid_aux_ends D B e)
    split
    next eq =>
      obtain ⟨f,start,stop⟩ := arc
      rw [eq] at start
      exact False.elim (zero_ne_one (f.injective (Subtype.ext (start.trans stop.symm))))
    exact arc
  vertices e x h := by
    obtain ⟨a,ha,eq⟩ := h
    have inc := D.avoids e.val e.property.1 x.val x.property.1
      ((OnePoint.coe_injective eq : a = D.point x.val) ▸ ha)
    exact (inc.eq_or_eq_of_isLink (deepDiskOrApexGrid_aux_ends D B e)).imp Subtype.ext Subtype.ext
  intersections e f n := by
    rintro _ ⟨⟨a,ha,rfl⟩,b,hb,h⟩
    obtain rfl := OnePoint.coe_injective h
    obtain ⟨x,inc,_,eq⟩ := D.meets _ e.property.1 _ f.property.1 (fun k ↦ n (Subtype.ext k))
      _ ⟨ha,hb⟩
    exact ⟨⟨x,deepDiskOrApexGrid_aux_drawnEnd D B e.property inc⟩,congrArg (OnePoint.some : ℂ → Sphere) eq⟩

theorem deepDiskOrApexGrid_aux_poly (poly : D.Polygonal) : (deepDiskOrApexGrid_aux_drawing D B).polygonal := by
  refine ⟨fun _ ↦ ⟨_,rfl⟩,fun e ↦ ?_⟩
  obtain ⟨n,p,_,_,_,h,_⟩ := poly _ _ _ (deepDiskOrApexGrid_aux_ends D B e)
  refine ⟨Finset.univ.image (fun i : Fin n ↦ (p i.castSucc,p i.succ)),?_⟩
  change (fun z : ℂ ↦ (z : Sphere)) '' D.arc e.val = _
  rw [h,image_iUnion]
  ext v
  simp only [mem_iUnion,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩
  rintro ⟨a,⟨i,rfl⟩,hi⟩
  exact ⟨i,hi⟩

theorem deepDiskOrApexGrid_aux_image : (deepDiskOrApexGrid_aux_drawing D B).image ⊆ B := by
  rintro x (⟨v,rfl⟩|h)
  · exact v.property.2
  obtain ⟨e,h⟩ := mem_iUnion.mp h
  exact e.property.2 h

end

section

open Set
open Deep (GridLink)
open scoped Sym2

variable {R : Deep.RuralCompass U E I} (W : Deep.WorkingSquares R)

theorem deepDiskOrApexGrid_aux_nonempty (S : Deep.Square) (valid : S.Valid W.t) :
    ∃ x ∈ (W.M.Q S).vertexSet, ∃ y ∈ (W.M.Q S).vertexSet, x ≠ y := by
  have h := valid.1
  have p : (S.i,S.j) ∈ S.boundary := by
    simp [Deep.Square.boundary,Deep.Square.points,Deep.Square.expand,Prod.le_def]
    omega
  have p' : (S.i+1,S.j) ∈ S.boundary := by
    simp [Deep.Square.boundary,Deep.Square.points,Deep.Square.expand,Prod.le_def]
    omega
  have index {p} (hp : p ∈ S.boundary) : p ∈ Icc (1,1) (W.t,W.t) := by
    have := valid.2 hp.1
    simp only [mem_Icc,Prod.le_def] at this ⊢
    omega
  let l : GridLink W.t := ⟨⟨_,index p⟩,⟨_,index p'⟩,.inl (Prod.ext rfl (add_zero _).symm)⟩
  obtain ⟨x,hx,y,hy,link⟩ := W.M.nodeJoins l
  have he : W.M.f l ∈ W.M.cycleEdges S := .inl ⟨l,p,p',rfl⟩
  refine ⟨x,⟨_,he,link.inc_left⟩,y,⟨_,he,link.inc_right⟩,?_⟩
  have diff : l.q ≠ l.q' := by simp [l,Subtype.ext_iff]
  rintro rfl
  exact disjoint_left.mp (W.M.nodeDisjoint diff) hx hy

theorem deepDiskOrApexGrid_aux_boundaryTrace [Fintype U] [Fintype I] (B : Set Sphere)
    (S : Deep.Square) (valid : S.Valid W.t) (sub : W.M.disk W.D S ⊆ B) :
    ∃ A : Cycle (deepDiskOrApexGrid_aux_graph W.D B), 2 ≤ A.last+1 ∧ A.trace (deepDiskOrApexGrid_aux_drawing W.D B) =
      W.D.image (W.M.Q S) := by
  let Q := W.M.Q S
  let L := deepDiskOrApexGrid_aux_drawing W.D B
  have disk := (squareCycles R W.D W.polygonal W.t W.height W.M S valid).2.1
  have curve : Curve (W.D.image Q) := deepDiskOrApexGrid_aux_boundary isClosed_closure disk
  have fr : W.D.image Q ⊆ B :=
    disk.1.symm.subset.trans (isClosed_closure.frontier_subset.trans sub)
  have subQ := GridPathFacts.sub W.M S
  have vert (x) (hx : x ∈ Q.vertexSet) : x ∈ deepDiskOrApexGrid_aux_nodes W.D B :=
    ⟨subQ.1 hx,fr (.inl ⟨x,hx,rfl⟩)⟩
  have inc : W.D.image Q ⊆ L.image := by
    rintro z (⟨v,hv,rfl⟩|h)
    · exact .inl ⟨⟨v,vert _ hv⟩,rfl⟩
    obtain ⟨e,he,hz⟩ := mem_iUnion₂.mp h
    exact .inr (mem_iUnion.mpr ⟨⟨e,_root_.Graph.IsSubgraph.edgeSet_mono subQ he,
      fun _ h ↦ fr (.inr (mem_iUnion₂.mpr ⟨e,he,h⟩))⟩,hz⟩)
  obtain ⟨x,hx,y,hy,ne⟩ := deepDiskOrApexGrid_aux_nonempty W S valid
  let a : deepDiskOrApexGrid_aux_nodes W.D B := ⟨x,vert x hx⟩
  let b : deepDiskOrApexGrid_aux_nodes W.D B := ⟨y,vert y hy⟩
  refine deepDiskOrApexGrid_aux_trace L ?_ curve inc (x := a) (y := b)
    (.inl ⟨x,hx,rfl⟩) (.inl ⟨y,hy,rfl⟩) (fun h ↦ ne (congrArg Subtype.val h))
  intro e
  obtain ⟨p,cont,_,_,_,eq⟩ := DrawingFacts.param (deepDiskOrApexGrid_aux_arcEdge W.D (deepDiskOrApexGrid_aux_ends W.D B e))
  change IsClosed (W.D.edge e.val)
  rw [← eq]
  exact (isCompact_Icc.image cont).isClosed

end
end GroupOptimization.DeltaModularIP.Disk
end
