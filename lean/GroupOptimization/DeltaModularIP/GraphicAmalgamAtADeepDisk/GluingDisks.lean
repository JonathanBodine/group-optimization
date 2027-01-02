import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.GluingDisksHelpers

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

local notation "Ω" => PlaneWall.Sphere
local notation "ϕ" => testsAtLinkedBoundary_aux_sphere

private theorem gluingDisks_aux_split {C : Set Sphere} (hC : PolygonalCurve C)
    {x y : Ω} (ne : x ≠ y) (hx : x ∈ ϕ '' C) (hy : y ∈ ϕ '' C) :
    ∃ U W, Disk.Arc U x y ∧ Disk.Arc W x y ∧ U ∪ W = ϕ '' C ∧ U ∩ W = {x,y} := by
  obtain ⟨n, v, trace⟩ := hC
  obtain ⟨_, g, hc, hi, eq, _⟩ := testsAtLinkedBoundary_aux_loop trace
  rw [← eq] at hx hy ⊢
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  let p : ℝ := n
  have pos : 0 < p := by unfold p; exact_mod_cast (show 0 < n by have := trace.1; omega)
  let _ : Fact (0 < p) := ⟨pos⟩
  let f (t : ℝ) := g t
  have cont : Continuous f := hc.comp (AddCircle.continuous_mk' p)
  let s := (AddCircle.equivIco p 0 a).val
  let t := (AddCircle.equivIco p s b).val
  have fs : f s = g a := congrArg g AddCircle.coe_equivIco
  have ft : f t = g b := congrArg g AddCircle.coe_equivIco
  have stop : f (s+p) = g a := (congrArg g (AddCircle.coe_add_period p _)).trans fs
  have ht : t ∈ Set.Ico s (s+p) := (AddCircle.equivIco p s b).property
  have st : s < t := lt_of_le_of_ne ht.1 fun h ↦ ne (fs.symm.trans ((congrArg f h).trans ft))
  have inj (u : ℝ) : Set.InjOn f (Set.Ico u (u+p)) :=
    fun _ hx _ hy h ↦ (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp (hi h)
  let U := f '' Set.Icc s t
  let W := f '' Set.Icc t (s+p)
  have iu : Set.InjOn f (Set.Icc s t) := (inj s).mono (Set.Icc_subset_Ico_right ht.2)
  have iw : Set.InjOn f (Set.Icc t (s+p)) :=
    (inj t).mono (Set.Icc_subset_Ico_right (by linarith))
  have au : Disk.Arc U (g a) (g b) := by
    rw [← fs, ← ft]
    exact Disk.DrawingFacts.arcOfInterval f st cont.continuousOn iu
  have aw : Disk.Arc W (g a) (g b) := by
    rw [← stop, ← ft]
    exact Disk.DrawingFacts.reverse (Disk.DrawingFacts.arcOfInterval f ht.2 cont.continuousOn iw)
  refine ⟨U, W, au, aw, ?_, ?_⟩
  · unfold U W
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc st.le ht.2.le]
    ext z
    constructor
    · rintro ⟨u, _, rfl⟩
      exact Set.mem_range_self _
    rintro ⟨u, rfl⟩
    exact ⟨_, Set.Ico_subset_Icc_self (AddCircle.equivIco p s u).property,
      congrArg g AddCircle.coe_equivIco⟩
  obtain ⟨_, ux, uy, _⟩ := Disk.DrawingFacts.arcFacts au
  obtain ⟨_, wx, wy, _⟩ := Disk.DrawingFacts.arcFacts aw
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨u, hu, rfl⟩, w, hw, he⟩
    rcases hw.2.eq_or_lt with rfl | lt
    · exact Or.inl (he.symm.trans stop)
    have h := inj s ⟨hu.1, hu.2.trans_lt ht.2⟩ ⟨st.le.trans hw.1, lt⟩ he.symm
    exact Or.inr ((congrArg f (le_antisymm hu.2 (hw.1.trans_eq h.symm))).trans ft)
  rintro _ (rfl | h)
  · exact ⟨ux, wx⟩
  rw [Set.mem_singleton_iff.mp h]
  exact ⟨uy, wy⟩

private theorem gluingDisks_aux_complement {C : Set Sphere} (hC : PolygonalCurve C)
    {A : Set Ω} {x y : Ω} (ha : Disk.Arc A x y) (sub : A ⊆ ϕ '' C) :
    let B := closure (ϕ '' C \ A)
    Disk.Arc B x y ∧ A ∪ B = ϕ '' C ∧ A ∩ B = {x,y} := by
  obtain ⟨ne, hx, hy, _, _, ⟨live, pre⟩, _⟩ := Disk.DrawingFacts.arcFacts ha
  obtain ⟨U, W, u, w, cover, meet⟩ := gluingDisks_aux_split hC ne (sub hx) (sub hy)
  have finish (T B : Set Ω) (at' : Disk.Arc T x y) (ab : Disk.Arc B x y)
      (cov : T ∪ B = ϕ '' C) (eq : T ∩ B = {x,y}) (le : A \ {x,y} ⊆ T) :
      Disk.Arc (closure (ϕ '' C \ A)) x y ∧ A ∪ closure (ϕ '' C \ A) = ϕ '' C ∧
        A ∩ closure (ϕ '' C \ A) = {x,y} := by
    obtain ⟨_, tx, ty, _, _, _⟩ := Disk.DrawingFacts.arcFacts at'
    have e : A = T := by
      have s : A ⊆ T := by
        intro z hz
        by_cases h : z ∈ ({x,y} : Set Ω)
        · rcases h with rfl | he
          · exact tx
          rwa [Set.mem_singleton_iff.mp he]
        exact le ⟨hz, h⟩
      exact Set.Subset.antisymm s (Disk.DrawingFacts.arcMin at' s
        (Disk.DrawingFacts.arcFacts ha).2.2.2.2.1 hx hy)
    have b : ϕ '' C \ A = B \ {x,y} := by
      rw [← cov, e, ← eq]
      ext z
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
      tauto
    rw [b, (Disk.DrawingFacts.arcFacts ab).2.2.2.2.2.2, e]
    exact ⟨ab, cov, eq⟩
  by_cases left : A \ {x,y} ⊆ U
  · exact finish U W u w cover meet left
  apply finish W U w u ((Set.union_comm _ _).trans cover) ((Set.inter_comm _ _).trans meet)
  have all : A \ {x,y} ⊆ U ∪ W := cover.symm ▸ Set.sdiff_subset.trans sub
  intro z hz
  by_contra miss
  obtain ⟨v, hv, out⟩ := Set.not_subset.mp left
  obtain ⟨q, hq, bad⟩ := isPreconnected_closed_iff.mp pre U W
    (Disk.DrawingFacts.arcFacts u).2.2.2.1 (Disk.DrawingFacts.arcFacts w).2.2.2.1 all
    ⟨z, hz, (all hz).resolve_right miss⟩ ⟨v, hv, (all hv).resolve_left out⟩
  exact hq.2 (meet ▸ bad)

private theorem gluingDisks_aux_unique {C S T E : Set Ω} (hc : Disk.Curve C)
    (hs : S ∈ Disk.components Cᶜ) (ht : T ∈ Disk.components Cᶜ)
    (s : closure S ⊆ E) (t : closure T ⊆ E) (outside : ∃ z, z ∉ E) : S = T := by
  obtain ⟨z,hz⟩ := outside
  rw [Disk.DrawingFacts.componentClosure hc hs] at s
  have miss : z ∈ Cᶜ := fun h ↦ hz (s (Or.inr h))
  have h : connectedComponentIn Cᶜ z ∈ Disk.components Cᶜ := ⟨z,miss,rfl⟩
  obtain ⟨U,_,_,he⟩ := Disk.DrawingFacts.other hc hs
  rw [he] at ht h
  rcases ht with e | e
  · exact e.symm
  rcases h with f | f
  · exact (hz (s (Or.inl (f ▸ mem_connectedComponentIn miss)))).elim
  have eq : connectedComponentIn Cᶜ z = T :=
    (Set.mem_singleton_iff.mp f).trans (Set.mem_singleton_iff.mp e).symm
  exact (hz (t (subset_closure (eq ▸ mem_connectedComponentIn miss)))).elim

local notation "π₀" => gluingDisks_aux_point

private theorem gluingDisks_aux_single {C : Set Sphere} {v : Fin n ↪ Plane} (tr : Traces v C)
    {f : ℝ → Ω} (hc : Continuous f) {a b : ℝ} (lt : a < b)
    (mem : ∀ t ∈ Set.Ioo a b, f t ∈ ϕ '' C)
    (miss : ∀ t ∈ Set.Ioo a b, f t ∉ range (π₀ ∘ v)) :
    ∃ u w, f '' Set.Icc a b ⊆ ϕ '' straight u w := by
  obtain ⟨_,rfl,meet⟩ := tr
  let L (i : Fin n) := ϕ '' straight (v i) (v (finRotate n i))
  have closed (i) : IsClosed (L i) := gluingDisks_aux_closed _ _
  have cover (t) (ht : t ∈ Set.Ioo a b) : ∃ i, f t ∈ L i := by
    have h := mem t ht
    rw [Set.image_iUnion] at h
    exact Set.mem_iUnion.mp h
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr lt
  obtain ⟨i,hi⟩ := cover t ht
  refine ⟨v i, v (finRotate n i), ?_⟩
  rw [← closure_Ioo lt.ne]
  apply (image_closure_subset_closure_image hc).trans
  apply closure_minimal _ (closed i)
  rintro _ ⟨s,hs,rfl⟩
  by_contra ne
  let R := ⋃ j : {j // j ≠ i}, L j.val
  have all : f '' Set.Ioo a b ⊆ L i ∪ R := by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨j,hj⟩ := cover r hr
    by_cases he : j = i
    · exact .inl (he ▸ hj)
    exact .inr (Set.mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  have pre := isPreconnected_Ioo.image f (hc.continuousOn (s := Set.Ioo a b))
  have hs' := Set.mem_image_of_mem f hs
  obtain ⟨_,⟨r,hr,rfl⟩,h₁,h₂⟩ := isPreconnected_closed_iff.mp pre (L i) R (closed i)
    (isClosed_iUnion_of_finite fun j ↦ closed j.val) all
    ⟨_,Set.mem_image_of_mem f ht,hi⟩ ⟨_,hs',(all hs').resolve_left ne⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h₂
  obtain ⟨z,hz,he⟩ := h₁
  have hz' := (ϕ).injective.mem_set_image.mp (he.symm ▸ hj : ϕ z ∈ L j.val)
  apply miss r hr
  rcases (meet i j.val j.property.symm ⟨hz,hz'⟩).1 with rfl | eq
  · exact ⟨i,he⟩
  exact ⟨finRotate n i, (congrArg ϕ (Set.mem_singleton_iff.mp eq).symm).trans he⟩

private theorem gluingDisks_aux_unionCurve {A B : Set Ω} {x y : Ω}
    (hA : Disk.Arc A x y) (hB : Disk.Arc B x y) (meet : A ∩ B = {x,y})
    {C₁ C₂ : Set Sphere} (c₁ : PolygonalCurve C₁) (c₂ : PolygonalCurve C₂)
    (sub₁ : A ⊆ ϕ '' C₁) (sub₂ : B ⊆ ϕ '' C₂) :
    ∃ C, PolygonalCurve C ∧ ϕ '' C = A ∪ B := by
  obtain ⟨f,hc,per,hi,left,right⟩ := gluingDisks_aux_concat hA hB meet
  obtain ⟨n,v,tr⟩ := c₁
  obtain ⟨m,w,ts⟩ := c₂
  obtain ⟨k,l,hk,mono,start,stop,gap⟩ := Disk.DrawingFacts.times hi
    ((Set.finite_range (π₀ ∘ v)).union (Set.finite_range (π₀ ∘ w)))
  rw [← left, ← right, ← Set.image_union,
    Set.Icc_union_Icc_eq_Icc (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2)]
  apply gluingDisks_aux_partition hc per hi hk l mono start stop
  intro i
  have lt : l i.castSucc < l i.succ := mono Fin.castSucc_lt_succ
  by_cases h : l i.succ ≤ 1
  · apply gluingDisks_aux_single tr hc lt
    · intro t ht
      apply sub₁
      rw [← left]
      exact ⟨t,⟨(start.symm.le.trans (mono.monotone (Fin.zero_le _))).trans ht.1.le,
        ht.2.le.trans h⟩,rfl⟩
    exact fun t ht he ↦ (gap i t ht).2 (Or.inl he)
  have le : 1 ≤ l i.castSucc := le_of_not_gt fun e ↦
    (gap i 1 ⟨e,lt_of_not_ge h⟩).1 rfl
  apply gluingDisks_aux_single ts hc lt
  · intro t ht
    apply sub₂
    rw [← right]
    exact ⟨t,⟨le.trans ht.1.le,ht.2.le.trans ((mono.monotone (Fin.le_last _)).trans_eq stop)⟩,rfl⟩
  exact fun t ht he ↦ (gap i t ht).2 (Or.inr he)

private theorem gluingDisks_aux_cut {A B₁ B₂ U₁ U₂ : Set Ω} {x y : Ω}
    (a : Disk.Arc A x y) (ap : Disk.Polygonal A) (b₁ : Disk.Arc B₁ x y)
    (b₂ : Disk.Arc B₂ x y) (ab₁ : A ∩ B₁ = {x,y}) (ab₂ : A ∩ B₂ = {x,y})
    (bb : B₁ ∩ B₂ = {x,y}) (c : Disk.Curve (B₁ ∪ B₂)) (p : Disk.Polygonal (B₁ ∪ B₂))
    (c₁ : Disk.Curve (A ∪ B₁)) (c₂ : Disk.Curve (A ∪ B₂))
    (s₁ : U₁ ∈ Disk.components (A ∪ B₁)ᶜ) (s₂ : U₂ ∈ Disk.components (A ∪ B₂)ᶜ)
    (meet : closure U₁ ∩ closure U₂ = A) :
    ∃ S ∈ Disk.components (B₁ ∪ B₂)ᶜ, closure U₁ ∪ closure U₂ = closure S := by
  obtain ⟨ne,hx,hy,_,_,⟨⟨z,hz⟩,_⟩,_⟩ := Disk.DrawingFacts.arcFacts a
  have off : A \ {x,y} ⊆ (B₁ ∪ B₂)ᶜ := by
    rintro t ht (h | h)
    · exact ht.2 (ab₁ ▸ (show t ∈ A ∩ B₁ from ⟨ht.1,h⟩))
    exact ht.2 (ab₂ ▸ (show t ∈ A ∩ B₂ from ⟨ht.1,h⟩))
  let S := connectedComponentIn (B₁ ∪ B₂)ᶜ z
  have hs : S ∈ Disk.components (B₁ ∪ B₂)ᶜ := ⟨z,off hz,rfl⟩
  obtain ⟨inside,boundary,out⟩ := Disk.DrawingFacts.jordan c hs
  have incl {C U : Set Ω} (side : U ∈ Disk.components Cᶜ) (sub : U ⊆ (B₁ ∪ B₂)ᶜ)
      (h : z ∈ closure U) : closure U ⊆ closure S := by
    have con := (Disk.DrawingFacts.component side).2.isPreconnected.subset_closure
      (Set.subset_insert z U) (Set.insert_subset h subset_closure)
    exact closure_mono ((Set.subset_insert z U).trans
      (con.subset_connectedComponentIn (Set.mem_insert _ _) (Set.insert_subset (off hz) sub)))
  have hz' : z ∈ closure U₁ ∩ closure U₂ := meet.symm ▸ hz.1
  have h₁ : closure U₁ ⊆ closure S := by
    apply incl s₁ _ hz'.1
    rintro t ht (h | h)
    · exact (Disk.DrawingFacts.component s₁).1 ht (Or.inr h)
    have h' : t ∈ closure U₂ := (Disk.DrawingFacts.componentClosure c₂ s₂).symm ▸ Or.inr (Or.inr h)
    exact (Disk.DrawingFacts.component s₁).1 ht (Or.inl (meet.subset ⟨subset_closure ht,h'⟩))
  have h₂ : closure U₂ ⊆ closure S := by
    apply incl s₂ _ hz'.2
    rintro t ht (h | h)
    · have h' : t ∈ closure U₁ := (Disk.DrawingFacts.componentClosure c₁ s₁).symm ▸ Or.inr (Or.inr h)
      exact (Disk.DrawingFacts.component s₂).1 ht (Or.inl (meet.subset ⟨h',subset_closure ht⟩))
    exact (Disk.DrawingFacts.component s₂).1 ht (Or.inr h)
  have cross : A \ {x,y} ⊆ interior (closure S) := by
    rw [inside]
    intro t ht
    have h := h₁ (meet.symm.subset ht.1).1
    rw [Disk.DrawingFacts.componentClosure c hs] at h
    exact h.resolve_right (off ht)
  obtain ⟨_,bx,by',_⟩ := Disk.DrawingFacts.arcFacts b₁
  obtain ⟨T₁,T₂,_,_,t₁,t₂,_,_,_,_,eq,_⟩ := Disk.jordanCurvesAndCrosscuts.2
    (closure S) A B₁ B₂ x y ⟨_,_,c,p,hs,rfl⟩ ne (boundary.symm.subset (Or.inl bx))
    (boundary.symm.subset (Or.inl by')) a ap cross b₁ b₂ boundary.symm bb
  have e₁ := gluingDisks_aux_unique c₁ s₁ t₁ h₁ (Set.subset_union_left.trans eq.subset) out
  have e₂ := gluingDisks_aux_unique c₂ s₂ t₂ h₂ (Set.subset_union_right.trans eq.subset) out
  exact ⟨S,hs,by rw [e₁,e₂,eq]⟩

private theorem gluingDisks_aux_back {C D : Set Sphere} {S : Set Ω}
    (hc : PolygonalCurve C) (hs : S ∈ Disk.components (ϕ '' C)ᶜ)
    (he : ϕ '' D = closure S) : PolygonalDisk D ∧ ϕ '' frontier D = ϕ '' C := by
  constructor
  · obtain ⟨x,hx,rfl⟩ := hs
    have out : (ϕ).symm x ∉ C := fun h ↦ hx ⟨_,h,(ϕ).apply_symm_apply _⟩
    refine ⟨C,_,hc,⟨_,out,rfl⟩,Set.image_injective.mpr (ϕ).injective ?_⟩
    rw [he,Homeomorph.image_closure, Homeomorph.image_connectedComponentIn _
      (show (ϕ).symm x ∈ Cᶜ from out),Homeomorph.image_compl,Homeomorph.apply_symm_apply]
  rw [Homeomorph.image_frontier,he]
  exact (Disk.DrawingFacts.jordan (testsAtLinkedBoundary_aux_curve hc).1 hs).2.1

/-- Lemma D.54 (Gluing disks). If two polygonal closed disks meet in a common
boundary arc, their union is a polygonal closed disk with boundary given by
the two complementary closed arcs. -/
theorem gluingDisks (D' D'' : Set Sphere) (h' : PolygonalDisk D') (h'' : PolygonalDisk D'')
    (harc : ∃ x y, PolygonalArc (D' ∩ D'') x y)
    (hboundary : D' ∩ D'' ⊆ frontier D' ∩ frontier D'') :
    PolygonalDisk (D' ∪ D'') ∧
      frontier (D' ∪ D'') = closure (frontier D' \ (D' ∩ D'')) ∪
        closure (frontier D'' \ (D' ∩ D'')) := by
  obtain ⟨C₁,U₁,c₁,hc₁,s₁,d₁,f₁⟩ := gluingDisks_aux_drawing h'
  obtain ⟨C₂,U₂,c₂,hc₂,s₂,d₂,f₂⟩ := gluingDisks_aux_drawing h''
  obtain ⟨x,y,ha⟩ := harc
  obtain ⟨arc,poly⟩ := testsAtLinkedBoundary_aux_arc ha
  let A := ϕ '' (D' ∩ D'')
  let B₁ := closure (ϕ '' C₁ \ A)
  let B₂ := closure (ϕ '' C₂ \ A)
  have meet : closure U₁ ∩ closure U₂ = A := by
    unfold A
    rw [Set.image_inter (ϕ).injective, d₁, d₂]
  have sub : A ⊆ ϕ '' C₁ ∩ ϕ '' C₂ := by
    rw [← f₁,← f₂,← Set.image_inter (ϕ).injective]
    exact Set.image_mono hboundary
  obtain ⟨b₁,e₁,m₁⟩ := gluingDisks_aux_complement c₁ arc (sub.trans Set.inter_subset_left)
  obtain ⟨b₂,e₂,m₂⟩ := gluingDisks_aux_complement c₂ arc (sub.trans Set.inter_subset_right)
  have l₁ : B₁ ⊆ ϕ '' C₁ := Set.subset_union_right.trans e₁.subset
  have l₂ : B₂ ⊆ ϕ '' C₂ := Set.subset_union_right.trans e₂.subset
  have bb : B₁ ∩ B₂ = {π₀ x,π₀ y} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz,ht⟩
      apply m₁.subset
      refine ⟨meet.subset ⟨?_,?_⟩,hz⟩
      · rw [Disk.DrawingFacts.componentClosure hc₁ s₁]
        exact Or.inr (l₁ hz)
      rw [Disk.DrawingFacts.componentClosure hc₂ s₂]
      exact Or.inr (l₂ ht)
    exact fun _ h ↦ ⟨(m₁.symm.subset h).2,(m₂.symm.subset h).2⟩
  obtain ⟨C,hc,eq⟩ := gluingDisks_aux_unionCurve b₁ b₂ bb c₁ c₂ l₁ l₂
  obtain ⟨curve,p⟩ := testsAtLinkedBoundary_aux_curve hc
  rw [eq] at curve p
  rw [← e₁] at hc₁ s₁
  rw [← e₂] at hc₂ s₂
  obtain ⟨S,hs,union⟩ := gluingDisks_aux_cut arc poly b₁ b₂ m₁ m₂ bb curve p hc₁ hc₂ s₁ s₂ meet
  have side : S ∈ Disk.components (ϕ '' C)ᶜ := by rw [eq]; exact hs
  have he : ϕ '' (D' ∪ D'') = closure S := by rw [Set.image_union,d₁,d₂,union]
  obtain ⟨disk,front⟩ := gluingDisks_aux_back hc side he
  refine ⟨disk,Set.image_injective.mpr (ϕ).injective ?_⟩
  rw [front,eq,Set.image_union,Homeomorph.image_closure,Homeomorph.image_closure,
    Set.image_sdiff (ϕ).injective,Set.image_sdiff (ϕ).injective,f₁,f₂]

end
end GroupOptimization.DeltaModularIP.DiskAmalgam
end
