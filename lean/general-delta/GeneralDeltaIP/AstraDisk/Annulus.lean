import GeneralDeltaIP.AstraDisk.FrameRect

/-! # Gluing the two halves of the annulus, 8.12 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {U V C D A B E F S T K L : Set Sphere} {p q : Bridge C D U V}
    {a : Bar p} {b : Bar q} {x y : Sphere}

lemma Gates.boundaries (h : Gates p q) (k : AnnularHalf p q A E S)
    (hs : closure S ⊆ (U ∪ V)ᶜ) (r : Rectangle a b A E S) (t : square) :
    (r.f t ∈ C ↔ t.2 = 0) ∧ (r.f t ∈ D ↔ t.2 = 1) := by
  have hm : r.f t ∈ closure S := r.cover.le (mem_range_self _)
  have hf : r.f t ∈ closure U ∪ closure V → r.f t ∈ frame p q A E := by
    intro hx
    rw [k.jordan.closure k.region] at hm
    apply hm.resolve_left
    intro hz
    rw [← closure_union] at hx
    obtain ⟨_,hu,hv⟩ := mem_closure_iff.mp hx S (k.jordan.isOpen k.region) hz
    exact hs (subset_closure hu) hv
  rw [← r.lower_iff,← r.upper_iff]
  have hc := h.curve₁.rim h.side₁
  have hd := h.curve₂.rim h.side₂
  constructor
  · refine ⟨fun e ↦ ?_,fun e ↦ k.onLower e⟩
    rcases hf (Or.inl (hc e)) with (h₁|h₁)|h₁
    · exact k.lower.ends (bars_hit _ _ _ h₁ (hc e))
    · exact (disjoint_left.mp h.disks (hc e) (hd (k.onUpper h₁))).elim
    · exact h₁
  · refine ⟨fun e ↦ ?_,fun e ↦ k.onUpper e⟩
    rcases hf (Or.inr (hd e)) with (h₁|h₁)|h₁
    · exact k.upper.ends (bars_hit p.flip q.flip _ h₁ (hd e))
    · exact h₁
    · exact (disjoint_left.mp h.disks (hc (k.onLower h₁)) (hd e)).elim

def strip (r : Trace K x y) (z : square) : Sphere × ↥unitInterval := (r.f z.1,z.2)

lemma rectangle_align (r : Rectangle a b A E S) (u : Trace K x y) :
    Align r.f (strip u) (closure S) (K ×ˢ univ) := by
  refine ⟨r.cont,(u.cont.comp continuous_fst).prodMk continuous_snd,r.cover,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨u.mem _,mem_univ _⟩
    · rintro ⟨h,_⟩
      obtain ⟨i,hi⟩ := u.cover.ge h
      exact ⟨(i,z.2),Prod.ext hi rfl⟩
  · intro i j
    rw [r.inj.eq_iff]
    exact ⟨congrArg _,fun he ↦ Prod.ext (u.inj (congrArg Prod.fst he)) (congrArg (@Prod.snd Sphere ↥unitInterval) he)⟩

lemma seams (r : Rectangle a b A E S) (s : Rectangle a b B F T)
    (u : Trace K x y) (v : Trace L x y)
    (hm : closure S ∩ closure T = bars p q) (hk : K ∩ L = {x,y}) (i j : square) :
    r.f i = s.f j ↔ strip u i = strip v j := by
  have left : ∀ t, strip u (0,t) = strip v (0,t) :=
    fun _ ↦ Prod.ext (u.source.trans v.source.symm) rfl
  have right : ∀ t, strip u (1,t) = strip v (1,t) :=
    fun _ ↦ Prod.ext (u.target.trans v.target.symm) rfl
  constructor
  · intro he
    have hz : r.f i ∈ bars p q := hm.le
      ⟨r.cover.le (mem_range_self _),he.symm ▸ s.cover.le (mem_range_self _)⟩
    rcases hz with hx | hy
    · obtain ⟨t,ht⟩ := a.cover.ge hx
      rw [r.inj (ht.symm.trans (r.left t).symm),
        s.inj (he.symm.trans (ht.symm.trans (s.left t).symm))]
      exact left _
    · obtain ⟨t,ht⟩ := b.cover.ge hy
      rw [r.inj (ht.symm.trans (r.right t).symm),
        s.inj (he.symm.trans (ht.symm.trans (s.right t).symm))]
      exact right _
  · intro he
    have h₁ : u.f i.1 = v.f j.1 := congrArg Prod.fst he
    have h₂ : i.2 = j.2 := congrArg (@Prod.snd Sphere ↥unitInterval) he
    have hz : u.f i.1 = x ∨ u.f i.1 = y := hk.le ⟨u.mem _, h₁.symm ▸ v.mem _⟩
    rcases hz with hx | hy
    · have hi : i = (0,j.2) := Prod.ext (u.inj (hx.trans u.source.symm)) h₂
      have hj : j = (0,j.2) := Prod.ext (v.inj (h₁.symm.trans (hx.trans v.source.symm))) rfl
      exact (congrArg r.f hi).trans (((r.left _).trans (s.left _).symm).trans (congrArg s.f hj).symm)
    · have hi : i = (1,j.2) := Prod.ext (u.inj (hy.trans u.target.symm)) h₂
      have hj : j = (1,j.2) := Prod.ext (v.inj (h₁.symm.trans (hy.trans v.target.symm))) rfl
      exact (congrArg r.f hi).trans (((r.right _).trans (s.right _).symm).trans (congrArg s.f hj).symm)

theorem annuli : Annuli := by
  intro C D U V hC hD hU hV hd
  obtain ⟨p,q,hp⟩ := bridges hC hD hU hV hd
  have h : Gates p q := ⟨hC,hD,hU,hV,hd,hp⟩
  obtain ⟨A,B,E,F,S,T,ks,kt,hc,hm⟩ := h.cut
  let a := p.arc.trace
  let b := q.arc.trace
  obtain ⟨r⟩ := rectangle h ks a b
  obtain ⟨s⟩ := rectangle h kt a b
  obtain ⟨x,y,hx,hy,hxy⟩ := referencePoints
  obtain ⟨K,L,hk,hl,hq,hh⟩ := equatorJordan.twoArcs hx hy hxy
  let u := hk.trace
  let v := hl.trace
  have ha := (rectangle_align r u).merge (rectangle_align s v) (seams r s u v hm hh)
  rw [hc, ← union_prod, hq] at ha
  obtain ⟨e,he⟩ := ha.realize
  let i : ↥equator ≃ₜ Rim := (OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage Rim).symm
  let g := (Homeomorph.Set.prod equator (univ : Set ↥unitInterval)).trans
    (i.prodCongr (Homeomorph.Set.univ _))
  let f := e.trans g
  have hf : ∀ z, (z.val ∈ C ↔ (f z).2 = 0) ∧ (z.val ∈ D ↔ (f z).2 = 1) := by
    intro z
    obtain ⟨t,ht⟩ := ha.coversLeft.ge z.property
    have he' := congrArg Prod.snd (he t z ht.symm)
    change (f z).2 = _ at he'
    rw [he',← ht]
    cases t with
    | inl t => exact h.boundaries ks (subset_union_left.trans hc.le) r t
    | inr t => exact h.boundaries kt (subset_union_right.trans hc.le) s t
  exact ⟨f, fun z ↦ (hf z).1, fun z ↦ (hf z).2⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
