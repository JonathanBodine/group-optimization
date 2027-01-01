import GeneralDeltaIP.AstraDisk.Gap

/-! # Spokes agree across a shared cut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

structure Seam (X A B U V W : Set Sphere) (Y : Sphere → Set Sphere) : Prop where
  closed : IsClosed A
  closed' : IsClosed B
  joint : A ∩ B ⊆ X
  sub : U ∪ V ⊆ W
  avoid : Disjoint U (closure V)
  avoid' : Disjoint V (closure U)
  cover : closure U ∪ closure V = closure W
  shared : closure U ∩ closure V ⊆ ⋃ p ∈ A ∩ B, Y p

lemma Seam.swap (s : Seam X A B U V W Y) : Seam X B A V U W Y := by
  refine ⟨s.closed',s.closed,?_,?_,s.avoid',s.avoid,?_,?_⟩
  · rw [inter_comm]; exact s.joint
  · rw [union_comm]; exact s.sub
  · rw [union_comm]; exact s.cover
  rw [inter_comm,inter_comm B]
  exact s.shared

lemma Fan.shared (h : Fan X A c U Y G) (s : Seam X A B U V W Y)
    (hx : x ∈ A ∩ X) (hz : z ∈ Y x) (hv : z ∈ closure V) (hc : z ≠ c) : x ∈ B := by
  obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp (s.shared ⟨(h.spoke x hx).2.2.1 hz,hv⟩)
  by_cases e : x = p
  · exact e.symm ▸ hp.2
  exact (hc ((h.meet x hx p ⟨hp.1,s.joint hp⟩ e).le ⟨hz,hz'⟩)).elim

lemma Fan.across (h : Fan X A c U Y G) (g : Fan X B c V Y G)
    (s : Seam X A B U V W Y) (hx : x ∈ A ∩ X) (hy : y ∈ B ∩ X) (ne : x ≠ y) :
    Y x ∩ Y y = {c} := by
  refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr
    ⟨(h.spoke x hx).2.1.left,(g.spoke y hy).2.1.left⟩)
  by_contra hc
  have xb := h.shared s hx hz.1 ((g.spoke y hy).2.2.1 hz.2) hc
  exact hc ((g.meet x ⟨xb,hx.2⟩ y hy ne).le hz)

lemma Fan.extend (h : Fan X A c U Y G) (g : Fan X B c V Y G)
    (s : Seam X A B U V W Y) (hx : x ∈ A ∩ X) :
    PTrace (Y x) ∧ Arc c x (Y x) ∧ Y x ⊆ closure W ∧ Y x ∩ (A ∪ B) ⊆ {x} := by
  obtain ⟨p,a,sub,hit⟩ := h.spoke x hx
  refine ⟨p,a,sub.trans ((subset_union_left.trans s.cover.le)),?_⟩
  rintro z ⟨hz,ha|hb⟩
  · exact hit ⟨hz,ha⟩
  by_cases hc : z = c
  · subst z
    have obtainHit := s.shared ⟨sub hz,g.rim hb⟩
    obtain ⟨q,hq,cq⟩ := mem_iUnion₂.mp obtainHit
    have eq : c = q := (g.spoke q ⟨hq.2,s.joint hq⟩).2.2.2 ⟨cq,hb⟩
    exact ((g.spoke q ⟨hq.2,s.joint hq⟩).2.1.ne eq).elim
  have xb := h.shared s hx hz (g.rim hb) hc
  exact (g.spoke x ⟨xb,hx.2⟩).2.2.2 ⟨hz,hb⟩

lemma Fan.miss (h : Fan X A c U Y G) (g : Fan X B c V Y G)
    (s : Seam X A B U V W Y) (gap : Gap X A D) (hx : x ∈ (A ∪ B) ∩ X) :
    Disjoint (G D) (Y x) := by
  rcases hx with ⟨ha|hb,hx⟩
  · exact h.avoid D gap x ⟨ha,hx⟩
  exact s.avoid.mono (h.disk D gap).2.2.2 (g.spoke x ⟨hb,hx⟩).2.2.1

end GroupOptimization.GeneralDeltaIP.Astra.Disk
