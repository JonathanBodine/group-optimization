import GeneralDeltaIP.AstraDisk.Gates

/-! # Cutting the annulus into two disks (8.12) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {U V C D A B E F S T W : Set Sphere} {p q : Bridge C D U V}

structure AnnularHalf (p q : Bridge C D U V) (A E S : Set Sphere) : Prop where
  lower : Arc p.a q.a A
  upper : Arc p.b q.b E
  onLower : A ⊆ C
  onUpper : E ⊆ D
  jordan : Jordan (frame p q A E)
  region : Region (frame p q A E)ᶜ S

namespace Gates

lemma secondCut (h : Gates p q) (hb : Arc p.a q.a B) (hb' : B ⊆ C)
    (he : Arc p.b q.b E) (hf : Arc p.b q.b F) (hd : E ∪ F = D) (hi : E ∩ F = {p.b,q.b})
    (jt : Jordan (frame p q B E)) (ht : Region (frame p q B E)ᶜ T) (hvt : V ⊆ T) :
    ∃ W, AnnularHalf p q B F W ∧ closure V ∪ closure W = closure T ∧
      closure V ∩ closure W = F := by
  have hm : E ∩ hook p.flip q.flip B = {p.b,q.b} :=
    h.flip.meet he (subset_union_left.trans hd.le) hb'
  have hm' : F ∩ hook p.flip q.flip B = {p.b,q.b} :=
    h.flip.meet hf (subset_union_right.trans hd.le) hb'
  have hT : E ∪ hook p.flip q.flip B = frame p q B E := by
    change E ∪ (bars p q ∪ B) = (bars p q ∪ E) ∪ B
    rw [← union_assoc, union_comm E]
  have hW : F ∪ hook p.flip q.flip B = frame p q B F := by
    change F ∪ (bars p q ∪ B) = (bars p q ∪ F) ∪ B
    rw [← union_assoc, union_comm F]
  have hs : F \ {p.b,q.b} ⊆ T := by
    rintro z ⟨hz,hn⟩
    have hx := closure_mono hvt (h.curve₂.rim h.side₂ (hd ▸ Or.inr hz : z ∈ D))
    rw [jt.closure ht, ← hT] at hx
    exact hx.resolve_right (fun e ↦ e.elim (fun e' ↦ hn (hi ▸
      show z ∈ E ∩ F from ⟨e', hz⟩)) (fun e' ↦ hn (hm' ▸
      show z ∈ F ∩ hook p.flip q.flip B from ⟨hz,e'⟩)))
  have hr := hook_arc h.curve₁ h.side₁ h.flip.paths hb hb'
  rw [← hT] at ht
  obtain ⟨X,W,hX,_,jw,dx,dw,hcl,hmeet⟩ := crosscuts h.flip.left_ne hf he hr hm ht hs
  rw [hW] at jw dw
  rw [union_comm F E, hd] at dx
  have hxv : X = V := by
    rcases (h.curve₂.outside h.side₂).classify dx.1 with h' | h'
    · exact h'
    · have hx : p.a ∈ X := by
        rw [h']
        exact fun e ↦ disjoint_left.mp h.disks (h.curve₁.rim h.side₁ p.left) e
      exact (ht.2.1 (hX.region.2.1 hx).1 (Or.inr (Or.inr hb.left))).elim
  subst X
  exact ⟨W, ⟨hb,hf,hb',subset_union_right.trans hd.le,jw,dw.1⟩,hcl,hmeet⟩

private lemma finishCut (h : Gates p q) (ha : Arc p.a q.a A) (hb : Arc p.a q.a B)
    (he : Arc p.b q.b E) (hf : Arc p.b q.b F) (hc : A ∪ B = C)
    (hd : E ∪ F = D) (hi : E ∩ F = {p.b,q.b})
    (js : Jordan (frame p q A E)) (jt : Jordan (frame p q B E))
    (hs : Region (frame p q A E)ᶜ S) (ht : Region (frame p q B E)ᶜ T)
    (hcl : closure S ∪ closure T = Uᶜ) (hm : closure S ∩ closure T = hook p q E)
    (hvt : V ⊆ T) : ∃ W, AnnularHalf p q A E S ∧ AnnularHalf p q B F W ∧
      closure S ∪ closure W = (U ∪ V)ᶜ ∧ closure S ∩ closure W = bars p q := by
  obtain ⟨W,half,hw,hmeet⟩ := h.secondCut hb (subset_union_right.trans hc.le) he hf hd hi jt ht hvt
  have hv : Disjoint (hook p q E) V :=
    disjoint_union_left.mpr ⟨bars_miss p.flip q.flip h.side₂,
      disjoint_left.mpr fun z hz e ↦ h.side₂.2.1 e (hd ▸ show z ∈ E ∪ F from Or.inl hz)⟩
  have hwv : Disjoint (closure W) V := by
    refine disjoint_left.mpr fun z hz hz' ↦ h.side₂.2.1 hz' ?_
    exact (subset_union_right.trans hd.le) (hmeet ▸
      show z ∈ closure V ∩ closure W from ⟨subset_closure hz',hz⟩)
  have hsv : Disjoint (closure S) V := disjoint_left.mpr fun z hz hz' ↦
    disjoint_left.mp hv (hm ▸ show z ∈ closure S ∩ closure T from
      ⟨hz,subset_closure (hvt hz')⟩) hz'
  refine ⟨W,⟨ha,he,subset_union_left.trans hc.le,subset_union_left.trans hd.le,js,hs⟩,half,?_,?_⟩
  · have hcv : closure V = V ∪ (E ∪ F) := by rw [hd,h.curve₂.closure h.side₂]
    have heS : E ⊆ closure S := (subset_union_right.trans subset_union_left).trans (js.rim hs)
    have hfW : F ⊆ closure W := (subset_union_right.trans subset_union_left).trans
      (half.jordan.rim half.region)
    rw [← hw,hcv] at hcl
    ext z
    have hx := Set.ext_iff.mp hcl z
    have hvS : z ∈ closure S → z ∉ V := fun h ↦ disjoint_left.mp hsv h
    have hvW : z ∈ closure W → z ∉ V := fun h ↦ disjoint_left.mp hwv h
    simp only [mem_union,mem_compl_iff] at hx ⊢
    grind
  · refine Subset.antisymm ?_ (subset_inter
      ((subset_union_left.trans subset_union_left).trans (js.rim hs))
      ((subset_union_left.trans subset_union_left).trans (half.jordan.rim half.region)))
    rintro z ⟨hz,hw'⟩
    have ht' : z ∈ closure T := hw ▸ show z ∈ closure V ∪ closure W from Or.inr hw'
    have hh : z ∈ hook p q E := hm ▸ show z ∈ closure S ∩ closure T from ⟨hz,ht'⟩
    refine hh.elim id fun ez ↦ ?_
    have vh := h.curve₂.rim h.side₂ (hd ▸ show z ∈ E ∪ F from Or.inl ez)
    have fz : z ∈ F := hmeet ▸ show z ∈ closure V ∩ closure W from ⟨vh,hw'⟩
    exact bars_ends p.flip q.flip (hi ▸ show z ∈ E ∩ F from ⟨ez,fz⟩)

theorem cut (h : Gates p q) :
    ∃ A B E F S W, AnnularHalf p q A E S ∧ AnnularHalf p q B F W ∧
      closure S ∪ closure W = (U ∪ V)ᶜ ∧ closure S ∩ closure W = bars p q := by
  obtain ⟨A,B,ha,hb,hc,h₁⟩ := h.curve₁.twoArcs p.left q.left h.left_ne
  obtain ⟨E,F,he,hf,hd,h₂⟩ := h.curve₂.twoArcs p.right q.right h.flip.left_ne
  obtain ⟨S,T,_,js,jt,hs,ht,hcl,hm,hv⟩ := h.firstCut ha hb he
    (subset_union_left.trans hd.le) hc h₁
  rcases hv with hv | hv
  · refine ⟨B,A,E,F,T,?_⟩
    exact h.finishCut hb ha he hf ((union_comm _ _).trans hc) hd h₂ jt js ht hs
      ((union_comm _ _).trans hcl) ((inter_comm _ _).trans hm) hv
  · exact ⟨A,B,E,F,S,h.finishCut ha hb he hf hc hd h₂ js jt hs ht hcl hm hv⟩

end Gates

end GroupOptimization.GeneralDeltaIP.Astra.Disk
