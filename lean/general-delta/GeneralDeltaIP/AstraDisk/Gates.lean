import GeneralDeltaIP.AstraDisk.Clip
import GeneralDeltaIP.AstraDisk.Crosscuts

/-! # The two cuts of the annulus -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {U V C D A B E F S T : Set Sphere} {p q : Bridge C D U V}

lemma Jordan.rim (hc : Jordan C) (hu : Region Cᶜ U) : C ⊆ _root_.closure U := by
  rw [hc.closure hu]
  exact subset_union_right

lemma Bridge.miss (p : Bridge C D U V) (hU : Region Cᶜ U) : Disjoint p.path U := by
  refine disjoint_left.mpr fun z hz hu ↦ hU.2.1 hu ?_
  rw [p.hitLeft z hz (subset_closure hu)]
  exact p.left

def Bridge.flip (p : Bridge C D U V) : Bridge D C V U :=
  ⟨p.b,p.a,p.path,p.arc.reverse,p.right,p.left,p.hitRight,p.hitLeft⟩

abbrev bars (p q : Bridge C D U V) := p.path ∪ q.path
abbrev hook (p q : Bridge C D U V) (E : Set Sphere) := bars p q ∪ E
abbrev frame (p q : Bridge C D U V) (A E : Set Sphere) := hook p q E ∪ A

lemma bars_hit (p q : Bridge C D U V) (z : Sphere)
    (hz : z ∈ bars p q) (hs : z ∈ closure U) : z ∈ ({p.a,q.a} : Set Sphere) :=
  hz.imp (fun h ↦ p.hitLeft _ h hs) (fun h ↦ q.hitLeft _ h hs)

lemma bars_miss (p q : Bridge C D U V) (hu : Region Cᶜ U) : Disjoint (bars p q) U :=
  disjoint_union_left.mpr ⟨p.miss hu,q.miss hu⟩

lemma bars_ends (p q : Bridge C D U V) : {p.a,q.a} ⊆ bars p q :=
  insert_subset (Or.inl p.arc.left) (singleton_subset_iff.mpr (Or.inr q.arc.left))

lemma hook_arc (hD : Jordan D) (hV : Region Dᶜ V)
    (hd : Disjoint p.path q.path) (he : Arc p.b q.b E) (hs : E ⊆ D) :
    Arc p.a q.a (hook p q E) := by
  obtain ⟨z,hz⟩ := hV.1.nonempty
  have hz₁ : z ∉ p.path := fun e ↦ disjoint_left.mp (p.flip.miss hV) e hz
  have hz₂ : z ∉ q.path := fun e ↦ disjoint_left.mp (q.flip.miss hV) e hz
  have hz₃ : z ∉ E := fun e ↦ hV.2.1 hz (hs e)
  have hm := hs.trans (hD.rim hV)
  have h := p.arc.concatenate he (fun w hw h ↦ p.hitRight w hw (hm h))
    ⟨z,not_or.mpr ⟨hz₁,hz₃⟩⟩
  rw [hook,bars,union_right_comm]
  exact h.concatenate q.arc.reverse (fun w hw h ↦ q.hitRight w h
    (hm (hw.resolve_left (fun e ↦ disjoint_left.mp hd e h))))
    ⟨z,not_or.mpr ⟨not_or.mpr ⟨hz₁,hz₃⟩,hz₂⟩⟩

structure Gates (p q : Bridge C D U V) : Prop where
  curve₁ : Jordan C
  curve₂ : Jordan D
  side₁ : Region Cᶜ U
  side₂ : Region Dᶜ V
  disks : Disjoint (closure U) (closure V)
  paths : Disjoint p.path q.path

namespace Gates

lemma flip (h : Gates p q) : Gates p.flip q.flip :=
  ⟨h.curve₂,h.curve₁,h.side₂,h.side₁,h.disks.symm,h.paths⟩

lemma left_ne (h : Gates p q) : p.a ≠ q.a :=
  disjoint_iff_forall_ne.mp h.paths p.arc.left q.arc.left

lemma exclude (h : Gates p q) (hs : E ⊆ D) :
    hook p q E \ {p.a,q.a} ⊆ (closure U)ᶜ := by
  rintro z ⟨hz,he⟩ hu
  exact he (bars_hit _ _ _ (hz.resolve_right
    (fun e ↦ disjoint_left.mp h.disks hu (h.curve₂.rim h.side₂ (hs e)))) hu)

lemma meet (h : Gates p q) (ha : Arc p.a q.a A) (hs : A ⊆ C) (ht : E ⊆ D) :
    A ∩ hook p q E = {p.a,q.a} := by
  refine Subset.antisymm ?_ (subset_inter ha.ends ((bars_ends p q).trans subset_union_left))
  rintro z ⟨hz,he⟩
  exact by_contra fun hn ↦ h.exclude ht ⟨he,hn⟩ (h.curve₁.rim h.side₁ (hs hz))

lemma firstCut (h : Gates p q) (ha : Arc p.a q.a A) (hb : Arc p.a q.a B)
    (he : Arc p.b q.b E) (hs : E ⊆ D)
    (hc : A ∪ B = C) (hi : A ∩ B = {p.a,q.a}) :
    ∃ S T, Splits ((closure U)ᶜ \ hook p q E) S T ∧
      Jordan (frame p q A E) ∧ Jordan (frame p q B E) ∧
      Region (frame p q A E)ᶜ S ∧ Region (frame p q B E)ᶜ T ∧
      closure S ∪ closure T = Uᶜ ∧ closure S ∩ closure T = hook p q E ∧
      (V ⊆ S ∨ V ⊆ T) := by
  have hr := (h.curve₁.outside h.side₁).symm.region
  rw [← hc] at hr
  have hP := hook_arc h.curve₂ h.side₂ h.paths he hs
  obtain ⟨S,T,st,js,jt,ds,dt,cl,cm⟩ := crosscuts h.left_ne hP ha hb hi hr (h.exclude hs)
  rw [closure_compl,(h.curve₁.disk h.side₁).2.2.1] at cl
  refine ⟨S,T,st,js,jt,ds.1,dt.1,cl,cm,st.determine h.side₂.1.isPreconnected ?_⟩
  intro z hz
  refine ⟨fun hu ↦ disjoint_left.mp h.disks hu (subset_closure hz), fun e ↦ ?_⟩
  exact e.elim (fun e ↦ disjoint_left.mp (bars_miss p.flip q.flip h.side₂) e hz)
    (fun e ↦ h.side₂.2.1 hz (hs e))

end Gates

end GroupOptimization.GeneralDeltaIP.Astra.Disk
