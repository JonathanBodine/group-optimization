import GeneralDeltaIP.AstraDisk.RemoveArc
import GeneralDeltaIP.AstraDisk.Gates

/-! # Unions of two closed disks meeting along a boundary arc (D.54) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {C D U V A B E : Set Sphere} {x y : Sphere}

private lemma openUnion (hc : Jordan C) (hd : Jordan D) (hu : Region Cᶜ U)
    (hv : Region Dᶜ V) (ha : A ⊆ C ∩ D) (h : Disjoint U V)
    (he : Arc x y E) (hde : A ∪ E = D) (hae : A ∩ E = {x,y}) :
    U ∪ V ∪ (A \ {x,y}) ⊆ interior (closure U ∪ closure V) := by
  refine union_subset (union_subset
    (interior_maximal (subset_closure.trans subset_union_left) (hc.isOpen hu))
    (interior_maximal (subset_closure.trans subset_union_right) (hd.isOpen hv))) ?_
  rintro z ⟨hz,hn⟩
  have hz' : z ∈ Eᶜ := fun e ↦ hn (hae.le ⟨hz,e⟩)
  exact localCover hc hd hu hv h (ha hz).1 (ha hz).2 he.closed.isOpen_compl hz'
    fun _ hw ↦ (ha ((hde.ge hw.2).resolve_right hw.1)).1

private lemma connectedUnion (hc : Jordan C) (hd : Jordan D) (hu : Region Cᶜ U)
    (hv : Region Dᶜ V) (ha : A ⊆ C ∩ D) (ht : Arc x y A) :
    IsConnected (U ∪ V ∪ (A \ {x,y})) := by
  let M := A \ {x,y}
  have hs : M ⊆ closure U := sdiff_subset.trans
    ((ha.trans inter_subset_left).trans (hc.rim hu))
  have hs' : M ⊆ closure V := sdiff_subset.trans
    ((ha.trans inter_subset_right).trans (hd.rim hv))
  have h₁ := hu.1.subset_closure (show U ⊆ U ∪ M from subset_union_left)
    (union_subset subset_closure hs)
  have h₂ := hv.1.subset_closure (show V ⊆ V ∪ M from subset_union_left)
    (union_subset subset_closure hs')
  obtain ⟨z,hz⟩ := ht.middle
  simpa only [M,union_assoc,union_left_comm,union_comm,union_self] using
    h₁.union (show ((U ∪ M) ∩ (V ∪ M)).Nonempty from ⟨z,Or.inr hz,Or.inr hz⟩) h₂

theorem glueDisks : GlueDisks := by
  intro C D U V A x y hc hd hu hv ht hm ha B E
  obtain ⟨hb,hcb,hab⟩ := hc.arcComplement ht (ha.trans inter_subset_left)
  obtain ⟨he,hde,hae⟩ := hd.arcComplement ht (ha.trans inter_subset_right)
  change Arc x y B at hb
  change Arc x y E at he
  change A ∪ B = C at hcb
  change A ∪ E = D at hde
  change A ∩ B = {x,y} at hab
  change A ∩ E = {x,y} at hae
  have h₁ := (subset_union_right.trans hcb.le).trans (hc.rim hu)
  have h₂ := (subset_union_right.trans hde.le).trans (hd.rim hv)
  have hbe : B ∩ E = {x,y} :=
    Subset.antisymm (fun _ hz ↦ hab.le ⟨hm.le ⟨h₁ hz.1,h₂ hz.2⟩,hz.1⟩)
      (subset_inter hb.ends he.ends)
  have hi : Disjoint U V := disjoint_left.mpr fun _ hz hz' ↦
    hu.2.1 hz (ha (hm.le ⟨subset_closure hz,subset_closure hz'⟩)).1
  let W := U ∪ V ∪ (A \ {x,y})
  have hw : IsConnected W := connectedUnion hc hd hu hv ha ht
  have hw' : W ⊆ (B ∪ E)ᶜ := by
    rintro z ((hz|hz)|hz) h
    · exact hu.2.1 hz (h.elim (fun e ↦ hcb.le (Or.inr e))
        (fun e ↦ (ha (hm.le ⟨subset_closure hz,h₂ e⟩)).1))
    · exact hv.2.1 hz (h.elim (fun e ↦ (ha (hm.le ⟨h₁ e,subset_closure hz⟩)).2)
        (fun e ↦ hde.le (Or.inr e)))
    · exact hz.2 (h.elim (fun e ↦ hab.le ⟨hz.1,e⟩) (fun e ↦ hae.le ⟨hz.1,e⟩))
  obtain ⟨z,hz⟩ := hw.nonempty
  have hj := hb.join he hbe ⟨z,hw' hz⟩
  let K := closure U ∪ closure V
  have hk : IsClosed K := isClosed_closure.union isClosed_closure
  have hs : W ⊆ interior K := openUnion hc hd hu hv ha hi he hde hae
  have hk' : K ∩ (B ∪ E)ᶜ ⊆ W := by
    rintro z ⟨hz,hn⟩
    change z ∈ closure U ∪ closure V at hz
    rw [hc.closure hu,hd.closure hv,← hcb,← hde] at hz
    have hna : z ∉ ({x,y} : Set Sphere) := fun e ↦ hn (Or.inl (hb.ends e))
    rcases hz with (e|e)|(e|e)
    · exact Or.inl (Or.inl e)
    · exact Or.inr ⟨e.resolve_right (fun e ↦ hn (Or.inl e)),hna⟩
    · exact Or.inl (Or.inr e)
    · exact Or.inr ⟨e.resolve_right (fun e ↦ hn (Or.inr e)),hna⟩
  have hr : Region (B ∪ E)ᶜ W := by
    refine ⟨hw,hw',?_⟩
    intro T ht hwT ht'
    have hsub : T ⊆ interior K ∪ Kᶜ := by
      intro p hp
      by_cases e : p ∈ K
      · exact Or.inl (hs (hk' ⟨e,ht' hp⟩))
      · exact Or.inr e
    rcases ht.isPreconnected.subset_or_subset isOpen_interior hk.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsub with h | h
    · exact Subset.antisymm ((subset_inter (h.trans interior_subset) ht').trans hk') hwT
    · exact (h (hwT hz) (interior_subset (hs hz))).elim
  refine ⟨hb,he,hj,W,hj.disk hr,Subset.antisymm
    (closure_minimal (hs.trans interior_subset) hk) ?_⟩
  rw [← closure_union]
  exact closure_mono subset_union_left

end GroupOptimization.GeneralDeltaIP.Astra.Disk
