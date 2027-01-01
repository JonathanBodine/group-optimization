import GeneralDeltaIP.AstraDisk.Sphere

/-! # Regions cut out by an ambient copy of the equator -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {U V W D C : Set Sphere}

lemma Region.include (h : Region D U) (hW : IsConnected W) (hs : W ⊆ D)
    (hmeet : (U ∩ W).Nonempty) : W ⊆ U := by
  have he := h.2.2 _ (h.1.union hmeet hW) subset_union_left (union_subset h.2.1 hs)
  exact (union_eq_left.mp he)

lemma partition_region (ho : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (he : U ∪ V = D) (hc : IsConnected U) : Region D U := by
  subst D
  refine ⟨hc, subset_union_left, ?_⟩
  intro W hW hw hsub
  rcases hW.isPreconnected.subset_or_subset ho hv hd hsub with h | h
  · exact Subset.antisymm h hw
  · obtain ⟨x, hx⟩ := hc.nonempty
    exact (disjoint_left.mp hd hx (h (hw hx))).elim

lemma partition_splits (ho : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (he : U ∪ V = D) (hc : IsConnected U) (hc' : IsConnected V) : Splits D U V := by
  subst D
  refine ⟨ho, hv, hd, rfl, partition_region ho hv hd rfl hc,
    partition_region hv ho hd.symm (union_comm _ _) hc', fun W hW ↦ ?_⟩
  rcases hW.1.isPreconnected.subset_or_subset ho hv hd hW.2.1 with h | h
  · exact Or.inl (hW.2.2 _ hc h subset_union_left).symm
  · exact Or.inr (hW.2.2 _ hc' h subset_union_right).symm

lemma Splits.symm (h : Splits D U V) : Splits D V U :=
  ⟨h.2.1, h.1, h.2.2.1.symm, (union_comm _ _).trans h.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.1, fun W hw ↦ (h.2.2.2.2.2.2 W hw).symm⟩

lemma Splits.classify (h : Splits D U V) (hw : Region D W) : W = U ∨ W = V :=
  h.2.2.2.2.2.2 W hw

lemma Splits.cover (h : Splits D U V) : U ∪ V = D := h.2.2.2.1

lemma Splits.apart (h : Splits D U V) : Disjoint U V := h.2.2.1

lemma Splits.region (h : Splits D U V) : Region D U := h.2.2.2.2.1

lemma Splits.determine (h : Splits D U V) (hW : IsPreconnected W) (hs : W ⊆ D) :
    W ⊆ U ∨ W ⊆ V :=
  hW.subset_or_subset h.1 h.2.1 h.apart (hs.trans h.cover.ge)

lemma Splits.outside (h : Splits Cᶜ U V) (hf : frontier U = C) :
    (closure U)ᶜ = V := by
  have hc := h.cover
  have hd := h.apart
  rw [h.1.frontier_eq] at hf
  have hs : U ⊆ closure U := subset_closure
  ext x
  have hu := Set.ext_iff.mp hc x
  have hu' := Set.ext_iff.mp hf x
  simp only [mem_union, mem_compl_iff, Set.mem_sdiff] at hu hu' ⊢
  grind

lemma Splits.transport (h : Splits D U V) (m : Sphere ≃ₜ Sphere) :
    Splits (m '' D) (m '' U) (m '' V) :=
  partition_splits (m.isOpenMap _ h.1) (m.isOpenMap _ h.2.1)
    (h.apart.image m.injective.injOn (subset_univ _) (subset_univ _))
    (by rw [← image_union, h.cover]) (m.isConnected_image.mpr h.region.1)
    (m.isConnected_image.mpr h.symm.region.1)

lemma hemispheres : Splits equatorᶜ south (mirror '' south) := by
  have hm := mirror.isConnected_image.mpr south_connected
  refine partition_splits south_open (mirror.isOpenMap _ south_open) ?_ ?_ south_connected hm
  · rw [south_mirror]
    exact disjoint_compl_right.mono_left subset_closure
  · rw [south_mirror, ← frontier_south, south_open.frontier_eq]
    grind

lemma image_reverse (m : Sphere ≃ₜ Sphere) (s : Set Sphere) : m.symm '' (m '' s) = s := by
  simp [image_image]

lemma image_forward (m : Sphere ≃ₜ Sphere) (s : Set Sphere) : m '' (m.symm '' s) = s :=
  image_reverse m.symm s

def Matches (e : C ≃ₜ Rim) (m : Sphere ≃ₜ Sphere) :=
  ∀ x : C, m x.val = ↑(e x).val

lemma Matches.image_eq {e : C ≃ₜ Rim} {m : Sphere ≃ₜ Sphere} (h : Matches e m) :
    m '' C = equator := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (e ⟨x, hx⟩).property, (h ⟨x, hx⟩).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (e.symm ⟨p, hp⟩).property, (h _).trans (by rw [e.apply_symm_apply])⟩

lemma Matches.splits {e : C ≃ₜ Rim} {m : Sphere ≃ₜ Sphere} (h : Matches e m) :
    Splits Cᶜ (m.symm '' south) (m.symm '' (mirror '' south)) := by
  have hs := hemispheres.transport m.symm
  rwa [← h.image_eq, m.symm.image_compl, image_reverse] at hs

lemma Matches.normalize {e : C ≃ₜ Rim} {m : Sphere ≃ₜ Sphere} (h : Matches e m)
    (hr : Region Cᶜ U) : ∃ f : Sphere ≃ₜ Sphere, Matches e f ∧ f '' U = south := by
  rcases h.splits.classify hr with rfl | rfl
  · exact ⟨m, h, image_forward _ _⟩
  · refine ⟨m.trans mirror, fun x ↦ ?_, ?_⟩
    · rw [Homeomorph.trans_apply, h x]
      exact mirror_fixes (mem_image_of_mem _ (e x).property)
    · rw [show ⇑(m.trans mirror) = mirror ∘ m from rfl, Set.image_comp, image_forward]
      exact image_reverse mirror south

end GroupOptimization.GeneralDeltaIP.Astra.Disk
