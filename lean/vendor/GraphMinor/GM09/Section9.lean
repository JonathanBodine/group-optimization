-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.Basic
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section2a
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section11b
import GraphMinor.GM06.Section3Dual
import Mathlib.Data.Set.Card

/-!
# Graph Minors IX, Section 9: Removing a Rural Neighborhood

This file formalizes Section 9 (pages 62–63) of N. Robertson and P. D. Seymour,
*Graph Minors. IX. Disjoint crossed paths*, J. Combin. Theory Ser. B **49** (1990) 40–77.
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Function Topology Metric Graph GraphMinor GraphMinor.Surface GraphMinor.GM06

universe u v w

variable {α : Type u} {β : Type v}

/-! ## Topological and Disc-Crossing Lemmas for Rural Presentations -/

theorem closure_edge_diff_V_eq {S : Type w} [TopologicalSpace S]
    (G : Drawing S) {e : Set S} (he : e ∈ G.E) :
    closure e \ G.V = e := by
  rcases G.toGraph.exists_isLink_of_mem_edgeSet he with ⟨u, v, hlink⟩
  by_cases hne : u ≠ v
  · have hcl := closure_edge_eq_union_ends G hlink hne
    have hcap : closure e ∩ G.V = {u, v} := hlink.2.2.2
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx_cl, hx_nV⟩
      rw [hcl] at hx_cl
      rcases hx_cl with hxe | hxe_uv
      · exact hxe
      · exfalso
        have : x ∈ closure e ∩ G.V := by rw [hcap]; exact hxe_uv
        exact hx_nV this.2
    · intro hxe
      exact ⟨subset_closure hxe, fun hxV => (he.2.1 hxe).2 hxV⟩
  · push Not at hne
    subst hne
    rcases G.edge_cond e he with ⟨u', v', huv', hcap', _⟩ | ⟨u', hcap', ⟨f⟩⟩
    · exfalso
      have hpair : ({u', v'} : Set S) = {u, u} := hcap'.symm.trans hlink.2.2.2
      rw [pair_eq_singleton] at hpair
      have hu' : u' = u := by
        have : u' ∈ ({u', v'} : Set S) := mem_insert u' {v'}
        rwa [hpair, mem_singleton_iff] at this
      have hv' : v' = u := by
        have : v' ∈ ({u', v'} : Set S) := mem_insert_of_mem u' rfl
        rwa [hpair, mem_singleton_iff] at this
      exact huv' (hu'.trans hv'.symm)
    · have hu'_cl : u' ∈ closure e := by
        have : u' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_singleton u'
        exact this.1
      let v₀ : Circle := f.symm ⟨u', hu'_cl⟩
      have hfv₀ : (f v₀).1 = u' := congrArg Subtype.val (f.apply_symm_apply ⟨u', hu'_cl⟩)
      obtain ⟨g⟩ := nonempty_homeomorph_Ioo_nextSegment (finite_singleton v₀) (mem_singleton v₀)
      have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
      have hpc_ioo : IsPathConnected (Ioo (0 : ℝ) 1) :=
        hconv.isPathConnected ⟨1 / 2, by constructor <;> linarith⟩
      let psi : Ioo (0 : ℝ) 1 → S := fun t => (f (g t).1).1
      have hpsi_cont : Continuous psi :=
        continuous_subtype_val.comp (f.continuous.comp (continuous_subtype_val.comp g.continuous))
      have himg_eq : range psi = closure e \ G.V := by
        ext z
        simp only [mem_range, mem_sdiff, psi]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨(f (g t).1).2, fun hzV => ?_⟩
          have hz_in : (f (g t).1).1 ∈ closure e ∩ G.V := ⟨(f (g t).1).2, hzV⟩
          rw [hcap', mem_singleton_iff] at hz_in
          have heq : (g t).1 = v₀ :=
            f.injective (Subtype.ext (hz_in.trans hfv₀.symm))
          exact (g t).2.1 heq
        · rintro ⟨hz_cl, hz_nV⟩
          let w : Circle := f.symm ⟨z, hz_cl⟩
          have hfw : (f w).1 = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hz_cl⟩)
          have hw_seg : w ∈ nextSegment {v₀} v₀ := by
            refine ⟨fun hwv₀ => ?_, fun y hy => by simp at hy⟩
            have hzu' : z = u' := by rw [← hfw, hwv₀, hfv₀]
            have hu'V : u' ∈ G.V := by
              have : u' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_singleton u'
              exact this.2
            exact hz_nV (hzu' ▸ hu'V)
          refine ⟨g.symm ⟨w, hw_seg⟩, ?_⟩
          have hg : (g (g.symm ⟨w, hw_seg⟩)).1 = w :=
            congrArg Subtype.val (g.apply_symm_apply ⟨w, hw_seg⟩)
          rw [hg, hfw]
      have hpc_diff : IsPathConnected (closure e \ G.V) := by
        have : PathConnectedSpace (Ioo (0 : ℝ) 1) :=
          isPathConnected_iff_pathConnectedSpace.mp hpc_ioo
        rw [← himg_eq, ← image_univ]
        exact isPathConnected_univ.image hpsi_cont
      have hsub_diff : closure e \ G.V ⊆ G.U \ G.V := by
        have hclU : closure e ⊆ G.U := G.isClosed_U.closure_subset_iff.mpr (he.2.1.trans sdiff_subset)
        exact sdiff_subset_sdiff_left hclU
      have he_sub_diff : e ⊆ closure e \ G.V :=
        subset_sdiff.mpr ⟨subset_closure, disjoint_left.mpr fun _ hxe hxV => (he.2.1 hxe).2 hxV⟩
      exact he.2.2.2 (closure e \ G.V) hsub_diff hpc_diff he_sub_diff

/-! ## Restriction of a cyclic permutation and fences -/



/-! ## Subgraph helpers for rural neighborhoods -/

/-! ## Section 9 configurations and minimum weight -/

/-! ## Proof of Claim (3) (page 62) -/

/-! ## Proof of Claim (4) (page 62) -/

/-! ## Proof of Claim (5) and (9.1) (pages 62–63) -/

end GraphMinor.GM09
