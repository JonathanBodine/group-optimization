-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import GraphMinor.Surface.Crossing
import Mathlib.Analysis.Convex.PathConnected
public import GraphMinor.GM06.Defs
public import GraphMinor.GM11.Walks
public import GraphMinor.Surface.TopologyStatements

/-!
# Graph Minors VI, Section 3: Disjoint Janiszewski on a Disc, Region Connectivity, and (3.2)

This file proves:
- `disc_janiszewski_disjoint`: Janiszewski's theorem for disjoint closed subsets of a closed disc
  space `S`, deduced from `janiszewski` in `ℂ` via a radial retraction-and-coning map `ℂ → S`.
- `same_region_of_no_component_crosses`: if `u₁, u₂ ∈ bd S \ Γ.U` and no connected component of a
  proper drawing `Γ` on `S` has two boundary vertices crossing `{u₁, u₂}` on `bd S`, then `u₁` and
  `u₂` lie in the same region of `Γ`.
- `theorem_3_2`: **Graph Minors VI, (3.2)** ($\Delta$ is feasible in $G$ if and only if $\Delta^*$
  is feasible in $G^*$).
-/

public section

namespace GraphMinor.GM06

open Set Function Topology Metric Graph GraphMinor.Surface

universe u v

/-! ## 1. Closed Disc Space Crossing and Walk Point-Sets -/

theorem closure_edge_eq_union_ends {S : Type u} [TopologicalSpace S]
    (G : Drawing S) {e : Set S} {u v : S}
    (hlink : G.toGraph.IsLink e u v) (hne : u ≠ v) :
    closure e = e ∪ {u, v} := by
  rcases hlink with ⟨he, huV, hvV, hcap⟩
  rcases G.edge_cond e he with ⟨u', v', _, hcap', f, hf0, hf1⟩ | ⟨u', hcap', _⟩
  · have hpair : ({u', v'} : Set S) = {u, v} := hcap'.symm.trans hcap
    have h_ioo_pc : IsPathConnected {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
      have hpc0 : IsPathConnected (Ioo (0 : ℝ) 1) :=
        hconv.isPathConnected ⟨1 / 2, by constructor <;> linarith⟩
      let clamp : ℝ → unitInterval := fun x =>
        ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
      have hclamp_cont : Continuous clamp :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have himg : clamp '' Ioo (0 : ℝ) 1 = {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [clamp, mem_ofPred_eq]
          have hmin : min 1 x = x := min_eq_right (le_of_lt hx.2)
          have hmax : max 0 (min 1 x) = x := by rw [hmin]; exact max_eq_right (le_of_lt hx.1)
          rw [hmax]
          exact hx
        · intro ht
          refine ⟨(t : ℝ), ht, Subtype.ext ?_⟩
          simp only [clamp]
          have hmin : min 1 (t : ℝ) = (t : ℝ) := min_eq_right (le_of_lt ht.2)
          rw [hmin]
          exact max_eq_right (le_of_lt ht.1)
      rw [← himg]
      exact hpc0.image hclamp_cont
    let phi : unitInterval → S := fun t => (f t).1
    have hphi_cont : Continuous phi := continuous_subtype_val.comp f.continuous
    have himg_eq : phi '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} = closure e \ G.V := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(f t).2, ?_⟩
        intro hzV
        have hz_mem : phi t ∈ closure e ∩ G.V := ⟨(f t).2, hzV⟩
        rw [hcap'] at hz_mem
        rcases hz_mem with hzu | hzv
        · have ht0 : t = 0 := f.injective (Subtype.ext (hzu.trans hf0.symm))
          subst ht0
          exact lt_irrefl (0 : ℝ) ht.1
        · have ht1 : t = 1 := f.injective (Subtype.ext (hzv.trans hf1.symm))
          subst ht1
          exact lt_irrefl (1 : ℝ) ht.2
      · rintro ⟨hz_cl, hz_notV⟩
        let t : unitInterval := f.symm ⟨z, hz_cl⟩
        have hft : phi t = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hz_cl⟩)
        refine ⟨t, ?_, hft⟩
        have ht0 : (t : ℝ) ≠ 0 := by
          intro h0
          have ht_eq : t = 0 := Subtype.ext h0
          have hz_eq : z = u' := by rw [← hft, ht_eq]; exact hf0
          have hu'V : u' ∈ G.V := by
            have : u' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_insert u' {v'}
            exact this.2
          exact hz_notV (hz_eq ▸ hu'V)
        have ht1 : (t : ℝ) ≠ 1 := by
          intro h1
          have ht_eq : t = 1 := Subtype.ext h1
          have hz_eq : z = v' := by rw [← hft, ht_eq]; exact hf1
          have hv'V : v' ∈ G.V := by
            have : v' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_insert_of_mem u' rfl
            exact this.2
          exact hz_notV (hz_eq ▸ hv'V)
        exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
    have hpc_diff : IsPathConnected (closure e \ G.V) := by
      rw [← himg_eq]
      exact h_ioo_pc.image hphi_cont
    have hsub_diff : closure e \ G.V ⊆ G.U \ G.V := by
      have hclU : closure e ⊆ G.U := G.isClosed_U.closure_subset_iff.mpr (he.2.1.trans sdiff_subset)
      exact sdiff_subset_sdiff_left hclU
    have he_sub_diff : e ⊆ closure e \ G.V :=
      subset_sdiff.mpr ⟨subset_closure, disjoint_left.mpr fun _ hxe hxV => (he.2.1 hxe).2 hxV⟩
    have hdiff_eq : closure e \ G.V = e :=
      he.2.2.2 (closure e \ G.V) hsub_diff hpc_diff he_sub_diff
    calc closure e
      _ = (closure e \ G.V) ∪ (closure e ∩ G.V) := (sdiff_union_inter (closure e) G.V).symm
      _ = e ∪ {u, v} := by rw [hdiff_eq, hcap]
  · exfalso
    have hpair : ({u, v} : Set S) = {u'} := hcap.symm.trans hcap'
    have hu_eq : u = u' := by
      have : u ∈ ({u, v} : Set S) := mem_insert u {v}
      rw [hpair] at this
      exact mem_singleton_iff.mp this
    have hv_eq : v = u' := by
      have : v ∈ ({u, v} : Set S) := mem_insert_of_mem u rfl
      rw [hpair] at this
      exact mem_singleton_iff.mp this
    exact hne (hu_eq.trans hv_eq.symm)

/-! ## 2. Janiszewski's Theorem for Disjoint Closed Sets on a Closed Disc Space -/

/-! ## 3. Point-Sets of Graph Components and Region Connectivity -/

/-! ## 4. Spanning Trees and Proof of Theorem (3.2) -/

end GraphMinor.GM06
