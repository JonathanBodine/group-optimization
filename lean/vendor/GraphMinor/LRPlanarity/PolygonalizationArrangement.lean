-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.FunProp

/-!
# Intersections in a finite segment arrangement

Part IV, Section 7a of the planarity note splits segments at isolated
intersections and at the ends of collinear overlaps. The intersection of
two segments is empty or another segment, possibly reduced to one point.
This follows by pulling the intersection back to the parameter interval
of one segment. The preimage is compact and convex, hence a closed interval.
-/

public section
namespace GraphMinor.LRPlanarity

open Set

/-- A compact connected part of a straight segment is another straight
segment. This keeps pieces straight when the arrangement is split at a
new vertex in Part IV, Section 7a. -/
theorem compact_connected_subset_segment {C : Set ℂ} {a b : ℂ}
    (hC : IsCompact C) (hconn : IsPreconnected C) (hne : C.Nonempty)
    (hsub : C ⊆ segment ℝ a b) :
    ∃ x y : ℂ, C = segment ℝ x y := by
  by_cases hab : a = b
  · subst b
    rw [segment_same] at hsub
    obtain ⟨x, hx⟩ := hne
    have hxa : x = a := mem_singleton_iff.mp (hsub hx)
    refine ⟨a, a, ?_⟩
    rw [segment_same]
    exact hsub.antisymm (singleton_subset_iff.mpr (hxa ▸ hx))
  · let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap a b
    let τ : ℂ → ℝ := fun z => ((z - a) / (b - a)).re
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun he => hab he.symm)
    have hτ : Continuous τ := by dsimp only [τ]; fun_prop
    have hτf : ∀ t, τ (f t) = t := by
      intro t
      dsimp only [τ, f]
      simp [AffineMap.lineMap_apply_module', Complex.real_smul, hba]
    have hfτ : ∀ z ∈ C, f (τ z) = z := by
      intro z hz
      have hm := hsub hz
      rw [segment_eq_image_lineMap] at hm
      obtain ⟨t, _, rfl⟩ := hm
      exact congrArg f (hτf t)
    let T := τ '' C
    have hTc : IsCompact T := hC.image hτ
    have hTn : T.Nonempty := hne.image τ
    have hTi : T = Icc (sInf T) (sSup T) :=
      eq_Icc_of_connected_compact ⟨hTn, hconn.image τ hτ.continuousOn⟩ hTc
    have hle : sInf T ≤ sSup T := csInf_le hTc.bddBelow (hTc.sSup_mem hTn)
    have himg : f '' T = C := by
      change f '' (τ '' C) = C
      rw [← image_comp]
      exact (image_congr hfτ).trans (image_id C)
    refine ⟨f (sInf T), f (sSup T), ?_⟩
    calc
      C = f '' T := himg.symm
      _ = f '' Icc (sInf T) (sSup T) := congrArg (fun J : Set ℝ => f '' J) hTi
      _ = f '' segment ℝ (sInf T) (sSup T) := by rw [segment_eq_Icc hle]
      _ = segment ℝ (f (sInf T)) (f (sSup T)) := image_segment ℝ f _ _

end GraphMinor.LRPlanarity
