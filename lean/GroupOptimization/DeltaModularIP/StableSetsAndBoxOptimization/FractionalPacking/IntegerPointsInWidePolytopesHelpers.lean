import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

theorem integerPointsInWidePolytopes_aux_wide {R : Set (Fin k → ℝ)} {c : ℝ}
    (fin : R.Finite) (ne : R.Nonempty) (hw : c ≤ width (convexHull ℝ R)) :
    Shared.Gain.Wide R c := by
  let P := convexHull ℝ R
  let d (a : {a : Fin k → ℤ // a ≠ 0}) :=
    sSup ((fun x ↦ intVec ℝ a.val ⬝ᵥ x) '' P) - sInf ((fun x ↦ intVec ℝ a.val ⬝ᵥ x) '' P)
  have ext (a : {a : Fin k → ℤ // a ≠ 0}) :
      ∃ u ∈ R, ∃ v ∈ R, 0 ≤ d a ∧ d a ≤ intVec ℝ a.val ⬝ᵥ (u - v) := by
    let b := intVec ℝ a.val
    obtain ⟨u, hu, v, hv, h, top, bot⟩ := Shared.Gain.Hull.extrema fin ne b
    have lin : IsLinearMap ℝ (fun x ↦ b ⬝ᵥ x) :=
      ⟨dotProduct_add b, fun t z ↦ dotProduct_smul t b z⟩
    have hi : IsGreatest ((fun x ↦ b ⬝ᵥ x) '' P) (b ⬝ᵥ u) := by
      refine ⟨⟨u, subset_convexHull ℝ R hu, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact convexHull_min (s := R) (fun z hz ↦ top z hz) (convex_halfSpace_le lin _) hy
    have lo : IsLeast ((fun x ↦ b ⬝ᵥ x) '' P) (b ⬝ᵥ v) :=
      ⟨⟨v, subset_convexHull ℝ R hv, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact bot y hy⟩
    refine ⟨u, hu, v, hv, ?_⟩
    unfold d
    rw [hi.csSup_eq, lo.csInf_eq, dotProduct_sub]
    exact ⟨sub_nonneg.mpr h, le_rfl⟩
  have bd : BddBelow (Set.range d) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨_, _, _, _, h, _⟩ := ext a
    exact h
  intro a ha
  obtain ⟨u, hu, v, hv, _, le⟩ := ext ⟨a, ha⟩
  exact ⟨u, hu, v, hv, (hw.trans (ciInf_le bd ⟨a, ha⟩)).trans le⟩

end GroupOptimization.DeltaModularIP.StableBox
end
