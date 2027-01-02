import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestLimits
import GroupOptimization.DeltaModularIP.Shared.ForestLift.ForestComplete

/-! # Stitching the merged forest chart to the last local chart -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarRepair Binary
open scoped Classical

theorem stitch_of (haveViews : (
    open Finset Matrix Module Function Cap Saturation in
    open StarCode in
    open GroupSFM GroupSFM.Machine Gain.Reading Subdivision in
    ∀ {N m d k b : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      rho L ≤ d → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ {A X}, Atlas L a z A X b → ∀ {T P}, Sector a z A T P →
      ∃ (w : FitsTable (views a z A X T P) P) (F : Set P),
        Common (w.chart T) (project L P) F (k + Nat.log 2 d + 4*b))) :
    open Finset Matrix Module Function Cap Saturation in
    open StarCode in
    open GroupSFM GroupSFM.Machine Gain.Reading Subdivision in
    ∀ {N m d k : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      rho L ≤ d → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ {A X}, Atlas L a z A X (d * budget d k) → ∀ {T P}, Sector a z A T P →
        Marked a z (removed A) (stitch a z A X T P) ∧
        distance L (generated (stitch a z A X T P)) ≤ editBound d k := by
  intro N m d k a z L cap close A X atlas T P sector
  obtain ⟨w,F,common⟩ := haveViews a z L cap close atlas sector
  obtain ⟨fixed,bound⟩ := merge T w sector.valid sector.root sector.links _ F common
  have other := near a z L cap close (removed A) _ (atlas.signs 3) Pᶜ
    (inside_on (atlas.inside 3) sector.rest)
  rw [restricted] at other
  obtain ⟨sign,eq⟩ := patch_sides sector.split ((sector.mark _).mp fixed)
    (signed_on (atlas.signs 3) Pᶜ) (stitch a z A X T P)
    (fun _ e ↦ ite_eq_left e.property) (fun _ e ↦ ite_eq_right e.property)
  refine ⟨sign,?_⟩
  rw [eq]
  apply (combine _ _ _ _).trans
  exact Nat.add_le_add ((thinCut a z L cap close _ _ sector.split).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ atlas.total) _))
    (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
      (Nat.mul_le_mul_left _ (other.trans (Nat.add_le_add_left atlas.total _))))

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # A common pivot set for the three computed views -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift Binary
open scoped Classical

theorem views_ok :
    open Finset Matrix Module Function Cap Saturation in
    open StarRepair StarCode in
    open GroupSFM GroupSFM.Machine Gain.Reading Subdivision in
    ∀ {N m d k b : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      rho L ≤ d → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ {A X}, Atlas L a z A X b → ∀ {T P}, Sector a z A T P →
      ∃ (w : FitsTable (views a z A X T P) P) (F : Set P),
        Common (w.chart T) (project L P) F (k + Nat.log 2 d + 4*b) := by
  intro N m d k b a z L cap close A X trial T P h
  obtain ⟨B,sel⟩ := pick a z A T P h
  have given := local_basis cap close trial h B sel.2.1
  have good (i : View) :=
    makeForm a z A T P h B sel (X i.castSucc) (trial.signs i.castSucc)
  have w : FitsTable (views a z A X T P) P := by
    refine ⟨fun i ↦ (good i).1.1,fun e i ↦ (good i).1.2.1 e,
      fun e i ↦ (good i).1.2.2 e,h.seen,?_⟩
    intro e he
    by_cases both : a e ∈ live T ∧ z e ∈ live T
    · exact Or.inl (h.full e he both.1 both.2)
    exact Or.inr (funext fun i ↦ ((good i).2.1 ⟨e,he⟩).resolve_left both)
  refine ⟨w,Set.range B.atEdge,?_⟩
  exact common_of_pivots pivotRank (w.chart T) B (project L P)
    (fun i e t ↦ X i.castSucc t e.val) given
    (fun i ↦ (good i).2.2.1) (fun i ↦ (good i).2.2.2)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # The stitched comparison has the original error bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

theorem stitch_ok :
    open GroupSFM GroupSFM.Machine Gain.Reading Subdivision in
    ∀ {N m d k : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      rho L ≤ d → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ {A X}, Atlas L a z A X (d * budget d k) → ∀ {T P}, Sector a z A T P →
        Marked a z (removed A) (stitch a z A X T P) ∧
        distance L (generated (stitch a z A X T P)) ≤ editBound d k := stitch_of views_ok

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end
