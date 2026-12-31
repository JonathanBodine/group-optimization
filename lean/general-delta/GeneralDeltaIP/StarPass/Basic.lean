import GeneralDeltaIP.StarEquivalent.Results
import GeneralDeltaIP.StarAnchor.Results

/-! # Membership on the full deletion domain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

theorem pass : Pass := by
  intro N m r H a z Y v h
  let l := a ∘ (Subtype.val : Y → Fin N)
  let u := z ∘ (Subtype.val : Y → Fin N)
  let U := star l u v
  let L := project (Cap.rowSpace H) Y
  have eq : project (tension (ZMod 2) a z) Y = tension (ZMod 2) l u := by
    rw [project,tension,← LinearMap.range_comp]
    rfl
  rw [eq] at h
  obtain ⟨x,hx,zero,matchStar⟩ := mem_sectionSpace.mp (recover l u v L h)
  have total : restrictCoords ℚ Y (trial H Y (star a z v)) = x := by
    funext e
    by_cases he : e ∈ U
    · exact (sameSign H Y (star a z v) ⟨e,he⟩).trans
        (congrFun matchStar (⟨e,he⟩ : U)).symm
    have out : e.val ∉ star a z v := he
    rw [restrictCoords_apply,trial,ite_eq_right out]
    exact (congrFun zero (⟨e,he⟩ : ↥(Uᶜ))).symm
  unfold accepts
  rw [total]
  exact hx

end GroupOptimization.GeneralDeltaIP.StarCode
