import GeneralDeltaIP.MarkFlags.Results
import GeneralDeltaIP.MarkAdapt.Results
import GeneralDeltaIP.MarkOriginal.Results
import GeneralDeltaIP.MarkPanel.Results
import GeneralDeltaIP.MarkLayout.Cost
import GeneralDeltaIP.FlagLipschitz.Results
import GeneralDeltaIP.WingChop.Results

/-! # Counting disjoint nonregular groups on a comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem count : Count := by
  intro ι C _ _ n B p I M X e r V L hp bad reads comp exhibit
  obtain ⟨τ,f,H,b,layout,apart,cost⟩ := liftPanel (center B I) p M X e r V L comp
    (fun c ↦ (reads c).1) exhibit
  let c := fun i ↦ (τ i).val
  let D := fun i ↦ fiber p (c i)
  choose g hg using fun i ↦ adapt B p I (c i) (e (τ i)) hp (reads (τ i))
  let T := panel (center B I) H (e ∘ τ) f
  let W := assembly B D f g T
  let U := assembly B D f g (shape b)
  have high : n ≤ Flag.nonregularity U := manyFlags B D f g b layout
    (fun i ↦ bad _ (τ i).property) (fun i ↦ ⟨(hg i).1,(hg i).2.1⟩)
  have low : Flag.nonregularity W ≤ Flag.nonregularity B := by
    unfold W T D
    rw [original B p I c (e ∘ τ) f g H hp layout hg apart]
    exact chopFlags _ _ _
  have close : distance W U ≤ distance (project (center B I) X) V :=
    (assemblyCost B D f g T (shape b)).trans cost
  have h₁ := Flag.lipschitz U W
  have h₂ := codimSum_le_twice_distance U W
  rw [distance_comm] at h₂
  omega

end GroupOptimization.GeneralDeltaIP.Mark
