import GeneralDeltaIP.PerturbWeights.Basic
import GroupOptimization.LP.Product

/-! # Computing the perturbed weights in rational registers -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open GroupSFM.Machine

theorem tiltCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (tilt (w i))) := by
  change SP E (fun i ↦ Value.integerVector (w i)) at weights
  change SP E (fun i ↦ Value.integerVector (tilt (w i)))
  have two : SP E (fun _ ↦ .rat 2) :=
    ((Run.oneQ E).addQ (Run.oneQ E)).congr fun _ ↦ by norm_num
  have scale := two.powQ weights.len
  refine weights.len.vector fun _ l j ↦ ?_
  have high := (scale.pull l).mulQ ((weights.pull l).entry j)
  exact (high.addQ ((two.pull l).powQ j)).congr fun _ ↦ by simp [tilt]

end GroupOptimization.GeneralDeltaIP.Stable
