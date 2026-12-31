import GeneralDeltaChallenges.WallRegionReflect
import GeneralDeltaIP.WallRegionRefocus.Results

/-! # Projections on connected unions of marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem whole : Whole := by
  intro E M C _ _ U V t s model conn
  have part := coherent U t (Set.range t) Set.univ (by simpa using conn)
  rw [Set.image_univ] at part
  have eq : s ⁻¹' Set.range t = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ model.uses (Set.mem_range_self i)
  simpa only [eq] using model.joins _ part

theorem components_of_reflect (map : Reflect) : Components := by
  intro E M C _ _ _ U t s f clean shows X Y joined
  obtain ⟨Z,sub,bound,part⟩ := refocus U t X Y joined
  exact ⟨Z,sub,bound,(map U t s f clean shows).joins _ part⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
