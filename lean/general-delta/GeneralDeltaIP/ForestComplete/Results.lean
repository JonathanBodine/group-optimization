import GeneralDeltaIP.ForestComplete.Active
import GeneralDeltaIP.Cost.Cut
import GeneralDeltaIP.ForestSector.Results
import GeneralDeltaIP.ForestThin.Results
import GeneralDeltaIP.ForestPatch.Results

/-! # Gluing on the common forest and adding the untouched components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

theorem combine [Fintype E] (L : Submodule ℚ (E → ℚ)) (P : Set E)
    (X : Submodule ℚ (P → ℚ)) (Y : Submodule ℚ (↥(Pᶜ) → ℚ)) :
    distance L (cutSum P X Y) ≤ cutOrder L P +
      (2 * distance (project L P) X + 2 * distance (project L Pᶜ) Y) := by
  apply (distance_le_codimSum _ _).trans
  apply (codimSum_triangle L (cutSum P (project L P) (project L Pᶜ)) _).trans
  rw [codimSum_cutSum_project,codimSum_cutSum]
  exact Nat.add_le_add_left (Nat.add_le_add (codimSum_le_twice_distance _ _)
    (codimSum_le_twice_distance _ _)) _

theorem comparison : Comparison := by
  intro V E _ _ D k a z L cap close
  cases isEmpty_or_nonempty V with
  | inl empty =>
    let emptyE : IsEmpty E := ⟨fun e ↦ isEmptyElim (a e)⟩
    refine ⟨∅,0,by simp,fun t ↦ isEmptyElim t,?_⟩
    rw [Subsingleton.elim L (generated (0 : V → E → ℚ)),distance_self]
    exact Nat.zero_le _
  | inr liveV =>
    obtain ⟨A,M,h⟩ := localAtlas a z L cap close 4
    obtain ⟨T,P,sel⟩ := partition a z A h.apart
    obtain ⟨X,ok,bound⟩ := localMatch a z L cap close A M h T P sel
    have other := near a z L cap close (removed A) _ (h.signs 3) Pᶜ
      (inside_on (h.inside 3) sel.rest)
    rw [restricted] at other
    obtain ⟨Z,sign,eq⟩ := patch a z _ P X _ sel.split ok (signed_on (h.signs 3) Pᶜ)
    refine ⟨_,Z,h.total,sign,?_⟩
    rw [eq]
    apply (combine _ _ _ _).trans
    exact Nat.add_le_add ((thinCut a z L cap close _ _ sel.split).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.total) _))
      (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
        (Nat.mul_le_mul_left _ (other.trans (Nat.add_le_add_left h.total _))))

end GroupOptimization.GeneralDeltaIP.ForestLift
