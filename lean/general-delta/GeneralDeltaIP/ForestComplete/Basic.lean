import GeneralDeltaChallenges.ForestComplete
import GeneralDeltaIP.Binary.Projection

/-! # Restricting the signed comparisons to the common forest -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

theorem inside_on {J W : Set E} {X : Submodule ℚ (E → ℚ)}
    (le : project X J ≤ project L J) (sub : W ⊆ J) : project X W ≤ project L W := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := le (mem_project.mpr ⟨x,hx,rfl⟩)
  exact ⟨y,hy,funext fun e ↦ congrFun eq ⟨e,sub e.property⟩⟩

theorem double_inside {J : Set E} {X : Submodule ℚ (E → ℚ)}
    (le : project X J ≤ project L J) (P : Set E) :
    project (project X P) {e : P | e.val ∈ J} ≤ project (project L P) {e : P | e.val ∈ J} := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨y,hy,eq⟩ := le (mem_project.mpr ⟨x,hx,rfl⟩)
  exact ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,funext fun e ↦ congrFun eq ⟨e.val.val,e.property⟩⟩

theorem restricted (M : V → E → ℚ) (P : Set E) :
    project (generated M) P = generated (fun v (e : P) ↦ M v e) := by
  rw [project,generated,Submodule.map_span,← Set.range_comp]
  rfl

theorem signed_on {S : Finset V} {N : V → E → ℚ} (ok : Marked a z S N) (P : Set E) :
    Marked (a ∘ (Subtype.val : P → E)) (z ∘ Subtype.val) S (fun v e ↦ N v e) :=
  fun v e ↦ ok v e

theorem Sector.mark (h : Sector a z A T P) (X : P → V → ℚ) :
    Fixed T (a ∘ Subtype.val) (z ∘ Subtype.val) X ↔
    Marked (a ∘ Subtype.val) (z ∘ Subtype.val) (removed A) (fun t e ↦ X e t) := by
  have eq (e : P) (t : V) : (t ∈ live T ∧ (t = a e ∨ t = z e)) ↔
      (t ∉ removed A ∧ e ∈ star (a ∘ Subtype.val) (z ∘ Subtype.val) t) := by
    simp only [StarRepair.star,Set.mem_ofPred_eq,Function.comp_apply]
    constructor
    · rintro ⟨act,hit⟩
      exact ⟨(h.liveOn _ e.property _ hit).mp act,h.links e e.property,hit.imp Eq.symm Eq.symm⟩
    rintro ⟨act,hit⟩
    have same := hit.2.imp Eq.symm Eq.symm
    exact ⟨(h.liveOn _ e.property _ same).mpr act,same⟩
  unfold Fixed Marked polarity
  simp only [Function.comp_apply,eq]
  exact forall_comm

end GroupOptimization.GeneralDeltaIP.ForestLift
