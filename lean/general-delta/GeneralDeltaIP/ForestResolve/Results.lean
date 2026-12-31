import GeneralDeltaIP.ForestReference.Results
import GeneralDeltaIP.ForestJoin.Results
import GeneralDeltaIP.ForestOpposite.Results
import GeneralDeltaIP.ForestUnary.Results
import GeneralDeltaIP.ForestScreen.Results
import GeneralDeltaIP.ForestCodes.Results

/-! # Recovering a single chart close to the original rational projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

theorem screen : Screen := screen_of classify

theorem align : Align := align_of alignOpposite

theorem joint : Joint := joint_of screen align (fun sub h ↦ clean_mono h sub)

theorem span_comparison [Fintype E] [Fintype V] (X Y : E → V → ℚ) :
    distance (rows Y) (rows X) ≤ finrank ℚ (colSpan (X - Y)) := by
  let Z := rows (X - Y)
  have add : rows X ≤ rows Y ⊔ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨t,rfl⟩,
      _,Submodule.subset_span ⟨t,rfl⟩,?_⟩
    funext e
    change Y e t + (X e t - Y e t) = X e t
    abel
  have sub : rows Y ≤ rows X ⊔ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨t,rfl⟩,
      _,Submodule.neg_mem _ (Submodule.subset_span ⟨t,rfl⟩),?_⟩
    funext e
    change X e t + -(X e t - Y e t) = Y e t
    abel
  have l := Submodule.finrank_mono (show rows Y ⊔ rows X ≤ rows X ⊔ Z from sup_le sub le_sup_left)
  have r := Submodule.finrank_mono (show rows Y ⊔ rows X ≤ rows Y ⊔ Z from sup_le le_sup_left add)
  rw [rank_columns]
  change distance _ _ ≤ finrank ℚ Z
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows Y) (rows X)
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows Y) Z
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows X) Z
  unfold distance
  omega

theorem resolve : Resolve := by
  intro V E _ _ T d C L P h root
  obtain ⟨B,comp,near⟩ := reference C L P h
  obtain ⟨a,x,y,sa,sx,sy,err⟩ := joint T C B root comp
  exact ⟨a,x,y,sa,sx,sy,(distance_triangle L (rows B) _).trans
    (Nat.add_le_add near ((span_comparison _ _).trans err))⟩

end GroupOptimization.GeneralDeltaIP.ForestLift
