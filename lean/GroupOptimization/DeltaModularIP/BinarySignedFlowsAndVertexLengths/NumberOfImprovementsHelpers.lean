import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.ImprovementStepHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

theorem numberOfImprovements_aux_step (H : SignedGraph (Fin n) (Fin m))
    (b : Fin n → ℤ) (c y x : Fin m → ℤ) (hy : Feasible H b y) (hx : Feasible H b x)
    (F : Finset (Fin m)) (hf : Improvement H c y F) :
    Feasible H b (flip y (indicator F)) ∧
    c ⬝ᵥ y - c ⬝ᵥ x ≤ m * (c ⬝ᵥ y - c ⬝ᵥ flip y (indicator F)) := by
  obtain ⟨hn,hch,v,hv,he,hl⟩ := hf
  have eq : flip y (indicator F) = Cone.Moves.toggle y (indicator F) := by
    funext i
    rcases hy.1 i with h|h <;> simp [SignedFlows.flip,Cone.Moves.toggle,h]
    ring
  rw [eq]
  refine ⟨⟨Cone.Moves.toggle_bits _ _ hch.1,?_⟩,?_⟩
  · rw [numberOfImprovements_aux_flip _ _ _ hy.1,hy.2,hch.2,add_zero]
  let z := Cone.Moves.toggle y x
  have hz : Change H y z := by
    refine ⟨Cone.Moves.toggle_bits _ _ hx.1,?_⟩
    have a := numberOfImprovements_aux_flip H y z hy.1
    rw [show Cone.Moves.toggle y z = x from Cone.Moves.toggle_twice _ _,hx.2,hy.2] at a
    exact (add_left_cancel (a.symm.trans (add_zero _).symm))
  have hc := numberOfImprovements_aux_cost c y z hy.1
  rw [show Cone.Moves.toggle y z = x from Cone.Moves.toggle_twice _ _] at hc
  rw [hc,numberOfImprovements_aux_cost c y (indicator F) hy.1,sub_add_cancel_left,sub_add_cancel_left,
    mul_neg,neg_le_neg_iff]
  apply (Int.cast_le (R := ℚ)).mp
  rw [Int.cast_mul,Int.cast_natCast,he]
  have f1 : (1 : ℚ) ≤ F.card := by exact_mod_cast card_pos.mpr hn
  let N : ℤ := ∑ i, |z i|
  have nm : N ≤ m := by
    calc
      _ ≤ ∑ _ : Fin m, (1 : ℤ) := by
        refine sum_le_sum fun i _ ↦ ?_
        rcases hz.1 i with h|h <;> simp [h]
      _ = _ := by simp
  calc
    _ ≤ (N : ℚ) * v := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonpos_right ?_ hv.le
      exact le_trans (by exact_mod_cast nm : (N : ℚ) ≤ m)
        (le_mul_of_one_le_right (Nat.cast_nonneg _) f1)
    _ ≤ _ := by
      by_cases h : z = 0
      · simp [N,h]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      have pos : 0 < N := sum_pos' (fun _ _ ↦ abs_nonneg _)
        ⟨j,mem_univ _,abs_pos.mpr hj⟩
      rw [mul_comm,← le_div_iff₀ (by exact_mod_cast pos : 0 < (N : ℚ))]
      exact hl.2 ⟨z,hz,h,rfl⟩

end GroupOptimization.DeltaModularIP
end
