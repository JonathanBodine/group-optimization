import GeneralDeltaIP.GridGrowth.Results
import GeneralDeltaIP.GridLoss.Reps
import GeneralDeltaIP.GridHeight.Results
import GeneralDeltaIP.GridUpper.Results
import GeneralDeltaIP.BlockSimplify.Results

/-! # Summing strict losses at a minimum-rank failure -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem layerBound : LayerBound := layerBound_of_growth layerGrowth

theorem goodLimit : GoodLimit := goodLimit_of_bound layerBound

theorem representatives (U : Space E) : ∃ D, Simplifies U D := by
  obtain ⟨D,h⟩ := (Block.simplify_eq U ∅).1
  have eq : center U ∅ = U := by
    refine inf_eq_left.mpr (fun x _ ↦ LinearMap.mem_ker.mpr ?_)
    exact funext fun i ↦ i.property.elim
  exact ⟨D,eq ▸ h⟩

namespace Averaging

theorem small_pin (U : Space E) (live : e ∉ hull U ∅) :
    finrank (ZMod 2) (center U {e}) < finrank (ZMod 2) U := by
  have eq := Padded.dimension U {e}
  rw [rank_one_iff.mpr live] at eq
  omega

theorem projected_le (U : Space E) (F : Set (Set E)) (e : E) :
    (reduceAt U F e).ncard ≤ F.ncard := by
  unfold reduceAt
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (fun _ h ↦ h.1))

theorem strict (U : Space E) (nonempty : D.Nonempty) (fail : c * F.ncard < G.ncard)
    (small : ∀ e ∈ D, (reduceAt U G e).ncard ≤ c * (reduceAt U F e).ncard) :
    c * totalLoss U F D < totalLoss U G D := by
  unfold totalLoss
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty (Set.toFinset_nonempty.mpr nonempty)
  intro e he
  have bound := small e (Set.mem_toFinset.mp he)
  have le := Nat.mul_le_mul_left c (projected_le U F e)
  rw [Nat.mul_sub]
  omega

theorem upper (loss : LossBounds) (rep : Simplifies U D) (lvl : Level U j F)
    (next : (above U j F).ncard ≤ c * F.ncard) :
    totalLoss U F D ≤ (2 ^ j + flatCost (j+1) * c) * F.ncard := by
  refine (loss U j F D lvl rep).2.trans ?_
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ next)

end Averaging

end GroupOptimization.GeneralDeltaIP.Grid
