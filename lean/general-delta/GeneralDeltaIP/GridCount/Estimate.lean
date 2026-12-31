import GeneralDeltaIP.GridCount.Descent
import GeneralDeltaIP.GridLoss.Results
import GeneralDeltaIP.GridCollide.Results

/-! # Averaging over one representative of each point in a flat -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem lossBounds : LossBounds := lossBounds_of_formula collide lossFormula

theorem growthBound : GrowthBound := growthBound_of_loss lossBounds

namespace Averaging

omit [Fintype E] in
theorem quality_points (U : Space E) (X : Set E) : Quality U 1 (Points U X) :=
  ⟨fun _ h ↦ ⟨h.1,h.2.1⟩,fun _ h ↦ Good.one h.1 h.2.1⟩

theorem pick {X : Set E} {a : ℕ} (pos : 0 < pts U X) (flat : Flat U X)
    (rep : Simplifies U D) (bound : totalLoss U (Points U X) D ≤ a * pts U X) :
    ∃ e ∈ D ∩ X, pts U X ≤ a + (reduceAt U (Points U X) e).ncard := by
  have count := reps_in_flat rep flat
  generalize eq : D ∩ X = R at count ⊢
  have nonempty : R.toFinset.Nonempty := by
    rw [← count,← Loss.card] at pos
    exact Finset.card_pos.mp pos
  have inc : R.toFinset ⊆ D.toFinset :=
    fun _ h ↦ Set.mem_toFinset.mpr (eq.symm.subset (Set.mem_toFinset.mp h)).1
  have sum : totalLoss U (Points U X) R ≤ totalLoss U (Points U X) D :=
    Finset.sum_le_sum_of_subset inc
  by_contra! bad
  have lt : (∑ _e ∈ R.toFinset, a) < totalLoss U (Points U X) R := by
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro e he
    exact Nat.lt_sub_iff_add_lt.mpr (bad e (Set.mem_toFinset.mp he))
  rw [Finset.sum_const,smul_eq_mul,Loss.card,count,mul_comm] at lt
  exact lt.not_ge (sum.trans bound)

theorem flat_density (bound : GrowthAt n 1 c) {U : Space E} {X : Set E}
    (excluded : OmitBoth n U) (flat : Flat U X) :
    pts U X ≤ (2^1 + flatCost 2 * c) * rk U X := by
  by_cases pos : 0 < pts U X
  · obtain ⟨D,rep⟩ := representatives U
    have level := quality_points U X
    obtain ⟨e,⟨hd,hx⟩,le⟩ := pick pos flat rep
      (upper lossBounds rep level.1 (bound U _ excluded level))
    have preserve : Flat (center U {e}) X := by
      rw [Flat,hull_center,Set.union_singleton,Set.insert_eq_of_mem hx]
      exact flat
    have subset : reduceAt U (Points U X) e ⊆ Points (center U {e}) X := by
      intro P hp
      obtain ⟨f,r⟩ := (level.reduced e).1 _ hp
      refine ⟨f,r,?_⟩
      obtain ⟨R,⟨hr,_⟩,rfl⟩ := hp
      exact hull_mono _ (hr.2.2.trans (show hull U X = X from flat).subset)
    have small := flat_density bound (paddedExclusion n U {e} excluded).1 preserve
    have dim := Outside.pin_rank U {e} X
    rw [rank_one_iff.mpr (rep_live rep hd),Set.union_singleton,Set.insert_eq_of_mem hx] at dim
    have count := (Set.ncard_le_ncard subset).trans small
    rw [← dim,mul_add,mul_one,add_comm]
    exact le.trans (Nat.add_le_add le_rfl count)
  exact (Nat.eq_zero_of_not_pos pos).trans_le (Nat.zero_le _)
termination_by finrank (ZMod 2) U
decreasing_by exact small_pin U (rep_live rep hd)

end Averaging

end GroupOptimization.GeneralDeltaIP.Grid
