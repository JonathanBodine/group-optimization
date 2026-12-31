import GeneralDeltaIP.FlowSeries.Cycles

/-! # A bounded collection of cycles covering an optimal change -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

theorem Tight.active_cost (h : D.Tight S z) (ok : J.Ready r) :
    ∑ l ∈ D.active S, D.toll l ≤ J.excess z := by
  have free : ∀ l ∈ S, l ∉ D.active S → 0 ≤ D.toll l := by
    intro l hl off
    have zero : D.step l = 0 :=
      Classical.byContradiction fun ne ↦ off (mem_filter.mpr ⟨hl,ne⟩)
    obtain ⟨j,key,price⟩ := h.offered.single ok l
    have best := ok.quoted.le _ _ (sub_eq_zero.mp (key.trans zero))
    simp only [toll,delta,zero,emit_zero,dotProduct_zero,sub_zero]
    exact mul_nonneg ok.quoted.pos.le ((sub_nonneg.mpr best).trans price)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) free).trans ?_
  unfold toll excess
  rw [sum_sub_distrib,← mul_sum,← dotProduct_sum,h.zero,dotProduct_zero,sub_zero,h.exactCost]

end Series

theorem optimalTrace : OptimalTrace := by
  intro G E _ _ J r R full ok y hy
  obtain ⟨I,D,S,z,h⟩ := thinSeries ok y hy
  obtain ⟨p⟩ := h.lookup ok full
  obtain ⟨L,le,tot⟩ := h.projects p
  refine ⟨z,L,h.best,le,h.quiet,fun i k ↦ ?_,?_⟩
  · let val (e : E) := if R.table e = i then |rootKey (R.plus e) (R.minus e) k| else (0:ℤ)
    have eq := tot val
    rw [h.coordinates]
    refine Eq.trans ?_ eq.symm
    let w := fun l ↦ if D.slot l = i then |D.step l k| else (0:ℤ)
    have hz := Series.active_eq (D := D) (S := S) w (fun l h ↦ by simp [w,h])
    refine (hz.symm.trans (sum_attach _ w).symm).trans (sum_congr rfl fun l _ ↦ ?_)
    simp only [val,p.slot,p.step]
    rfl
  have eq := tot (fun i ↦ R.w i - 2 * J.q.loss (R.table i))
  refine le_trans eq.le ?_
  refine le_trans (sum_le_sum fun l _ ↦ p.price l) ?_
  exact le_trans (sum_attach (D.active S) D.toll).le (h.active_cost ok)

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
