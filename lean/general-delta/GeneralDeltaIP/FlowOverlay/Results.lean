import GeneralDeltaChallenges.FlowBoard
import GeneralDeltaIP.FlowRepair.Basic

/-! # Adding independent changes to the reference assignment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

omit [AddCommGroup G] in
theorem separate.symm (h : J.separate x y) : J.separate y x := by
  intro i ne
  exact Classical.byContradiction fun n ↦ ne (h i n)

omit [AddCommGroup G] in
theorem separate.effect (h : J.separate x y) :
    J.effect (J.overlay x y) = J.effect x + J.effect y := by
  simp only [Instance.effect,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : x i = J.x i
  · simp [overlay,e]
  simp [overlay,e,h i e]

theorem separate.net (h : J.separate x y) :
    J.net (J.overlay x y) = J.net x + J.net y := by
  simp only [Instance.net,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : x i = J.x i
  · simp [overlay,e]
  simp [overlay,e,h i e]

omit [AddCommGroup G] in
theorem separate.cost_eq (h : J.separate x y) :
    cost J.T (J.overlay x y) = cost J.T x + cost J.T y - cost J.T J.x := by
  simp only [cost,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : x i = J.x i
  · simp [overlay,e]
  simp [overlay,e,h i e]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
