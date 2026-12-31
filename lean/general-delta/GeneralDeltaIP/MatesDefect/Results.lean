import GeneralDeltaChallenges.MatesDefect
import GeneralDeltaIP.SignalEndRules.Results
import GeneralDeltaIP.MatesBase.Results
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Binary.Metric

namespace GroupOptimization.GeneralDeltaIP.Mates

open Module Relations Border Signal Binary
open scoped Classical

private def linear {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module (ZMod 2) E] [Module (ZMod 2) F] (g : E → F)
    (add : ∀ x y, g (x+y) = g x + g y) : E →ₗ[ZMod 2] F where
  toFun := g
  map_add' := add
  map_smul' := by
    intro r x
    have zero : g 0 = 0 := by
      have eq := add 0 0
      rw [add_zero] at eq
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) r with rfl | rfl <;> simp [zero]

theorem defectLinear : DefectLinear := by
  intro S T _ n P M
  obtain ⟨plus, recover, _⟩ := endRules P
  have sum (x y) : ends P (x+y) 0 = ends P x 0 + ends P y 0 := by
    simpa only [add_zero] using plus x y 0 0
  have addD (x y) : defect P M (x+y) = defect P M x + defect P M y := by
    apply Prod.ext
    · funext i
      simp only [defect, sum, Prod.fst_add, Pi.add_apply]
      ac_rfl
    · funext i
      simp only [defect, evaluate, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have addP (x y) : primaryValues P M (x+y) = primaryValues P M x + primaryValues P M y := by
    funext i
    simp only [primaryValues, sum, Pi.add_apply]
  refine ⟨linear _ addD, linear _ addP, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro x hx y hy eq
  have paired (w) (hw : defect P M w = 0) (i : Label n) :
      ends P w 0 i = ends P w 0 (M.mate i) := by
    have bit : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact bit _ _ (congrFun (congrArg Prod.fst hw) i)
  have agree (i : Label n) : ends P x 0 i = ends P y 0 i := by
    by_cases first : primary M i
    · exact congrFun (show primaryValues P M x = primaryValues P M y from eq) ⟨i, first⟩
    rw [paired x hx i, paired y hy i]
    exact congrFun (show primaryValues P M x = primaryValues P M y from eq)
      ⟨M.mate i, ((firstSide M).1 i).mpr first⟩
  funext i
  rw [← recover x 0 i, ← recover y 0 i, agree, agree (i,true)]

theorem encodable : Encodable := by
  intro S T _ _ n P M
  obtain ⟨d, p, hd, hp, inj⟩ := defectLinear P M
  let U := (LinearMap.ker d).map p
  refine ⟨U, ?_, ?_⟩
  · have zero : LinearMap.ker d ⊓ LinearMap.ker p = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      exact inj hx.1 (Submodule.zero_mem _) ((LinearMap.mem_ker.mp hx.2).trans
        (map_zero p).symm)
    have dim := finrank_map_add_finrank_inf_ker (LinearMap.ker d) p
    rw [zero, finrank_bot, add_zero] at dim
    have rank := d.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at rank
    have equal : finrank (ZMod 2) (dual U) = finrank (ZMod 2) (LinearMap.range d) := by
      rw [finrank_dual, (firstSide M).2, show finrank (ZMod 2) U = _ from dim]
      omega
    rw [← funext hd, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (LinearEquiv.ofFinrankEq _ _ equal).toEquiv).le
  · intro y
    simp only [U, Submodule.mem_map, LinearMap.mem_ker, hd, hp]

end GroupOptimization.GeneralDeltaIP.Mates
