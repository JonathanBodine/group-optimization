import GeneralDeltaIP.WingRetain.Results
import GeneralDeltaIP.WingRegroup.Results
import GeneralDeltaIP.WingExtend.Results
import GeneralDeltaIP.WingGroups.Results
import GeneralDeltaIP.WingPrune.Results
import GeneralDeltaIP.WingTwo.Results

/-! # Order-two restoration from a bound on well-linked bad wings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem rebuild : Rebuild := by
  intro ι C _ _ B P p I Y Z F hc sys prune
  obtain ⟨J,slots⟩ := extendGroups B p I Y Z F sys.pins prune
  obtain ⟨κ,inst,A,openA,hA⟩ := wingRestore B P p I J Y Z F hc sys prune slots
  apply (groupRestore B p I J Y Z F A prune slots openA).trans
  exact Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (chopFlags _ _ _))))
    (Nat.mul_le_mul_left 4 hA)

theorem viaMarks : ViaMarks := by
  intro marks k a
  obtain ⟨m,hm⟩ := marks k (max 1 a)
  let n := m + 1
  have hL : 4 * n ≤ smallBudget n := by unfold smallBudget; nlinarith
  have lo : 2 ≤ smallBudget n := by omega
  refine ⟨smallBudget n,2 * 2 ^ (k + 1) + 4 * max 1 a + smallBudget n,lo,?_⟩
  intro ι _ B P count hc test t small
  have t₂ : Flag.Tangle B 2 P :=
    ⟨fun S h ↦ t.orient _ (h.trans lo),
      fun X Y Z x y z ↦ t.avoid _ _ _ (x.trans lo) (y.trans lo) (z.trans lo),t.single⟩
  obtain ⟨p,I,sys,cost⟩ := centerTwo B P a hc t₂ test
  let M := univ.filter fun c ↦ BadWing B (fiber p c)
  have part := familyOfBlocks B P p _ t sys.parts
  rcases concentrate _ _ M n _ (by omega) hL part with ⟨T,sub,size,h⟩ | ⟨Y,F,hy,g⟩
  · have := hm B P p I T hc count sys cost (fun c hc ↦ (mem_filter.mp (sub hc)).2) h
    omega
  obtain ⟨Z,H,prune,hδ⟩ := pruning B P p M Y F n t small
    (fun c hc ↦ mem_filter.mpr ⟨mem_univ _,hc⟩) hy g
  exact hδ.trans (Nat.add_le_add_right ((rebuild B P p I Y Z H hc sys prune).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ count))) (Nat.mul_le_mul_left 4 cost))) _)

end GroupOptimization.GeneralDeltaIP.Wing
