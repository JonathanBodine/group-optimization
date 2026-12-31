import GeneralDeltaIP.WingTwo.Maximum
import GeneralDeltaIP.WingExposure.Results

/-! # The center of a partition into wings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem orderTwo : OrderTwo := twoStep exposure

theorem centerTwo : CenterTwo := by
  intro ι _ U P a hc ht hm
  obtain ⟨p,I,sys,h⟩ := orderTwo U P hc ht
  obtain ⟨⟨R,hr⟩,hs⟩ := simplify_eq U I
  obtain ⟨he,hy⟩ := hs R hr
  refine ⟨p,I,sys,?_⟩
  rw [← he]
  by_cases ht : 4 ≤ Nat.card R
  · exact (internalTest_hasMinor hm hy (h R hr ht)).trans (le_max_right ..)
  rw [Nat.card_eq_fintype_card] at ht
  have := regularDistance_le_finrank (project (center U I) R)
  have := regularDistance_le_corank (project (center U I) R)
  omega

end GroupOptimization.GeneralDeltaIP.Wing
