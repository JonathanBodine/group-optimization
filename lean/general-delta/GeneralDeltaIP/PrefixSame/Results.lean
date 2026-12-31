import GeneralDeltaChallenges.PrefixRepeated

/-! # A repeated template cannot depend on the chosen offset -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

theorem sameTemplate : SameTemplate := by
  intro n A v T fam sample d e
  have before (a i : Fin 11) (u : Fin 3) (lt : a < i) :
      row v T i u (v a).castSucc = 1 := by
    have gap := sample.gap a i lt
    simp [row, sample.base, initial, show (v a).val < (v i).val + u.val by omega]
  have after (a i : Fin 11) (u : Fin 3) (lt : i < a) :
      row v T i u (v a).castSucc = 0 := by
    have gap := sample.gap i a lt
    simp [row, sample.base, initial, show ¬(v a).val < (v i).val + u.val by omega]
  funext z
  have agree (a i b j c : Fin 11) (ai : a < i) (ib : i < b) (bj : b < j) (jc : j < c)
      (bit : ZMod 2) (hi : ∀ u, row v T i u z = bit + T u z)
      (hj : ∀ u, row v T j u z = bit + T u z) : T d z = T e z := by
    have avoid (u w : Fin 3) : ¬(bit + T u z = 1 ∧ bit + T w z = 0) := by
      intro bad
      apply fam _ (sample.mem i u) _ (sample.mem j w)
      intro x y
      have binary : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl
      · exact ⟨_, after c i u (ib.trans (bj.trans jc)), after c j w jc⟩
      · exact ⟨_, after b i u ib, before b j w bj⟩
      · exact ⟨z, (hi u).trans bad.1, (hj w).trans bad.2⟩
      · exact ⟨_, before a i u ai, before a j w (ai.trans (ib.trans bj))⟩
    exact add_left_cancel ((by decide : ∀ x y : ZMod 2,
      ¬(x = 1 ∧ y = 0) → ¬(y = 1 ∧ x = 0) → x = y) _ _ (avoid d e) (avoid e d))
  by_cases left : z.val ≤ (v 5).val
  · have one (i : Fin 11) (lt : 5 < i) (u : Fin 3) : row v T i u z = 1 + T u z := by
      have gap := sample.gap _ _ lt
      simp [row, initial, show z.val < (v i).val + u.val by omega]
    exact agree 6 7 8 9 10 (by decide) (by decide) (by decide) (by decide) 1
      (one 7 (by decide)) (one 9 (by decide))
  · have zero (i : Fin 11) (lt : i < 5) (u : Fin 3) : row v T i u z = 0 + T u z := by
      have gap := sample.gap _ _ lt
      simp [row, initial, show ¬z.val < (v i).val + u.val by omega]
    exact agree 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) 0
      (zero 1 (by decide)) (zero 3 (by decide))

end GroupOptimization.GeneralDeltaIP.PrefixTest
