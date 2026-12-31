import GeneralDeltaIP.BlockOne.Maximum
import GeneralDeltaIP.BlockAssign.Results
import GeneralDeltaIP.BlockSimple.Results
import GeneralDeltaIP.BlockSimplify.Results
import GeneralDeltaIP.FlagTangle.Results

/-! # The order-one reduction

For cuts of order at most one, a simple shore with more labels than
the cut order has larger projection rank. A violation of three-connectivity
would thus lift to a cut excluded by maximality of private rank.
This is the order-one case of 0cd950cacba72db5.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Module
open scoped Classical

private theorem pow_le {n m : ℕ} (small : n < 2) (lt : n < m) : 2 ^ n ≤ m := by
  interval_cases n <;> norm_num <;> omega

theorem orderOne : OrderOne := by
  intro ι _ U P t
  obtain ⟨p,I,hb,hp,stop⟩ := max_pivots t le_rfl
  refine ⟨p,I,hb,hp,?_⟩
  intro R hr large
  rw [Nat.card_eq_fintype_card] at large
  refine ⟨large,?_⟩
  intro A
  let K := project (center U I) R
  by_contra! bad
  obtain ⟨low,left,right⟩ := (show cutOrder K A < 2 ∧ cutOrder K A < Nat.card A ∧
      cutOrder K A < Nat.card ↥(Aᶜ : Set R) from by simpa only [lt_min_iff] using bad)
  have gap := hr.simple.rank_gap (X := A) (pow_le low left)
  have opp := hr.simple.rank_gap (X := Aᶜ) (by rw [cutOrder_compl]; exact pow_le low right)
  rw [cutOrder_compl] at opp
  obtain ⟨X,hx,hc,hg,hg',_⟩ := lift_eq U p I R A hp hr (assigns_one hp hr hb A) gap opp
  exact stop X hx (hc.trans (show cutOrder K A ≤ 1 by omega)) hg hg'

theorem centerOne : CenterOne := by
  intro ι _ U P a t test
  obtain ⟨p,I,hb,hp,conn⟩ := orderOne U P t
  obtain ⟨⟨R,hr⟩,simpR⟩ := simplify_eq U I
  obtain ⟨dist,minor⟩ := simpR R hr
  refine ⟨p,I,hb,hp,?_⟩
  rw [← dist]
  by_cases large : 4 ≤ Nat.card R
  · exact (threeTest_hasMinor test minor (conn R hr large)).trans (le_max_right ..)
  rw [Nat.card_eq_fintype_card] at large
  have := regularDistance_le_finrank (project (center U I) R)
  have := regularDistance_le_corank (project (center U I) R)
  omega

theorem orderOneReduction : OrderOneReduction := by
  intro restore k a
  obtain ⟨b,bound⟩ := restore k (max 1 a)
  refine ⟨1,b,le_rfl,?_⟩
  intro ι _ U P hk test t small
  obtain ⟨p,I,hb,hp,hd⟩ := centerOne U P a t test
  refine bound U p I hk ?_ hp hd
  exact fun c ↦ ⟨(hb c).1,small _ (hb c).1 (hb c).2⟩

end GroupOptimization.GeneralDeltaIP.Block
