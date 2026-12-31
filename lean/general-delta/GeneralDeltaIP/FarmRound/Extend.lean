import GeneralDeltaIP.FarmRound.Price
import GeneralDeltaIP.CubicBonus.Results

/-! # A single violated template outweighs every attainable price difference -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} {F : Farm n s} {select : Site.Selector}
  {y : Fin n → ℤ} {H : Type} [AddCommGroup H] {γ : ∀ i, Fin (F.N i) → H} {a : H}

variable {i : Fin s} {t : Bits} {b : Fin n → Bool}

theorem fee_pos (F : Farm n s) : 0 ≤ fee F := by
  unfold fee budget
  positivity

theorem budget_le (F : Farm n s) (i : Fin s) :
    2 * budget (F.site i).w ≤ fee F := by
  have low := single_le_sum (f := fun i ↦ budget (F.site i).w)
    (fun j _ ↦ by unfold budget; positivity) (mem_univ i)
  unfold fee
  omega

theorem weights_nonneg (ok : F.Valid) (sel : SelGood select) (y : Fin n → ℤ)
    (i : Fin s) (j : Fin Cubic.h) : 0 ≤ weights (curve F select y i) j := by
  by_cases ex : ∃ t, live F select y i t
  · exact (cubicBonus _ _ _ ex (fee_pos F) (live_order ok sel)).2.2.1 j
  have empty : ¬ (univ.filter (live F select y i)).Nonempty :=
    fun ⟨t, ht⟩ ↦ ex ⟨t, (mem_filter.mp ht).2⟩
  have zero : curve F select y i = fun _ ↦ 0 := by
    funext t
    simp only [curve,Cubic.extend,dite_eq_right (fun h ↦ (empty h).elim)]
  rw [zero]
  unfold Cubic.h at j
  fin_cases j <;> simp [weights, linear, pair, down, triple]

theorem curve_bounds (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (i : Fin s) :
    (∀ t, live F select y i t → curve F select y i t = raw F select y i t) ∧
    (∀ t, ¬ live F select y i t → curve F select y i t ≤ budget (F.site i).w - fee F) := by
  have ex := live_zero ok sel legal i
  have h := (cubicBonus _ _ _ ⟨_,ex⟩ (fee_pos F) (live_order ok sel)).2.1
    (budget (F.site i).w) (fun _ h ↦ raw_bound ok sel h)
  exact ⟨h.1 (budget_le F i), h.2⟩

theorem curve_le (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (i : Fin s) (t : Bits) : curve F select y i t ≤ budget (F.site i).w := by
  obtain ⟨a,d⟩ := curve_bounds ok sel legal i
  by_cases ht : live F select y i t
  · rw [a t ht]
    exact (abs_le.mp (raw_bound ok sel ht)).2
  exact (d t ht).trans (sub_le_self _ (fee_pos F))

theorem price_eq (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (hb : ready F select y b) : F.price (word F select y b) = total F select y b := by
  refine sum_congr rfl fun j _ ↦ ?_
  rw [word_eq, (curve_bounds ok sel legal j).1 _ (hb j)]
  rfl

theorem strict (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    {d : Fin n → Bool} (hb : ready F select y b) (hd : ¬ ready F select y d) :
    total F select y d < total F select y b := by
  obtain ⟨i, hi⟩ := not_forall.mp hd
  have lo : -(∑ j, budget (F.site j).w) ≤ total F select y b := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rw [(curve_bounds ok sel legal j).1 _ (hb j)]
    exact (abs_le.mp (raw_bound ok sel (hb j))).1
  have bound : total F select y d ≤
      ∑ j, (budget (F.site j).w - if j = i then fee F else 0) := by
    refine sum_le_sum fun j _ ↦ ?_
    by_cases e : j = i
    · subst j
      rw [ite_eq_left (by simp)]
      exact (curve_bounds ok sel legal i).2 _ hi
    rw [ite_eq_right (by simp [e]), sub_zero]
    exact curve_le ok sel legal _ _
  rw [sum_sub_distrib, sum_ite_eq' _ i, ite_eq_left (by simp)] at bound
  unfold fee at bound
  omega

theorem total_eq (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (pack : F.Packed q) (b : Fin n → Bool) :
    total F select y b = (∑ i, offset (curve F select y i)) + Bonus.score (scheme F select y) b := by
  unfold scheme
  rw [(layerBonus _ _ pack (weights_nonneg ok sel y)).2.2 b, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := live_zero ok sel legal j
  exact (cubicBonus _ _ _ ⟨_,h⟩ (fee_pos F) (live_order ok sel)).2.2.2 _

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
