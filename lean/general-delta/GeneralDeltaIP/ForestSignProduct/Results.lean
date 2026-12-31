import GeneralDeltaChallenges.ForestPolarity
import GroupOptimization.Minimization.Selection
import GroupOptimization.Minimization.Vectors

/-! # Evaluating a product of signs by counting negative factors -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift GroupSFM GroupSFM.Machine
open scoped Classical

private theorem sign_eq {n : ℕ} (p : Fin n → ℚ) (s : Finset (Fin n))
    (signed : ∀ e, polarity (p e)) :
    (∏ e ∈ s, p e) = (-1 : ℚ) ^ (s.filter fun e ↦ p e = -1).card := by
  rw [← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  rcases signed e with h|h <;> norm_num [h]

private theorem parityCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    (count : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .bit (decide (Even (n i)))) := by
  refine ((count.add (Run.one E)).any (R := fun i j ↦ n i = j.val + j.val)
    (fun _ l j ↦ (count.pull l).eq (j.add j))).iff fun i ↦ ?_
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val,h⟩
  rintro ⟨k,hk⟩
  exact ⟨⟨k,by omega⟩,hk⟩

theorem signProduct : SignProduct := by
  intro Ω E n p S values mask signed
  have negatives : SP E (fun i ↦ .mask ((S i).filter fun e ↦ p i e = -1)) := by
    refine mask.len.mask fun F l e ↦ ?_
    have neg := ((values.pull l).entry e).eqQ (Run.oneQ F).negQ
    exact (((mask.pull l).mem e).conj neg).iff fun _ ↦ by rw [Finset.mem_filter]
  have even := parityCode negatives.card
  refine (even.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ ?_
  rw [sign_eq _ _ (signed i)]
  split
  · next h => rw [Even.neg_one_pow h]
  next h => rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]

end GroupOptimization.GeneralDeltaIP.ForestCode
