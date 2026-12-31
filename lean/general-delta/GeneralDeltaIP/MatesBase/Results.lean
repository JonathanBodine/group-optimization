import GeneralDeltaChallenges.MatesBase

/-! # Ordering the terminals and choosing one end of each matched pair -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Signal Function
open scoped Classical

theorem coordinates : Coordinates := by
  intro n
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    cases b <;> cases c <;> simp [index] at eq ⊢ <;> omega
  · rintro ⟨i,b⟩
    cases b <;> simp [index] <;> omega
  · intro i j b
    cases b <;> simp [index]
  rintro ⟨i,b⟩ ⟨j,c⟩ ⟨same,step⟩
  change b = c at same
  subst c
  cases b <;> simp [index] at step ⊢ <;> omega

private theorem flip {n : ℕ} (M : Matching n) (i : Label n) :
    primary M (M.mate i) ↔ ¬primary M i := by
  have ne : index (M.mate i) ≠ index i := coordinates.1.ne (M.diff i)
  unfold primary
  rw [M.twice i]
  omega

theorem homeSpec : Home := by
  intro n M i
  by_cases h : primary M i
  · simp [home, flip M i, h, M.twice i]
  simp [home, flip M i, h, M.diff i]

theorem firstSide : FirstSide := by
  intro n M
  refine ⟨flip M,?_⟩
  let f : First M × Bool → Label n := fun p ↦ if p.2 then p.1.val else M.mate p.1.val
  let g : Label n → First M × Bool :=
    fun i ↦ (⟨home M i,(homeSpec M i).1⟩,decide (primary M i))
  have left : LeftInverse g f := by
    rintro ⟨⟨i,h⟩,b⟩
    cases b <;> simp [g,f,home,h,flip M i,M.twice i]
  have right : RightInverse g f := by
    intro i
    by_cases h : primary M i <;> simp [g,f,home,h,M.twice i]
  have card := Fintype.card_congr (show First M × Bool ≃ Label n from ⟨f,g,left,right⟩)
  simp only [Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at card
  omega

end GroupOptimization.GeneralDeltaIP.Mates
