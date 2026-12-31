import GeneralDeltaChallenges.Carve
import GeneralDeltaIP.FacesStitch.Word

/-! # The face potential whose changes are exactly the edges of a loop -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations Faces PairRepair
open scoped Classical

theorem rotate : Rotate := by
  intro n
  funext i
  cases i using Fin.lastCases <;> simp [after]

theorem labelSum : LabelSum := by
  intro E V _ n a b H y e loop x z
  have eq (S : Set E) (h : S = Set.range e) : S.toFinset = Finset.univ.image e := by
    ext i
    simp [h]
  rw [sum_word,eq _ rfl,Finset.sum_image loop.labels.injOn,rim]
  apply Finset.sum_congr rfl
  intro i _
  rcases loop.join i with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]; rfl
  rw [l,r,add_comm]; rfl

theorem paint : Paint := by
  intro E V F _ m n a b H p c d q y e wit loop
  let z : Bits E := (Set.range e).indicator 1
  have balanced : cycle a b H p z 0 := by
    intro x
    have restrict : Surface.word a b H x ⬝ᵥ z =
        Surface.word a b (Set.range e) x ⬝ᵥ (1 : Bits E) := by
      apply Finset.sum_congr rfl
      intro i _
      change H.indicator (Clique.cuts a b x) i * z i =
        (Set.range e).indicator (Clique.cuts a b x) i * (1 : Bits E) i
      by_cases hi : i ∈ Set.range e
      · simp [z,hi,loop.sub hi]
      simp [z,hi]
    rw [restrict,labelSum loop]
    simp only [rim,Function.comp_apply,Pi.one_apply,Pi.zero_apply,mul_one,mul_zero,
      Finset.sum_const_zero,add_zero,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate (n+1)) (fun i ↦ x (y i)),CharTwo.add_self_eq_zero]
  obtain ⟨t,eq,base⟩ := (wit.law z 0).mp balanced
  refine ⟨t,base,?_⟩
  intro i hi
  rw [(by decide : ∀ a b : ZMod 2, a ≠ b ↔ a+b = 1) _ _,eq i hi]
  by_cases h : i ∈ Set.range e <;> simp [z,h]

end GroupOptimization.GeneralDeltaIP.Carve
