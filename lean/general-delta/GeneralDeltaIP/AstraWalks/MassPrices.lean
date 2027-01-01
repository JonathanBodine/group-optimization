import GeneralDeltaIP.Paper5.Real

/-! # Rational masses and upper rational prices with strict slack -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks
open Finset Paper.S5
open scoped Classical

variable {I V E : Type} [Fintype I] [Fintype V]

theorem rationalMass (R : I → V → Prop) [∀ i, DecidablePred (R i)] (w : I → ℝ) (k : ℕ)
    (non : ∀ i, 0 ≤ w i) (vol : (k : ℝ) ≤ ∑ i, w i)
    (load : ∀ v, (∑ i with R i v, w i) ≤ 1) :
    ∃ y : I → ℚ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = k ∧ ∀ v, (∑ i with R i v, y i) ≤ 1 := by
  by_cases zero : k = 0
  · exact ⟨fun _ ↦ 0,by simp [zero]⟩
  let a (v) := 1 - ∑ i with R i v, w i
  obtain ⟨φ,h⟩ := finiteSigns (insert 1 (insert ((∑ i, w i) - k) (univ.image w ∪ univ.image a)))
  have pos := (h 1 (by simp)).1.mp one_pos
  have b := (h _ (mem_insert_of_mem (mem_insert_self _ _))).2 (sub_nonneg.mpr vol)
  have c : φ (k : ℝ) = (k : ℚ) * φ 1 := by
    simpa using φ.map_smul (k : ℚ) 1
  rw [map_sub,c,map_sum,sub_nonneg] at b
  let m := ∑ i, φ (w i)
  have kp : 0 < (k : ℚ) := by positivity
  have mp : 0 < m := (mul_pos kp pos).trans_le b
  refine ⟨fun i ↦ (k : ℚ)/m * φ (w i),fun i ↦ mul_nonneg (div_nonneg kp.le mp.le)
    ((h _ (by simp)).2 (non i)),?_,?_⟩
  · rw [← mul_sum]
    exact div_mul_cancel₀ _ mp.ne'
  intro v
  have le := (h (a v) (by simp)).2 (sub_nonneg.mpr (load v))
  simp only [a,map_sub,map_sum,sub_nonneg] at le
  rw [← mul_sum,div_mul_eq_mul_div,div_le_iff₀ mp,one_mul]
  exact (mul_le_mul_of_nonneg_left le kp.le).trans b

private theorem margin (P : I → List E) (c : E → ℝ) (ω : ℝ)
    (cheap : ∀ i, ((P i).map c).sum < ω) (S : Finset I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ((P i).map c).sum + (P i).length * ε < ω := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i S h ih =>
    obtain ⟨ε,pos,b⟩ := ih
    let s := ((P i).map c).sum
    let η := (ω-s)/((P i).length+1)
    have l : 0 < ω-s := sub_pos.mpr (cheap i)
    have u : 0 < η := by unfold η; positivity
    refine ⟨min η ε,lt_min u pos,fun j m ↦ ?_⟩
    rcases mem_insert.mp m with rfl | m
    · have e : ((P j).length+1 : ℝ)*η = ω-s := mul_div_cancel₀ _ (by positivity)
      refine lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (Nat.cast_nonneg _)) _) ?_
      change s + _ < _
      nlinarith
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (Nat.cast_nonneg _)) _) (b j m)

theorem rationalPrices (P : I → List E) (c : E → ℝ) (ω : ℝ)
    (cheap : ∀ i, ((P i).map c).sum < ω) :
    ∃ d : E → ℚ, (∀ j, c j ≤ d j) ∧ ∀ i, (((P i).map d).sum : ℝ) < ω := by
  obtain ⟨ε,pos,b⟩ := margin P c ω cheap univ
  choose d lo hi using fun j ↦ exists_rat_btwn (lt_add_of_pos_right (c j) pos)
  have le (L : List E) : ((L.map d).sum : ℝ) ≤ (L.map c).sum + L.length * ε := by
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith [hi j]
  exact ⟨d,fun j ↦ (lo j).le,fun i ↦ (le _).trans_lt (b i (mem_univ i))⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
