import GeneralDeltaChallenges.Paper6Exchange
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements
import GroupOptimization.Graphic.GridProgram

/-! # Exact integer minimum-ratio updates for Lemma 6.2(1)

The update is homogeneous. It uses the selected numerator and denominator
without reduction, so no gcd operation is needed. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP Finset GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n : ℕ} {x y z : Vec ℤ m}

def On (x y : Vec ℤ m) : Prop := ∀ i, y i = 0 → x i = 0

def Along (x y : Vec ℤ m) : Prop := On x y ∧ ∀ i, 0 ≤ x i * y i

theorem Along.trans (hx : Along x y) (hy : Along y z) : Along x z := by
  refine ⟨fun i hi ↦ hx.1 _ (hy.1 _ hi),fun i ↦ ?_⟩
  rcases lt_trichotomy (y i) 0 with h|h|h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (nonpos_of_mul_nonneg_left (hx.2 i) h)
      (nonpos_of_mul_nonneg_right (hy.2 i) h)
  · simp [hx.1 i h]
  exact mul_nonneg (nonneg_of_mul_nonneg_left (hx.2 i) h)
    (nonneg_of_mul_nonneg_right (hy.2 i) h)

def Hits (x y : Vec ℤ m) (i : Fin m) : Prop := 0 < x i * y i

def First (x y : Vec ℤ m) (i : Fin m) : Prop :=
  Hits x y i ∧ ∀ j, Hits x y j → |x i| * |y j| ≤ |x j| * |y i|

theorem firstExists (h : ∃ i, Hits x y i) : ∃ i, First x y i := by
  have pos (i) (hi : Hits x y i) : 0 < |y i| :=
    abs_pos.mpr (right_ne_zero_of_mul hi.ne')
  let f (i : Fin m) := (|x i| : ℚ) / |(y i : ℚ)|
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk,le⟩ := exists_min_image (univ.filter (Hits x y)) f
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨k,(mem_filter.mp hk).2,fun j hj ↦ ?_⟩
  have b := (div_le_div_iff₀
    (show 0 < |(y k : ℚ)| by exact_mod_cast pos k (mem_filter.mp hk).2)
    (show 0 < |(y j : ℚ)| by exact_mod_cast pos j hj)).mp
    (le j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact_mod_cast b

def ratio (x y : Vec ℤ m) : ℤ × ℤ :=
  if h : ∃ i, Hits x y i then
    let i := pick (firstExists h)
    (|x i|, |y i|)
  else (0,1)

theorem ratio_nonneg (x y : Vec ℤ m) : 0 ≤ (ratio x y).1 ∧ 0 < (ratio x y).2 := by
  rw [ratio]
  split
  · rename_i h
    exact ⟨abs_nonneg _,abs_pos.mpr (right_ne_zero_of_mul (pick_spec (firstExists h)).1.ne')⟩
  exact ⟨le_rfl,zero_lt_one⟩

def after (x y : Vec ℤ m) : Vec ℤ m := (ratio x y).2 • x - (ratio x y).1 • y

theorem preserve (h : On y x) : Along (after x y) x := by
  refine ⟨fun i hi ↦ by simp [after,hi,h i hi],fun j ↦ ?_⟩
  have le := ratio_nonneg x y
  simp only [after,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc]
  apply sub_nonneg.mpr
  by_cases hj : Hits x y j
  · have hh : ∃ i, Hits x y i := ⟨j,hj⟩
    have hl := (pick_spec (firstExists hh)).2 j hj
    rw [ratio,dite_eq_left hh]
    dsimp
    rw [mul_comm (y j), ← abs_of_pos hj,abs_mul, ← sq, ← sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hl (abs_nonneg (x j))]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos le.1
    (by rw [mul_comm]; exact le_of_not_gt hj)) (mul_nonneg le.2.le (mul_self_nonneg _))

theorem lose (h : ∃ i, Hits x y i) : ∃ j, x j ≠ 0 ∧ after x y j = 0 := by
  let j := pick (firstExists h)
  have hj : 0 < x j * y j := (pick_spec (firstExists h)).1
  refine ⟨j,left_ne_zero_of_mul hj.ne',?_⟩
  simp only [after,ratio,dite_eq_left h,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change |y j| * x j - |x j| * y j = 0
  rcases mul_pos_iff.mp hj with ⟨p,q⟩|⟨p,q⟩
  · rw [abs_of_pos p,abs_of_pos q]; ring
  rw [abs_of_neg p,abs_of_neg q]; ring

theorem survive (h : ¬ ∀ i, 0 ≤ y i * x i) : after x y ≠ 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hn := ratio_nonneg x y
  have nx := right_ne_zero_of_mul hi.ne
  have a := mul_pos hn.2 (mul_self_pos.mpr nx)
  have b := mul_nonpos_of_nonneg_of_nonpos hn.1 hi.le
  intro hz
  have hz' := congrFun hz i
  simp only [after,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz'
  nlinarith [congrArg (· * x i) hz']

def shift (A : Mat ℤ m n) (u v : Vec ℤ n) : Vec ℤ n :=
  let p := ratio (A *ᵥ u) (A *ᵥ v)
  p.2 • u - p.1 • v

theorem shifted (A : Mat ℤ m n) (u v : Vec ℤ n) :
    A *ᵥ shift A u v = after (A *ᵥ u) (A *ᵥ v) := by
  simp only [shift,after,mulVec_sub,mulVec_smul]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
