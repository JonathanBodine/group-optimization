import GeneralDeltaChallenges.WordParts

/-! # Reading the total error of the selected quotas

Group the selected parts by their gains. Their quotas and the desired
multiplier are divisible by the same integer. The real signed errors
sum to exactly the difference between the desired and selected gains.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

namespace WordTotals

variable {m r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Fin m → ι) (v : ι → Fin r → ℤ)

theorem counts (A : Finset (Fin m)) :
    ∑ i ∈ A, v (g i) = ∑ t, ((A.filter (fun i ↦ g i = t)).card : ℤ) • v t := by
  rw [← sum_fiberwise A g]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul,← sum_const]
  exact sum_congr rfl fun i hi ↦ congrArg v (mem_filter.mp hi).2

theorem real_counts (A : Finset (Fin m)) :
    realGain (∑ i ∈ A, v (g i)) =
      ∑ t, ((A.filter (fun i ↦ g i = t)).card : ℝ) • realGain (v t) := by
  rw [counts g v]
  funext j
  simp only [realGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast]

theorem weighted (c : Fin m → ℝ) :
    ∑ i, c i • realGain (v (g i)) =
      ∑ t, (∑ i ∈ univ.filter (fun i ↦ g i = t), c i) • realGain (v t) := by
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_smul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

theorem remainder {L j : ℕ} (A : Finset (Fin m)) (p : Fin r → ℤ)
    (hj : L ∣ j) (ha : ∀ t, L ∣ (A.filter (fun i ↦ g i = t)).card) :
    ∃ w : Fin r → ℤ, (∑ i ∈ A, v (g i)) + (L : ℤ) • w = (j : ℤ) • p := by
  obtain ⟨u,rfl⟩ := hj
  choose d hd using ha
  refine ⟨(u : ℤ) • p - ∑ t, (d t : ℤ) • v t,?_⟩
  rw [counts g v,smul_sub,smul_sum]
  simp only [hd,Nat.cast_mul,mul_smul,add_sub_cancel]

end WordTotals

open WordTotals

theorem quota_reading {m r L j n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Fin m → ι) (v : ι → Fin r → ℤ) (a : ι → ℕ) (A : Finset (Fin m))
    (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ) (hn : 0 < n) (hj : L ∣ j)
    (ha : ∀ t, L ∣ a t) (ht : ∑ i, v (g i) = (n : ℤ) • p)
    (hc : ∀ t, (A.filter (fun i ↦ g i = t)).card = a t)
    (he : ∀ t, ∑ i ∈ univ.filter (fun i ↦ g i = t), b i * (s i : ℝ) =
      (j : ℝ) / n * ((univ.filter (fun i ↦ g i = t)).card : ℝ) - a t) :
    ∃ w : Fin r → ℤ,
      (∑ i ∈ A, v (g i)) + (L : ℤ) • w = (j : ℤ) • p ∧
      (∑ i, (b i * (s i : ℝ)) • realGain (v (g i))) = (L : ℝ) • realGain w := by
  obtain ⟨w,hw⟩ := remainder g v A p hj fun t ↦ (hc t).symm ▸ ha t
  refine ⟨w,hw,?_⟩
  have total : realGain (∑ i, v (g i)) = (n : ℝ) • realGain p := by
    rw [ht]
    funext i
    simp [realGain]
  have selected : realGain (∑ i ∈ A, v (g i)) + (L : ℝ) • realGain w = (j : ℝ) • realGain p := by
    have h := congrArg realGain hw
    convert h using 1 <;> funext i <;> simp [realGain]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [weighted g v (fun i ↦ b i * (s i : ℝ))]
  simp only [he,sub_smul,mul_smul,sum_sub_distrib,← smul_sum]
  rw [← real_counts g v univ,total,smul_smul,div_mul_cancel₀ _ hn']
  apply sub_eq_of_eq_add'
  simpa only [real_counts,hc] using selected.symm

end GroupOptimization.GeneralDeltaIP.Gain
