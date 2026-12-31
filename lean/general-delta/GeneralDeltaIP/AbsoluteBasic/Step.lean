import GeneralDeltaChallenges.LiftBox

/-! # Moving to the boundary of a nonnegative orthant

Orient a kernel vector for subtraction so that its price is nonnegative
and some coordinate decreases. If one orientation has no decreasing
coordinate, nonnegative prices allow us to take the other orientation.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.AbsoluteBasic

open Matrix Finset

variable {J : Type} {N : ℕ} {A : Matrix J (Fin N) ℝ} {x c w : Fin N → ℝ}

def nz (x : Fin N → ℝ) := univ.filter fun i ↦ x i ≠ 0

@[simp] theorem mem_nz {i : Fin N} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

private theorem orient (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, x i = 0 → w i = 0)
    (hk : A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ v, (∀ i, x i = 0 → v i = 0) ∧ A *ᵥ v = 0 ∧ 0 ≤ c ⬝ᵥ v ∧ ∃ i, 0 < v i := by
  by_cases good : 0 ≤ c ⬝ᵥ w ∧ ∃ i, 0 < w i
  · exact ⟨w,hs,hk,good⟩
  refine ⟨-w,fun i hi ↦ by simp [hs i hi],by rw [mulVec_neg,hk,neg_zero],?_,?_⟩
  · rw [dotProduct_neg,neg_nonneg]
    by_contra! hp
    apply good
    refine ⟨hp.le,?_⟩
    by_contra! no
    exact hp.not_ge (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc i) (no i))
  by_contra! no
  have pos (i) : 0 ≤ w i := by simpa using no i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact good ⟨sum_nonneg fun i _ ↦ mul_nonneg (hc i) (pos i),i,
    lt_of_le_of_ne (pos i) (Ne.symm hi)⟩

private theorem first_zero (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, x i = 0 → w i = 0)
    (hp : ∃ i, 0 < w i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ (x - t • w) i) ∧ nz (x - t • w) ⊂ nz x := by
  let D := univ.filter fun i ↦ 0 < w i
  obtain ⟨j,hj⟩ := hp
  obtain ⟨i,hi,hm⟩ := D.exists_min_image (fun i ↦ x i / w i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hw := (mem_filter.mp hi).2
  have hne : x i ≠ 0 := fun h ↦ hw.ne' (hs i h)
  have ht := div_pos (lt_of_le_of_ne (hx i) hne.symm) hw
  refine ⟨_,ht,?_,?_,?_⟩
  · intro k
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg]
    by_cases hk : 0 < w k
    · exact (le_div_iff₀ hk).mp (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hk)).trans (hx k)
  · intro k hk
    exact mem_nz.mpr fun h ↦ (mem_nz.mp hk) (by simp [hs k h,h])
  intro sub
  exact (mem_nz.mp (sub (mem_nz.mpr hne))) (by simp [div_mul_cancel₀ _ hw.ne'])

theorem reduce (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, x i = 0 → w i = 0)
    (hk : A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ A *ᵥ y = A *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧ nz y ⊂ nz x := by
  obtain ⟨v,hv,ker,le,pos⟩ := orient hc hs hk hn
  obtain ⟨t,ht,hy,sub⟩ := first_zero hx hv pos
  refine ⟨_,hy,?_,?_,sub⟩
  · rw [mulVec_sub,mulVec_smul,ker,smul_zero,sub_zero]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_le_self _ (mul_nonneg ht.le le)

end GroupOptimization.GeneralDeltaIP.Gain.AbsoluteBasic
