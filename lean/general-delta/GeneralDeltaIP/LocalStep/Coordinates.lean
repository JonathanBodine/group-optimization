import GeneralDeltaChallenges.LiftInduction
import GeneralDeltaIP.SignedCopies.Results

/-! # Coordinates of a weighted signed union

Since the sum of the parts is binary, no coordinate can occur in two
parts. On a selected coordinate the signed union records exactly the
sign of its unique part, even if the part's real weight is zero.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.LocalStep

open Matrix Finset SignedCopies

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

def active (s : Fin m → ℤ) := univ.filter (fun i ↦ s i ≠ 0)

def weighted (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) (b : Fin m → ℝ) :=
  ∑ i, (b i * (s i : ℝ)) • realGain (f i)

private theorem other_zero (part : Partition T z f) (hz : ∀ j, z j = 0 ∨ z j = 1)
    {i k : Fin m} {j : Fin N} (hi : f i j ≠ 0) (hk : k ≠ i) : f k j = 0 := by
  have eq := congrFun part.total j
  rw [Finset.sum_apply, ← add_sum_erase _ _ (mem_univ i)] at eq
  have le := single_le_sum (f := fun t ↦ f t j)
    (fun t _ ↦ by have := part.binary t j; omega) (mem_erase.mpr ⟨hk,mem_univ k⟩)
  have := part.binary i j
  have := part.binary k j
  have := hz j
  omega

variable {s : Fin m → ℤ} {b : Fin m → ℝ} {ε : ℝ}

private theorem inside (part : Partition T z f) (hz : ∀ j, z j = 0 ∨ z j = 1)
    {j : Fin N} (hj : j ∈ unionSupport f (active s)) :
    ∃ i, s i ≠ 0 ∧ SignedUnion f s j = s i ∧ weighted f s b j = b i * (s i : ℝ) := by
  obtain ⟨i,hi,hf⟩ := (mem_filter.mp hj).2
  have one := (part.binary i j).resolve_left hf
  refine ⟨i,(mem_filter.mp hi).2,?_,?_⟩
  · rw [SignedUnion,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ i)]
    · simp [one]
    exact fun k _ hk ↦ by simp [other_zero part hz hf hk]
  rw [weighted,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ i)]
  · simp [realGain,one]
  exact fun k _ hk ↦ by simp [realGain,other_zero part hz hf hk]

theorem supported (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) (b : Fin m → ℝ) :
    On (unionSupport f (active s)) (weighted f s b) := by
  intro j hj
  rw [weighted,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : s i = 0
  · simp [hi]
  have hf : f i j = 0 := by
    by_contra hn
    exact hj (mem_filter.mpr ⟨mem_univ _,i,mem_filter.mpr ⟨mem_univ _,hi⟩,hn⟩)
  simp [realGain,hf]

theorem coordinate (part : Partition T z f) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ ε)
    {j : Fin N} (hj : j ∈ unionSupport f (active s)) :
    |SignedUnion f s j| = 1 ∧ |weighted f s b j| ≤ ε ∧
      (direction (SignedUnion f s j) : ℝ) * |weighted f s b j| = weighted f s b j := by
  obtain ⟨i,hi,hu,hw⟩ := inside (b := b) part hz hj
  rw [hu,hw]
  have := hs i
  rcases (show s i = -1 ∨ s i = 1 by omega) with e | e <;>
    simp [e,direction,abs_of_nonneg (hb i).1,(hb i).2]

end GroupOptimization.GeneralDeltaIP.Gain.LocalStep
