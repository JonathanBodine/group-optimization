import GeneralDeltaChallenges.PositivePacking

/-! # The indicator of a union of binary parts -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem Partition.union_entry (hf : Partition T z f) (hz : ∀ i, z i = 0 ∨ z i = 1)
    (A : Finset (Fin m)) (j : Fin N) :
    (∑ i ∈ A, f i) j = if j ∈ unionSupport f A then 1 else 0 := by
  rw [Finset.sum_apply]
  split
  · rename_i hj
    obtain ⟨i, hi, hn⟩ := (mem_filter.mp hj).2
    have nonneg (k) : 0 ≤ f k j := by have := hf.binary k j; omega
    have lo := single_le_sum (f := fun k ↦ f k j) (fun k _ ↦ nonneg k) hi
    have le := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ f k j)
      (subset_univ A) (fun k _ _ ↦ nonneg k)
    have he := congrFun hf.total j
    rw [Finset.sum_apply] at he
    have := hf.binary i j
    have := hz j
    omega
  · rename_i hj
    refine sum_eq_zero fun i hi ↦ ?_
    by_contra hn
    exact hj (mem_filter.mpr ⟨mem_univ _, i, hi, hn⟩)

theorem union_face (hf : Partition T z f) (hz : ∀ i, z i = 0 ∨ z i = 1)
    (A : Finset (Fin m)) (d : ℕ) : ∃ y, InFace T (unionSupport f A) d y := by
  let u := ∑ i ∈ A, f i
  have ker : T *ᵥ u = 0 := by
    unfold u
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ hf.ker i
  have cast : realMatrix T *ᵥ realGain u = realGain (T *ᵥ u) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T u i).symm
  refine ⟨(1 / 2 : ℝ) • realGain u, ?_, ?_, ?_⟩
  · intro j hj
    simp [realGain, u, hf.union_entry hz, hj]
  · intro j hj
    have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    have le : 1 / (2 * (d.factorial : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    simpa [realGain, u, hf.union_entry hz, hj] using le
  · rw [mulVec_smul, cast, ker]
    ext
    simp [realGain]

end GroupOptimization.GeneralDeltaIP.Gain
