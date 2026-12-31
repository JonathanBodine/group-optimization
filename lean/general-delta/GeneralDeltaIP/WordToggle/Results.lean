import GeneralDeltaChallenges.WordParts

/-! # Toggling a rounded signed union of parts

The negative positions can remove entries only from selected parts.
The positive positions can add entries only from the other parts.
This realizes the signed correction in the splitting argument of
0fb6a692a7955117.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r m c L : ℕ} {ε : ℝ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

private theorem union_bounds (hf : Partition T z f) (a : Fin m → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (j : Fin N) :
    0 ≤ SignedUnion f a j ∧ SignedUnion f a j ≤ z j := by
  have H (i) : 0 ≤ a i * f i j ∧ a i * f i j ≤ f i j := by
    rcases hf.binary i j with e | e <;> simp [e, ha i]
  rw [SignedUnion, ← hf.total, Finset.sum_apply, Finset.sum_apply]
  exact ⟨sum_nonneg fun i _ ↦ (H i).1, sum_le_sum fun i _ ↦ (H i).2⟩

theorem Partition.toggle (hf : Partition T z f) (round : OnParts T W f c L ε)
    (A : Finset (Fin m)) (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ)
    (hs : ∀ i, (i ∈ A → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ A → 0 ≤ s i ∧ s i ≤ 1))
    (hc : (univ.filter (fun i ↦ s i ≠ 0)).card ≤ c)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ ε)
    (he : (∑ i, (b i * (s i : ℝ)) • realGain (readings W f i)) = (L : ℝ) • realGain p) :
    ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧
      W *ᵥ v = (∑ i ∈ A, readings W f i) + (L : ℤ) • p ∧
      ∀ j, 0 ≤ v j ∧ v j ≤ z j := by
  let a := fun i ↦ if i ∈ A then (1 : ℤ) else 0
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 := by unfold a; split <;> decide
  have hsum (i) : 0 ≤ (a + s) i ∧ (a + s) i ≤ 1 := by
    rw [Pi.add_apply]
    by_cases hi : i ∈ A
    · have := (hs i).1 hi
      rw [show a i = 1 from ite_eq_left hi]
      omega
    simpa [a, hi] using (hs i).2 hi
  have hsign (i) : -1 ≤ s i ∧ s i ≤ 1 := by
    have := ha i
    have h := hsum i
    rw [Pi.add_apply] at h
    omega
  obtain ⟨u, ht, hw, hu⟩ := round s b p hsign hc hb he
  refine ⟨(∑ i ∈ A, f i) + u, ?_, ?_, ?_⟩
  · rw [mulVec_add, mulVec_sum, ht, add_zero]
    exact sum_eq_zero fun i _ ↦ hf.ker i
  · rw [mulVec_add, mulVec_sum, hw]
    rfl
  have start : SignedUnion f a = ∑ i ∈ A, f i := by
    simp [SignedUnion, a, ite_smul]
  have finish : SignedUnion f (a + s) = SignedUnion f a + SignedUnion f s := by
    simp only [SignedUnion, Pi.add_apply, add_smul, sum_add_distrib]
  intro j
  have h₀ := union_bounds hf a ha j
  have h₁ := union_bounds hf (a + s) hsum j
  rw [finish, Pi.add_apply] at h₁
  rw [← start, Pi.add_apply]
  have := hu j
  omega

end GroupOptimization.GeneralDeltaIP.Gain
