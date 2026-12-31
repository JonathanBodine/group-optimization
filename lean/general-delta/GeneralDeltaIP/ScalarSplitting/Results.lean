import GeneralDeltaChallenges.SingleGain

/-! # Conformal splitting with a single gain

Strip off a small positive increment only when the remaining gain
would be strictly positive. Once the gain is within the bound, take
the entire remainder, including any part invisible to the gain row.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {w : Fin N → ℤ}

private theorem positive (step : SmallStep T w d)
    (u : Fin N → ℤ) (hu : T *ᵥ u = 0) (hp : 0 < w ⬝ᵥ u) :
    ∃ (k : ℕ) (v : Fin k → Fin N → ℤ), ∑ i, v i = u ∧
      ∀ i, T *ᵥ v i = 0 ∧ 0 < w ⬝ᵥ v i ∧ w ⬝ᵥ v i ≤ (d : ℤ) ∧
        ∀ j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0) := by
  induction hn : (w ⬝ᵥ u).toNat using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases hh : w ⬝ᵥ u ≤ (d : ℤ)
    · exact ⟨1,fun _ ↦ u,by simp,fun _ ↦ ⟨hu,hp,hh,fun _ ↦ ⟨id,id⟩⟩⟩
    obtain ⟨a,ha,hpos,hbound,box⟩ := step u hu hp
    have ker : T *ᵥ (u - a) = 0 := by rw [mulVec_sub,hu,ha,sub_zero]
    have gain : w ⬝ᵥ (u - a) = w ⬝ᵥ u - w ⬝ᵥ a := dotProduct_sub ..
    have smaller : (w ⬝ᵥ (u - a)).toNat < n := by omega
    obtain ⟨k,v,hs,hv⟩ := ih _ smaller (u - a) ker (by omega) rfl
    refine ⟨k+1,Fin.cons a v,?_,?_⟩
    · simp [Fin.sum_univ_succ,hs]
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      refine ⟨ha,hpos,hbound,fun j ↦ ?_⟩
      have := box j
      omega
    | succ i =>
      simp only [Fin.cons_succ]
      obtain ⟨ht,hg,hb,sign⟩ := hv i
      refine ⟨ht,hg,hb,fun j ↦ ?_⟩
      have := box j
      have signs := sign j
      rw [Pi.sub_apply] at signs
      exact ⟨fun _ ↦ signs.1 (by omega),fun _ ↦ signs.2 (by omega)⟩

theorem scalarSplitting : ScalarSplitting := by
  intro N h d T W step u hu hn
  have nz : W 0 ⬝ᵥ u ≠ 0 := by
    intro he
    apply hn
    funext i
    rw [Subsingleton.elim i 0]
    exact he
  rcases lt_or_gt_of_ne nz with neg | pos
  · have hT : T *ᵥ (-u) = 0 := by rw [mulVec_neg,hu,neg_zero]
    have hp : 0 < W 0 ⬝ᵥ (-u) := by rw [dotProduct_neg]; omega
    obtain ⟨k,v,hs,hv⟩ := positive step (-u) hT hp
    refine ⟨fun _ ↦ -1,fun _ ↦ -1,k,fun i ↦ -v i,fun i ↦ (W 0 ⬝ᵥ v i).toNat,
      by simp [dotProduct],by simp [hs],fun i ↦ ?_⟩
    obtain ⟨ht,hg,hb,sign⟩ := hv i
    refine ⟨by rw [mulVec_neg,ht,neg_zero],?_,by dsimp only; omega,fun j ↦ ?_⟩
    · funext j
      rw [Subsingleton.elim j 0,mulVec_neg,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
        Int.toNat_of_nonneg hg.le,mul_neg_one]
      rfl
    · have h := sign j
      simp only [Pi.neg_apply] at h ⊢
      exact ⟨fun _ ↦ neg_nonneg.mpr (h.2 (by omega)),fun _ ↦ neg_nonpos.mpr (h.1 (by omega))⟩
  · obtain ⟨k,v,hs,hv⟩ := positive step u hu pos
    refine ⟨fun _ ↦ 1,fun _ ↦ 1,k,v,fun i ↦ (W 0 ⬝ᵥ v i).toNat,by simp [dotProduct],hs,
      fun i ↦ ?_⟩
    obtain ⟨ht,hg,hb,sign⟩ := hv i
    refine ⟨ht,?_,by dsimp only; omega,sign⟩
    funext j
    rw [Subsingleton.elim j 0,Pi.smul_apply,smul_eq_mul,Int.toNat_of_nonneg hg.le,mul_one]
    rfl

end GroupOptimization.GeneralDeltaIP.Gain
