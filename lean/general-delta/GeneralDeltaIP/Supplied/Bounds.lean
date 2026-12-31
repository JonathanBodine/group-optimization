import GeneralDeltaChallenges.Supplied
import GeneralDeltaIP.RegularPricing.Single
import GeneralDeltaIP.Intersection.Results

/-! # Fixed parameters for a supplied TU comparison -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap

theorem singleSplitting : SingleSplitting := by
  intro d hd
  refine ⟨d,hd,?_⟩
  intro n h r T W hr tu full _ bound
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · intro u _ hn
    exact (hn (Subsingleton.elim _ _)).elim
  exact singleGain T W tu full bound

theorem jointBound_pos {D : ℕ} (k : ℕ) (hD : 0 < D) : 0 < jointBound D k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) hD

theorem gainBound_pos {D : ℕ} (k a : ℕ) (hD : 0 < D) : 0 < gainBound D k a :=
  Nat.mul_pos (jointBound_pos k hD) (pow_pos (Nat.factorial_pos _) _)

namespace Comparison

variable {F : Comparison} {D g k a j q r : ℕ} {P : Matrix (Fin j) (Fin F.n) ℤ}
    {K : Matrix (Fin q) (Fin F.n) ℤ} {W : Matrix (Fin r) (Fin F.n) ℤ}

theorem Promised.joint_le (h : F.Promised D g k a) : rho F.joint ≤ jointBound D k := by
  have ht := rho_le_iff.mpr (cap_one_of_tu _ h.tu h.basis)
  have le := (max_le_iff.mp (Intersection.distanceBound _ _ _ h.near)).2
  exact le.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ h.cap) ht).trans_eq (mul_one _))

theorem Promised.branch_count (h : F.Promised D g k a) (hp : Additional F.H F.T P) :
    j ≤ k := by
  have hi : Presents F.H (rowSpace F.H) := ⟨h.full,rfl⟩
  have he : Presents (stack F.H P) (rowSpace F.H ⊔ rowSpace F.T) := ⟨hp.full,hp.span⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace F.H) (rowSpace F.T)
  have hn := h.near
  unfold Binary.distance at hn
  have := hi.dim
  have := he.dim
  omega

theorem Promised.gain_count (h : F.Promised D g k a) (hs : rowSpace K = F.joint)
    (hw : Additional F.T K W) : r ≤ a := by
  have he : Presents (stack F.T W) F.joint :=
    ⟨hw.full,hw.span.trans (by rw [hs,sup_eq_right.mpr (show rowSpace F.T ≤ F.joint from le_sup_right)])⟩
  exact Nat.le_of_add_le_add_left (he.dim.symm.trans_le h.excess)

theorem Promised.entry (h : F.Promised D g k a) (hp : Additional F.H F.T P) :
    ∀ i z, |P i z| ≤ (1 : ℤ) := by
  obtain ⟨s,rfl⟩ := hp.selected
  intro i z
  obtain ⟨u,hu⟩ := h.tu.apply (s i) z
  change |F.T (s i) z| ≤ _
  rw [← hu]
  cases u <;> decide

end Comparison
end GroupOptimization.GeneralDeltaIP.Gain
