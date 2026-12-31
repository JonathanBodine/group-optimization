import GeneralDeltaChallenges.StackPricing
import GeneralDeltaIP.Supplied.Bounds
import GeneralDeltaIP.StackedBound.Results
import GeneralDeltaIP.Complement.Basic
import GeneralDeltaIP.Cap.Duality

/-! # From a pair of complements to a comparison panel -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap

theorem stackPricing : StackPricing := by
  intro a M g d hd split
  obtain ⟨B,hB,hs⟩ := split
  refine (regularPricing a M g B d hB hd).mono fun J h ↦ ?_
  obtain ⟨I,hI⟩ := h.pivot
  exact ⟨h.rank,h.entry,h.target,h.order,h.full,cap_one_of_tu _ h.tu h.full,
    hs _ _ h.rank h.tu h.full h.pivot h.bound,fullGains_of_pivot _ _ I d hI (h.bound I)⟩

private theorem mem_annihilator {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℤ) (x : Fin n → ℤ) :
    (fun j ↦ (x j : ℚ)) ∈ Binary.dual (rowSpace A) ↔ A *ᵥ x = 0 := by
  rw [dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  have he : A.map (Int.castRingHom ℚ) *ᵥ (fun j ↦ (x j : ℚ)) =
      (fun i ↦ ((A *ᵥ x) i : ℚ)) := by
    funext i
    exact ((Int.castRingHom ℚ).map_mulVec A x i).symm
  rw [he]
  simp [funext_iff]

namespace Comparison

variable {j r q a D g k : ℕ} {F : Comparison} {P : Matrix (Fin j) (Fin F.n) ℤ}
    {W : Matrix (Fin r) (Fin F.n) ℤ} {K : Matrix (Fin q) (Fin F.n) ℤ}

def panel (F : Comparison) (P : Matrix (Fin j) (Fin F.n) ℤ)
    (W : Matrix (Fin r) (Fin F.n) ℤ) : Panel :=
  ⟨⟨F.n,F.h,r,F.L,F.T,W,0,0,0,.bit false⟩,F.p,j,F.H,F.b,P⟩

theorem Promised.panel_valid (h : F.Promised D g k a)
    (hp : Additional F.H F.T P) (hs : rowSpace K = F.joint) (hw : Additional F.T K W) :
    (F.panel P W).Valid k 1 := by
  refine ⟨h.branch_count hp,h.entry hp,hp.full,fun x ↦ ?_⟩
  change Fin F.n → ℤ at x
  change stack F.H P *ᵥ x = 0 ↔ F.T *ᵥ x = 0 ∧ W *ᵥ x = 0
  have e : rowSpace (stack F.H P) = rowSpace F.T ⊔ rowSpace W := by
    rw [← Complement.stack_space,hw.span,hs,sup_eq_right.mpr
      (show rowSpace F.T ≤ F.joint from le_sup_right)]
    exact hp.span
  rw [← mem_annihilator,← mem_annihilator,← mem_annihilator,e,Binary.dual_sup]
  exact Submodule.mem_inf

def entryBound (D k : ℕ) := (jointBound D k).factorial * jointBound D k

theorem Promised.covers (h : F.Promised D g k a) (P : Matrix (Fin j) (Fin F.n) ℤ)
    (hs : rowSpace K = F.joint)
    (he : ∀ i j, |K i j| ≤ (entryBound D k : ℤ))
    (hi : ∃ I, K.submatrix id I =
      ((jointBound D k).factorial : ℤ) • (1 : Matrix (Fin q) (Fin q) ℤ))
    (hw : Additional F.T K W) :
    (∀ i j, |W i j| ≤ (entryBound D k : ℤ)) ∧
    (F.panel P W).Covers (TUData a (entryBound D k) g (gainBound D k a)) (entryBound D k) := by
  have entry : ∀ i j, |W i j| ≤ (entryBound D k : ℤ) := by
    obtain ⟨s,rfl⟩ := hw.selected
    exact fun i j ↦ he (s i) j
  obtain ⟨I,hI⟩ := hi
  have hl : rowSpace F.T ≤ rowSpace K := hs.symm ▸ (show rowSpace F.T ≤ F.joint from le_sup_right)
  obtain ⟨pivot,le⟩ := stackedBound F.T K W I h.tu hl (Nat.factorial_pos _) hI
    (hs ▸ h.joint_le : rho (rowSpace K) ≤ jointBound D k) hw
  have hr := h.gain_count hs hw
  exact ⟨entry,fun _ _ ht ↦ ⟨hr,entry,ht,h.order,h.basis,h.tu,pivot,fun J ↦
    (le J).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.factorial_pos _) hr))⟩⟩

end Comparison
end GroupOptimization.GeneralDeltaIP.Gain
