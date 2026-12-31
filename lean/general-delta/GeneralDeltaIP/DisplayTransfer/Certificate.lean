import GeneralDeltaIP.DisplayTransfer.Bounds
import GeneralDeltaIP.ScaledRows.Effects

/-! # A uniform splitting constant over all the gain branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Comparison

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {F : Comparison} {E : Encoding} {D g k j r q : ℕ} {z : Value}
    {U : Matrix (Fin F.h) (Fin F.n) ℤ} {P : Matrix (Fin j) (Fin F.n) ℤ}
    {W : Matrix (Fin r) (Fin F.n) ℤ} {K : Matrix (Fin q) (Fin F.n) ℤ}

def Certified (E : Encoding) (D k B : ℕ) : Prop :=
  ∀ {N h q r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) (z : Value),
    LinearIndependent ℚ (overQ T).row → rho (rowSpace T) ≤ D → E N (rowSpace T) z →
    rowSpace T ≤ rowSpace K → Scaled K (capJoint D k).factorial →
    rho (rowSpace K) ≤ capJoint D k → r ≤ k → Additional T K W →
      Splits T W B ∧ FullGains T W (capStack D k)

theorem certified {P : Family} (hD : 0 < D) (rep : Represents E P)
    (split : ∀ k d, 0 < d → ClassSplitting P k d) (k : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Certified E D k B := by
  have hd := hD.trans_le (show D ≤ capStack D k from le_max_left _ _)
  obtain ⟨B,hB,work⟩ := scaledEffects P D (capJoint D k) _ k (capStack D k)
    (Nat.factorial_pos _) (le_max_left _ _) (le_max_right _ _) (split _ _ hd)
  exact ⟨B,hB,fun T K W z full cap enc ↦ work T K W full cap (rep _ _ z enc)⟩

theorem Close.covered {B : ℕ} (h : F.Close E D g k z) (ok : Certified E D k B)
    (P : Matrix (Fin j) (Fin F.n) ℤ) (hs : rowSpace K = F.joint)
    (he : ∀ i j, |K i j| ≤ (maxEntry (capJoint D k) : ℤ))
    (hi : Scaled K (capJoint D k).factorial) (hw : Additional F.T K W) :
    (∀ i j, |W i j| ≤ (maxEntry (capJoint D k) : ℤ)) ∧
    (F.package z P W).Covers (SplitData E D k (maxEntry (capJoint D k)) g B (capStack D k))
      (maxEntry (capJoint D k)) := by
  have entry : ∀ i j, |W i j| ≤ (maxEntry (capJoint D k) : ℤ) := by
    obtain ⟨s,rfl⟩ := hw.selected
    exact fun i j ↦ he (s i) j
  have hl : rowSpace F.T ≤ rowSpace K := hs.symm ▸ (show rowSpace F.T ≤ F.joint from le_sup_right)
  have hr := h.fewGains hs hw
  have effects := ok F.T K W z h.basis h.small h.display hl hi (by rw [hs]; exact h.capJoint_le) hr hw
  exact ⟨entry,fun _ _ ht ↦ ⟨⟨h.basis,h.small,h.order,h.display⟩,
    hr,entry,ht,effects.1,effects.2⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain.Comparison
