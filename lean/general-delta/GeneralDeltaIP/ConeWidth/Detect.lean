import GeneralDeltaChallenges.ConeWidth
import GeneralDeltaIP.PartPinning.TU

/-!
# Detecting a row with a zero-residue binary word

First remove the content of the row. Modulo two a coefficient of the
primitive row is nonzero. A small lift detecting that row can be
scaled by both the lifting modulus and the required residue modulus.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

private theorem odd_entry {r : ℕ} {c q : Fin r → ℤ} (unit : q ⬝ᵥ c = 1) :
    ∃ i, ¬ (2 : ℤ) ∣ c i := by
  by_contra! even
  have h : (2 : ℤ) ∣ q ⬝ᵥ c := dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (even i) _
  rw [unit] at h
  omega

theorem detects : Detects := by
  intro r d M hd hM
  obtain ⟨ε,L,hε,hL,lift⟩ := regularLift r d hd
  let t : ℝ := L * (M : ℝ)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,_,hit⟩ := marked_lift r 2 (by decide) (ε/t) (div_pos hε ht)
  obtain ⟨k,hk⟩ := exists_nat_gt K
  refine ⟨k,?_⟩
  intro N h T W reg frame wide a ha
  obtain ⟨c,q,n,hn,hc,eq⟩ := primitive_gain a ha
  have width : Wide (sites T W univ 1) K := by
    intro b hb
    obtain ⟨u,hu,v,hv,le⟩ := wide b hb
    exact ⟨u,hu,v,hv,hk.le.trans le⟩
  obtain ⟨x,v,box,ker,gain,mark⟩ := hit T W width c (odd_entry hc)
  have small (i) : 0 ≤ (t • x) i ∧ (t • x) i ≤ ε := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ht.le (box i).1, (le_div_iff₀' ht).mp (box i).2⟩
  have read : realMatrix W *ᵥ (t • x) = (L : ℝ) • realGain ((M : ℤ) • v) := by
    rw [mulVec_smul, gain, realGain_scale, ← mul_smul]
  obtain ⟨y,by',ty,wy⟩ := lift T W le_rfl frame reg (t • x) ((M : ℤ) • v) small
    (by rw [mulVec_smul,ker,smul_zero]) read
  refine ⟨y,by',ty,fun j ↦ ?_,?_⟩
  · rw [wy, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have nz : c ⬝ᵥ v ≠ 0 := fun e ↦ mark (by rw [e]; exact dvd_zero _)
  rw [eq,wy,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  exact mul_ne_zero (by omega) (mul_ne_zero (by omega) (mul_ne_zero (by omega) nz))

end GroupOptimization.GeneralDeltaIP.Gain
