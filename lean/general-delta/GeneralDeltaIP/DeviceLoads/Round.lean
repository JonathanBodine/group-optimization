import GeneralDeltaIP.DeviceReduction.Read
import GeneralDeltaIP.DeviceReduction.Branch
import GeneralDeltaIP.BoxRound.Results

/-!
# Realizing an integral multiple of one incident trace

Scale the weighted sum to total mass `m`. No original load increases.
Strict kernel rounding keeps the pinned coordinates and the prescribed
trace exact, because both already have integral values.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) {d C k s m : ℕ} {B : Finset (Fin n)}

private theorem exact_entry {v : ℝ} {u z : ℤ} (near : |v - (u : ℝ)| < 1)
    (eq : v = (z : ℝ)) : u = z := by
  rw [eq] at near
  have h : |z - u| < 1 := by exact_mod_cast near
  rw [abs_lt] at h
  omega

private theorem binary_entry {v : ℝ} {u : ℤ} (near : |v - (u : ℝ)| < 1)
    (lo : 0 ≤ v) (hi : v ≤ 1) : u = 0 ∨ u = 1 := by
  rw [abs_lt] at near
  have lower : -1 < u := by exact_mod_cast (show -1 < (u : ℝ) by linarith)
  have upper : u < 2 := by exact_mod_cast (show (u : ℝ) < 2 by linarith)
  omega

theorem weighted_trace {j : Fin l} (hj : P.L.S.incident P.u j) (A : Arm G)
    (spec : ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v)
    (t : Transfer) {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (trace : ∀ h, f h ∘ P.L.trace j = t)
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1)
    (large : (m : ℝ) < ∑ h, w h) : A.Can ((m : ℤ) • t) := by
  let c := (m : ℝ) / ∑ h, w h
  have pos : 0 < ∑ h, w h := lt_of_le_of_lt (by positivity) large
  have lo : 0 ≤ c := by unfold c; positivity
  have hi : c ≤ 1 := (div_le_one pos).mpr large.le
  let y := c • ∑ h, w h • realGain (f h)
  have val (a) : y a = c * ∑ h, w h * (f h a : ℝ) := by
    simp [y, Finset.sum_apply, realGain]
  have ker : realMatrix D.E *ᵥ y = 0 := by
    unfold y
    rw [mulVec_smul, mulVec_sum]
    suffices (∑ h, realMatrix D.E *ᵥ (w h • realGain (f h))) = 0 by rw [this, smul_zero]
    apply sum_eq_zero
    intro h _
    rw [mulVec_smul, real_image, (work h).ker]
    ext
    simp [realGain]
  obtain ⟨x, hx, near⟩ := round_kernel D.tu D.full y ker
  have legal : P.Legal (.inr j) x := by
    refine ⟨hx, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      apply binary_entry (near _)
      · rw [val]
        exact mul_nonneg lo (sum_nonneg fun h _ ↦
          mul_nonneg (nn h) (by exact_mod_cast (work h).pos i))
      · rw [val]
        exact (mul_le_of_le_one_right lo (load i)).trans hi
    · intro a ha
      have off := (mem_filter.mp ha).2.2
      apply exact_entry (near a)
      rw [val, Int.cast_zero]
      simp [fun h ↦ (work h).on a off]
  have eq : P.signal (.inr j) x = (m : ℤ) • t := by
    rw [signal, ite_eq_left hj]
    funext i
    apply exact_entry (near (P.L.trace j i))
    have coord (h) : f h (P.L.trace j i) = t i := congrFun (trace h) i
    simp only [val, coord, ← sum_mul, ← mul_assoc, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_natCast]
    rw [show c * ∑ h, w h = (m : ℝ) from div_mul_cancel₀ _ pos.ne']
  obtain ⟨u, lift, tr, _⟩ := (spec _ _ _).mpr
    (show P.realize (.inr j) _ (P.pay (.inr j) x).1 (P.pay (.inr j) x).2 from
      ⟨x, legal, eq, rfl⟩)
  exact ⟨u, lift, tr⟩

end GroupOptimization.GeneralDeltaIP.Packing.Node
