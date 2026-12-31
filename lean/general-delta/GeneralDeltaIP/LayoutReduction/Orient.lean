import GeneralDeltaChallenges.QuietPacking
import GeneralDeltaIP.MarkedOrientation.Results

/-! # Reorienting a coupled system without changing its trace coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Reorientation

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open SignedCopies

variable {N n h e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {s : Fin n → ℤ}

theorem signed_rows (full : LinearIndependent ℚ (overQ E).row) (hs : ∀ i, |s i| = 1) :
    LinearIndependent ℚ (overQ (orient E s)).row := by
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  apply full g
  funext i
  have he := congrFun hg i
  have nz : (s i : ℚ) ≠ 0 := by exact_mod_cast abs_ne_zero.mp (by rw [hs]; decide)
  apply mul_right_cancel₀ nz
  simpa [Finset.sum_apply, overQ, orient, ← mul_assoc, ← Finset.sum_mul] using he

theorem real_sign (E : Matrix (Fin e) (Fin n) ℤ) (s : Fin n → ℤ) (w : Fin n → ℝ) :
    realMatrix (orient E s) *ᵥ w = realMatrix E *ᵥ (realGain s * w) := by
  ext i
  simp [realMatrix, realGain, orient, Matrix.mulVec, dotProduct, mul_assoc]

theorem invol (hs : ∀ i, |s i| = 1) (w : Fin n → ℝ) :
    realGain s * (realGain s * w) = w := by
  funext i
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with h|h <;> simp [realGain,h]

theorem twist (couple : Coupled T E π) (hs : ∀ i, |s i| = 1) :
    Coupled (orient T (s ∘ π)) (orient E s) π := by
  refine ⟨orient_tu couple.tu hs, signed_rows couple.full hs, couple.embedding, ?_, ?_, ?_⟩
  · intro u hu
    rw [real_sign] at hu ⊢
    exact couple.down _ hu
  · intro x hx
    rw [real_sign] at hx
    obtain ⟨u, hu, proj⟩ := couple.up _ hx
    refine ⟨realGain s * u, ?_, ?_⟩
    · rw [real_sign, invol hs, hu]
    · change realGain (s ∘ π) * (u ∘ π) = x
      rw [proj, invol (s := s ∘ π) (fun i ↦ hs (π i))]
  · intro u hu eq
    rw [real_sign] at hu
    have vanish : realGain s * u = 0 := couple.faithful _ hu (by
      change realGain (s ∘ π) * (u ∘ π) = 0
      rw [eq, mul_zero])
    rw [← invol hs u, vanish, mul_zero]

theorem interior {d g : ℕ} {z : Fin N → ℤ} (bz : ∀ i, z i = 0 ∨ z i = 1)
    (hs : ∀ i, |s i| = 1) (proj : s ∘ π = around z)
    (near : Near T E π z d g) :
    ∃ y, realMatrix (orient E s) *ᵥ y = 0 ∧
      (∀ i, 1 / ((2*d.factorial : ℕ) : ℝ) ≤ y (π i) ∧ y (π i) ≤ 1) ∧
      ∀ a, |y a| ≤ ((1+g : ℕ) : ℝ) := by
  obtain ⟨u, hu, face, bound⟩ := near
  refine ⟨realGain s * u, by rw [real_sign, invol hs, hu], ?_, ?_⟩
  · intro i
    have le := face.2.1 i (mem_univ i)
    have he : s (π i) = around z i := congrFun proj i
    have hf : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    have half : (1 : ℝ) / (2*d.factorial) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have pos : (0 : ℝ) ≤ (d.factorial : ℝ)⁻¹ := by positivity
    rcases bz i with h|h <;> simp [realGain, he, around, h] at le half ⊢ <;> constructor <;> linarith
  · intro a
    have ha : |(s a : ℝ)| = 1 := by exact_mod_cast hs a
    simpa [realGain, abs_mul, ha] using bound a

end GroupOptimization.GeneralDeltaIP.Packing.Reorientation
