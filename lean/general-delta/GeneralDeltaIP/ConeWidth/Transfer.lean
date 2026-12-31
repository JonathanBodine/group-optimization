import GeneralDeltaIP.ConeWidth.Detect
import GeneralDeltaIP.SharpCompression.Results

/-!
# Transferring vanishing through an integral change of gain coordinates

The modulus is kept fixed in this argument. The direction in the
compressed gain coordinates may be zero, even for a nonzero input.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.ConeWidth

open Finset Matrix Module Cap
open scoped Classical

variable {N h r a d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
variable {M k c : ℕ} {b : Fin r → ℤ}

def Kill (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (M : ℕ) (b : Fin r → ℤ) : Prop :=
  ∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
    (∀ j, (M : ℤ) ∣ (W *ᵥ x) j) → b ⬝ᵥ (W *ᵥ x) = 0

def Small (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (b : Fin r → ℤ) (c : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ c ∧
    ∀ x, Cone T (univ \ S) x → realGain b ⬝ᵥ (realMatrix W *ᵥ x) = 0

theorem zero (hb : b = 0) : Small T W b c :=
  ⟨∅,by simp,fun _ _ ↦ by simp [hb,realGain, dotProduct]⟩

def KillAt (k d M c : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    Fits TUFamily T → rho (rowSpace T ⊔ rowSpace W) ≤ d →
    finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ k →
      ∀ b : Fin r → ℤ, Kill T W M b → Small T W b c

theorem transfer (hd : 0 < d)
    (solve : ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ k → Fits TUFamily T → Frame T W d → ∀ b, Kill T W M b → Small T W b c) :
    KillAt k d M c := by
  intro N h r T W reg cap rank b kill
  have top : rho (rowSpace T) ≤ 1 := reg
  obtain ⟨t,s,U,V,C,hs,frame,eq,_,int,real⟩ :=
    integralCompression T W (top.trans hd) cap
  have hu : Fits TUFamily U := by rwa [Fits,eq]
  have nul : Kill U V M (b ᵥ* C) := by
    intro x bx ux mod
    have tx : T *ᵥ x = 0 := int_combined_kernel_mono (by simpa using eq.ge) ux ux
    have dvd (j) : (M : ℤ) ∣ (W *ᵥ x) j := by
      rw [int x tx]
      change (M : ℤ) ∣ ∑ i, C j i * (V *ᵥ x) i
      exact dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (mod i) _
    have val := kill x bx tx dvd
    rwa [int x tx,dotProduct_mulVec] at val
  obtain ⟨S,bound,ann⟩ := solve U V (hs.trans_le rank) hu frame _ nul
  refine ⟨S,bound,?_⟩
  intro x hx
  have cast : realGain (b ᵥ* C) = realGain b ᵥ* realMatrix C := by
    ext
    simp [realGain, realMatrix, vecMul, dotProduct]
  rw [real x hx.2.2, dotProduct_mulVec, ← cast]
  exact ann x ⟨hx.1,hx.2.1,real_kernel_mono eq.le hx.2.2⟩

end GroupOptimization.GeneralDeltaIP.Gain.ConeWidth
