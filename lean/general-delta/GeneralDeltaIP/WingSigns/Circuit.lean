import GeneralDeltaChallenges.Wings
import GeneralDeltaChallenges.Frame
import GeneralDeltaIP.SignedCopies.Stack

/-! # Undoing column signs on circuits

Unit signs preserve real support and integer content. Applying them to
a competitor for support minimality returns a competitor in the signed
kernel.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Circuits Matrix Finset Gain

variable {N h : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {σ : Fin N → ℤ}

private theorem signed_support (hs : ∀ i, |σ i| = 1) (x : Fin N → ℝ) :
    Function.support (realVec σ * x) = Function.support x := by
  ext i
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with eq | eq <;>
    simp [Function.mem_support, eq]

private theorem signed_ne (hs : ∀ i, |σ i| = 1) {x : Fin N → ℝ} (nx : x ≠ 0) :
    realVec σ * x ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord nx
  have mem : i ∈ Function.support (realVec σ * x) := (signed_support hs x).symm ▸
    (show i ∈ Function.support x from hi)
  exact fun eq ↦ mem (congrFun eq i)

private theorem signed_mem (hs : ∀ i, |σ i| = 1) {x : Fin N → ℝ} (hx : x ∈ null M) :
    realVec σ * x ∈ null (signedCols M σ) := by
  change realMat (signedCols M σ) *ᵥ (realVec σ * x) = 0
  change realMat M *ᵥ x = 0 at hx
  rw [← hx]
  ext i
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ ↦ ?_
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs j) with eq | eq <;>
    simp [realMat, signedCols, eq]

theorem unsign_circuit (hs : ∀ i, |σ i| = 1) {x : Fin N → ℤ}
    (hx : Circuit (null (signedCols M σ)) x) : Circuit (null M) (σ * x) := by
  have eq : realVec (σ * x) = realVec σ * realVec x := by ext; simp
  refine ⟨⟨eq.symm ▸ signed_ne hs hx.elementary.ne, ?_, ?_⟩, ?_⟩
  · exact mem_null.mpr ((SignedCopies.orient_mul M σ x).symm.trans
      (mem_null.mp hx.elementary.mem))
  · intro y hy ny sub
    rw [eq, signed_support hs] at sub ⊢
    have he := hx.elementary.minimal _ (signed_mem hs hy) (signed_ne hs ny)
      (by rwa [signed_support hs])
    rwa [signed_support hs] at he
  · have size (i) : ((σ * x) i).natAbs = (x i).natAbs := by
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with e | e <;> simp [e]
    rw [funext size]
    exact hx.primitive

end GroupOptimization.GeneralDeltaIP.Flow
