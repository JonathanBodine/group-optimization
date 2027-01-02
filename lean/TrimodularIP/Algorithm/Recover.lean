import TrimodularIP.Algorithm.OuterProbe

/-!
# Solving for the original point from a rational slack vector

The rational expression uses the signed adjugate of any full row basis.
It also applies to the final all-bits system in Theorem 3.6.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Margin Function
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {x y : Fin n → ℝ}

omit [Fintype ι] in
theorem slack_injective (hf : Full X.Q) : Injective X.slack := by
  intro x y he
  apply mulVec_injective_iff.mpr hf
  ext i
  exact add_left_cancel (show (X.a i:ℝ) + (realMat X.Q *ᵥ x) i =
    (X.a i:ℝ) + (realMat X.Q *ᵥ y) i from congrFun he i)

/-- Recover coordinates from the indicated n entries. The remaining
entries can be checked separately for consistency. -/
def recover (X : UnitBox ι n) (f : Fin n → ι) (C : Matrix (Fin n) (Fin n) ℤ)
    (s : ι → ℚ) : Fin n → ℚ :=
  let p := |(X.Q.submatrix f id).det|
  (p : ℚ)⁻¹ • ((C.map (Int.castRingHom ℚ)) *ᵥ (fun i ↦ s (f i) - X.a (f i)))

theorem recovery_basis (hf : Full X.Q) :
    ∃ (f : Fin n → ι) (C : Matrix (Fin n) (Fin n) ℤ), (X.Q.submatrix f id).det ≠ 0 ∧
      ∀ s x, X.slack x = toReal s → toReal (X.recover f C s) = x := by
  obtain ⟨f,hf⟩ := full_iff.mp hf
  let A := X.Q.submatrix f id
  let p := |A.det|
  obtain ⟨C,_,hc⟩ := scaledInverse (B := A) hf (p := p) rfl
  refine ⟨f,C,hf,?_⟩
  intro s x hs
  let d := fun i ↦ s (f i) - (X.a (f i) : ℚ)
  have ha : toReal d = realMat A *ᵥ x := by
    ext i
    change ((s (f i) - (X.a (f i) : ℚ) : ℚ) : ℝ) = (realMat X.Q *ᵥ x) (f i)
    rw [Rat.cast_sub,Rat.cast_intCast]
    change toReal s (f i) - (X.a (f i) : ℝ) = _
    rw [← hs,slack,add_sub_cancel_left]
  have hP : (p:ℝ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mpr hf)
  have he : toReal (X.recover f C s) = (p:ℝ)⁻¹ • (realMat C *ᵥ toReal d) := by
    ext i
    simp [toReal,recover,p,A,d,realMat,mulVec,dotProduct]
  rw [he,ha,hc,smul_mulVec,mulVec_mulVec,nonsing_inv_mul _ (det_isUnit hf),one_mulVec,
    inv_smul_smul₀ hP]

theorem rational_of_slack (hf : Full X.Q) {a : ι → ℚ} (ha : X.slack x = toReal a) :
    ∃ z : Fin n → ℚ, toReal z = x := by
  obtain ⟨f,C,_,he⟩ := recovery_basis hf
  exact ⟨_,he a x ha⟩

end GroupOptimization.TrimodularIP.UnitBox
