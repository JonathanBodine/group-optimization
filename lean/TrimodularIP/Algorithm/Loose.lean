import TrimodularIP.Algorithm.Frame

/-!
# Lemma 3.2(b) · Tests from loose rows

Both orientations of every loose row work. The circuit estimate uses
the signed circuit, including when it is neither positive nor negative.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits PrimeBasis
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
    {p : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    {u : Fin n → ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}

theorem loose_nonintegral (i : X.Loose v) (d : ℤ) : realVec (X.Q i.val) ⬝ᵥ v ≠ d := by
  intro he
  have h : X.slack v i.val = ((X.a i.val + d : ℤ) : ℝ) := by
    rw [Int.cast_add,← he]
    rfl
  have hh := i.property
  rw [h] at hh
  have hlo : 0 < X.a i.val + d := by exact_mod_cast hh.1
  have hhi : X.a i.val + d < 1 := by exact_mod_cast hh.2
  omega

theorem loose_signed (i : X.Loose v) (σ : ℤ) (hσ : |σ| = 1) (d : ℤ) :
    realVec (σ • X.Q i.val) ⬝ᵥ v ≠ d := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with rfl|rfl
  · simpa using loose_nonintegral i d
  have he : realVec ((-1 : ℤ) • X.Q i.val) = -realVec (X.Q i.val) := by ext; simp
  rw [he,neg_dotProduct]
  intro hd
  exact loose_nonintegral i (-d) (by rw [Int.cast_neg, ← hd, neg_neg])

variable [Fintype ι]

theorem Frame.looseTest (h : Frame X v B D u p) (i : X.Loose v)
    (σ : ℤ) (hσ : |σ| = 1) :
    ∃ H, realVec H = ((p : ℝ) * σ) • (realMat X.Q * (realMat B)⁻¹) i.val ∧
      ChartTest B v u p H ∧
      ∀ r : Fin n → ℤ, Circuit (columns D) (D *ᵥ r) → |H ⬝ᵥ r| ≤ 3 := by
  obtain ⟨H,hH,ht⟩ := loose_row_test h.prime h.det h.origin _
    (loose_signed i σ hσ)
  have he : realVec H = ((p : ℝ) * σ) • (realMat X.Q * (realMat B)⁻¹) i.val := by
    have hs : realVec (σ • X.Q i.val) = (σ : ℝ) • realMat X.Q i.val := by
      ext j; simp [realMat]
    rw [hH,hs,smul_vecMul,smul_smul]
    rfl
  refine ⟨H,he,ht,fun r hr ↦ ?_⟩
  let S := realMat X.Q * (realMat B)⁻¹
  have hm : FullMinorBound (stacked D S) (3 / (p : ℝ)) :=
    fun f ↦ h.mixed (SignedRows.refl _) n f id
  have hb : |(S *ᵥ realVec r) i.val| ≤ 3 / (p : ℝ) :=
    signed_circuit_row h.identity h.tu hm hr i.val
  have hp : 0 < (p : ℝ) := by exact_mod_cast h.denominator.1
  have ha : |(σ : ℝ)| = 1 := by exact_mod_cast hσ
  suffices hz : |((H ⬝ᵥ r : ℤ) : ℝ)| ≤ 3 by exact_mod_cast hz
  rw [cast_dot_chart,he,smul_dotProduct,smul_eq_mul,abs_mul,abs_mul,abs_of_pos hp,ha,
    mul_one,mul_comm]
  exact (le_div_iff₀ hp).mp hb

end GroupOptimization.TrimodularIP.UnitBox
