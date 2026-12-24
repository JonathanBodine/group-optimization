import TrimodularIP.Algorithm.Loose

/-!
# Lemma 3.2(c) · The common residue at denominator three

Each complemented row takes value 1/3 at the vertex. The induced
integral rows agree on u = Bv and kill the basis lattice modulo 3.
The kernel calculation of Proposition 2.3 forces agreement everywhere.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits PrimeBasis
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℤ}
    {u : Fin n → ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}

theorem loose_thirds (hv : IntegralPoint ((3 : ℝ) • v)) (i : X.Loose v) :
    X.slack v i.val = 1/3 ∨ X.slack v i.val = 2/3 := by
  obtain ⟨z,hz⟩ := hv
  let d := 3 * X.a i.val + (X.Q *ᵥ z) i.val
  have hd : (d : ℝ) = 3 * X.slack v i.val := by
    unfold d slack
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    change 3 * (X.a i.val : ℝ) + realVec (X.Q *ᵥ z) i.val = _
    rw [realVec_mulVec,hz,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_add]
  have hp : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [i.property.1])
  have hq : d < 3 := by exact_mod_cast (show (d : ℝ) < 3 by linarith [i.property.2])
  rcases (show d = 1 ∨ d = 2 by omega) with he|he <;> rw [he] at hd <;>
    norm_num at hd <;> [left; right] <;> linarith

theorem loose_signed_rows (X : UnitBox ι n) (v : Fin n → ℝ) :
    SignedRows (realMat X.Q) (realMat (X.looseMatrix v)) := by
  intro i
  refine ⟨i.val,(X.looseSign v i : ℝ),?_,?_⟩
  · unfold looseSign
    split <;> norm_num
  intro k
  simp [realMat,looseMatrix]

theorem complemented_value (hv : IntegralPoint ((3 : ℝ) • v)) (i : X.Loose v) :
    X.looseValue v i = 1/3 ∧ ∃ d : ℤ, 3 * (realVec ((X.looseMatrix v) i) ⬝ᵥ v) =
      ((1 + 3 * d : ℤ) : ℝ) := by
  rcases loose_thirds hv i with h|h
  · refine ⟨by simp [looseValue,h],-X.a i.val,?_⟩
    have he : realVec ((X.looseMatrix v) i) = realMat X.Q i.val := by
      ext j; simp [looseMatrix,looseSign,h,realMat]
    rw [he]
    change (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ v = 1/3 at h
    push_cast
    linarith
  · refine ⟨by norm_num [looseValue,h],X.a i.val - 1,?_⟩
    have he : realVec ((X.looseMatrix v) i) = -realMat X.Q i.val := by
      ext j; norm_num [looseMatrix,looseSign,h,realMat]
    rw [he,neg_dotProduct]
    change (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ v = 2/3 at h
    push_cast
    linarith

theorem Frame.normalized_row (h : Frame X v B D u 3) (i : X.Loose v) :
    ∃ H : Fin n → ℤ,
      realVec H = (3 : ℝ) • (realMat (X.looseMatrix v) * (realMat B)⁻¹) i ∧
      (∀ x, (3 : ℤ) ∣ H ⬝ᵥ (B *ᵥ x)) ∧ H ⬝ᵥ u ≡ 1 [ZMOD 3] := by
  have hv : IntegralPoint ((3 : ℝ) • v) := by simpa using h.denominator.2.1
  obtain ⟨d,hd⟩ := (complemented_value hv i).2
  obtain ⟨H,hh,hk,he⟩ := scaledRow h.nonsing h.det ((X.looseMatrix v) i)
  norm_num at hh
  refine ⟨H,hh,fun x ↦ ⟨_,hk x⟩,?_⟩
  have hh' := he v
  rw [h.origin,← cast_dot_chart,Int.cast_ofNat,hd] at hh'
  have eq : H ⬝ᵥ u = 1 + 3 * d := by exact_mod_cast hh'
  rw [Int.modEq_iff_dvd,eq]
  omega

theorem Frame.thirds (h : Frame X v B D u 3) (hl : Nonempty (X.Loose v)) :
    (∀ i, X.looseValue v i = 1/3) ∧
    ∃ γ, MassRows D (realMat (X.looseMatrix v) * (realMat B)⁻¹) γ ∧
      ∀ y : Fin n → ℤ, IntegralPoint (v + (realMat B)⁻¹ *ᵥ realVec y) ↔ TargetResidue γ y := by
  have hv : IntegralPoint ((3 : ℝ) • v) := by simpa using h.denominator.2.1
  obtain ⟨i₀⟩ := hl
  obtain ⟨γ,_,hk,hu⟩ := h.normalized_row i₀
  have hn : ¬ (3 : ℤ) ∣ γ ⬝ᵥ u := fun he ↦ (by norm_num : ¬(3 : ℤ) ∣ 1) (hu.dvd_iff.mp he)
  refine ⟨fun i ↦ (complemented_value hv i).1,γ,⟨⟨i₀⟩,h.identity,?_,?_,?_⟩,?_⟩
  · intro k I J
    simpa using h.mixed (X.loose_signed_rows v) k I J
  · intro i j
    obtain ⟨H,hH,hk',hu'⟩ := h.normalized_row i
    have he : γ j ≡ H j [ZMOD 3] := by
      simpa using agree h.prime h.det u hk hk' hu hu' (Pi.single j 1)
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp he
    refine ⟨t,?_⟩
    have hj := congrFun hH j
    rw [realVec_apply,Pi.smul_apply,smul_eq_mul] at hj
    rw [← hj]
    exact_mod_cast (show H j = γ j + 3 * t by omega)
  · by_contra! ha
    exact hn (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (ha i) (u i))
  · intro y
    rw [(chart_congruence h.prime h.det h.origin hk hn).test, TargetResidue]
    rw [Int.modEq_iff_dvd] at hu ⊢
    omega

theorem Frame.coordinates [Fintype ι] {p : ℤ} (h : Frame X v B D u p) :
    X.Coordinates v B D u p := by
  refine ⟨h.origin,h.denominator,h.prime,h.det,h.positions,h.tu,h.identity,h.minors,
    h.congruence,h.looseTest,?_,chartRays h.identity h.tu⟩
  rintro rfl
  exact h.thirds

end GroupOptimization.TrimodularIP.UnitBox

namespace GroupOptimization.TrimodularIP

/-- All four parts of Lemma 3.2, including basis existence and arbitrary
basis choice, both signs, and the case with no loose rows. -/
theorem coordinatesAtFractionalVertex : CoordinatesAtFractionalVertex := by
  intro ι _ n X v hm hv hn
  refine ⟨hv.basis_exists, fun b hb ↦ ?_⟩
  obtain ⟨D,u,p,h⟩ := UnitBox.frame_of_basis (UnitBox.original_bounds hm) hn hb
  exact ⟨D,u,p,h.coordinates⟩

end GroupOptimization.TrimodularIP
