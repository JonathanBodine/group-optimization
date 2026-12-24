import TrimodularIP.SearchCode.ChartCode
import TrimodularIP.Timing.ShiftCode

/-! # Determining integrality and producing a congruence in the all-tight case -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open Short
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {x : Query n}
    {B : Mat ℤ n n} {D : Matrix (X.Tight (liftQ x)) (Fin n) ℤ}
    {u : Vec ℤ n} {p : ℤ}

theorem integral_iff : IntegralPoint (liftQ x) ↔ ∀ j, x j = (shift x j : ℚ) := by
  constructor
  · rintro ⟨z,hz⟩ j
    have e : x j = (z j : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_intCast]
      exact (congrFun hz j).symm
    simp [shift,e]
  intro h
  refine ⟨shift x, ?_⟩
  ext j
  rw [liftQ,h j,Rat.cast_intCast]; rfl

theorem fractional (hi : ¬ IntegralPoint (liftQ x)) : ∃ j, x j ≠ (shift x j : ℚ) :=
  not_forall.mp (mt integral_iff.mpr hi)

/-- A nonintegral coordinate identifies a row of the adjugate detecting
the affine shift. Its overall sign has no effect on the test. -/
theorem test_of_fractional (h : X.Frame (liftQ x) B D u p) {j : Fin n}
    (hj : x j ≠ (shift x j : ℚ)) : ChartTest B (liftQ x) u p (B.adjugate j) := by
  have hd : p ∣ B.det := by rw [← h.det,abs_dvd]
  apply chart_congruence h.prime h.det h.origin
  · intro z
    change p ∣ (B.adjugate *ᵥ (B *ᵥ z)) j
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_left hd _
  intro hz
  rw [← h.det,abs_dvd] at hz
  obtain ⟨d,hd'⟩ := hz
  have e : realVec (B.adjugate *ᵥ u) = (B.det : ℝ) • liftQ x := by
    rw [realVec_mulVec,← h.origin,mulVec_mulVec,← realMat_product,adjugate_mul]
    have g : realMat (B.det • (1 : Mat ℤ n n)) = (B.det : ℝ) • (1 : Mat ℝ n n) := by
      ext i j
      simp only [realMat, Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, Int.cast_mul]
      split <;> simp
    rw [g,smul_mulVec,one_mulVec]
  have ej : ((B.adjugate j ⬝ᵥ u : ℤ) : ℝ) = (B.det : ℝ) * (x j : ℝ) := congrFun e j
  rw [hd', Int.cast_mul] at ej
  have ee := mul_left_cancel₀ (Int.cast_ne_zero.mpr h.nonsing) ej
  have e' : x j = (d : ℚ) :=
    Rat.cast_injective (α := ℝ) (ee.symm.trans (Rat.cast_intCast _).symm)
  exact hj (by simp [shift,e'])

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {src : Ω → Value}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {x : ∀ i, Query (n i)}
    {B : ∀ i, Mat ℤ (n i) (n i)}
    {D : ∀ i, Matrix ((X i).Tight (liftQ (x i))) (Fin (n i)) ℤ}
    {u : ∀ i, Vec ℤ (n i)} {p : Ω → ℤ}

theorem integralCode (hx : SP E (fun i ↦ .rats (x i)))
    (hz : SP E (fun i ↦ .integerVector (shift (x i)))) :
    SP E (fun i ↦ .bit (decide (IntegralPoint (liftQ (x i))))) := by
  have he := hx.len.all (R := fun i j ↦ x i j = (shift (x i) j : ℚ)) fun _ l hj ↦
    ((hx.pull l).entry hj).eqQ ((hz.pull l).entry hj)
  exact he.iff fun _ ↦ integral_iff.symm

theorem testCode (hx : SP E (fun i ↦ .rats (x i)))
    (hz : SP E (fun i ↦ .integerVector (shift (x i)))) (hb : SP E (fun i ↦ .mat (overQ (B i))))
    (hi : ∀ i, ¬ IntegralPoint (liftQ (x i))) (hd : ∀ i, (B i).det ≠ 0) :
    SP E (fun i ↦ .integerVector ((B i).adjugate (pick (fractional (hi i))))) := by
  have hj := hx.len.selectIndex (R := fun i j ↦ x i j ≠ (shift (x i) j : ℚ))
    (fun i ↦ fractional (hi i)) fun _ l hj ↦
      (((hx.pull l).entry hj).eqQ ((hz.pull l).entry hj)).neg
  exact (hb.adjugateZ hd).line hj

theorem shiftBinary {v : ∀ i, Fractions (n i)} (seed : Binary src (fun _ ↦ Seed.seed true))
    (hx : Binary src (fun i ↦ .fractions (v i))) :
    Binary src (fun i ↦ .integerVector (shift (v i).val)) :=
  Binary.integer seed hx fun _ silent h ↦ Translation.shiftCode silent h

end
end GroupOptimization.TrimodularIP.UnitBox.Chart
