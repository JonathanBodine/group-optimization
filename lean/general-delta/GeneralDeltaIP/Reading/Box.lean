import GeneralDeltaIP.Reading.Lift
import GeneralDeltaIP.Window.Bounds

/-!
# Maximization in the row window

Increments preserve the original objective up to translation, reversal
and multiplication by the positive absolute pivot determinant.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix GroupSFM GroupOptimization.GeneralDeltaIP.Lattice TrimodularIP.Short

variable {I : Instance} {Δ : ℕ} (F : Data I) (R : Labelling.{0} I.n) (Q : Window.Query I Δ)

theorem window (hQ : Q.Valid) : Bits.Window (F.box R Q) (width Q.lower Q.upper) :=
  ⟨fun _ ↦ rfl, fun i ↦ congrArg some (width_eq hQ.ordered i).symm⟩

theorem cost_shift (hF : F.Valid Δ) {x : Fin I.m → ℤ} {v : Fin I.n → ℤ}
    (hv : I.A *ᵥ v = Q.lower + x) :
    F.cost Q.f ⬝ᵥ Q.lower + F.cost Q.f ⬝ᵥ x = (F.B.det.natAbs : ℤ) * (Q.f ⬝ᵥ v) := by
  rw [← dotProduct_add, ← hv, cost, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    ← hF.product, IP.Lattice.numerator_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

theorem box_cost (x : Fin I.m → ℤ) :
    IP.evaluate (F.box R Q).problem.c x = -((F.cost Q.f ⬝ᵥ x : ℤ) : ℚ) := by
  change IP.evaluate (integers (-(F.cost Q.f))).val x = _
  rw [neg_val, eval_neg]

variable {R Q}

theorem box_feasible_iff (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid)
    (x : Fin I.m → ℤ) :
    (F.box R Q).problem.Feasible x ↔
      (Q.lower ≤ Q.lower + x ∧ Q.lower + x ≤ Q.upper) ∧
      ∃! v : Fin I.n → ℤ, I.A *ᵥ v = Q.lower + x := by
  have hw : IP.Within (F.box R Q).sys.lower (F.box R Q).sys.upper x ↔
      ∀ i : Fin I.m, 0 ≤ x i ∧ x i ≤ (width Q.lower Q.upper i : ℤ) :=
    Bits.window_iff (F.window R Q hQ) x
  simp only [width_eq hQ.ordered, le_sub_iff_add_le, add_comm (x _)] at hw
  rw [F.shifted_lift_iff hF hR, le_add_iff_nonneg_right]
  constructor
  · rintro ⟨⟨he, hb⟩, hg⟩
    exact ⟨⟨fun i ↦ (hw.mp hb i).1, fun i ↦ (hw.mp hb i).2⟩, he, hg⟩
  · rintro ⟨⟨hl, hu⟩, he, hg⟩
    exact ⟨⟨he, hw.mpr (fun i ↦ ⟨hl i, hu i⟩)⟩, hg⟩

theorem box_encode (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid)
    {v : Fin I.n → ℤ} (hv : Q.lower ≤ I.A *ᵥ v ∧ I.A *ᵥ v ≤ Q.upper) :
    (F.box R Q).problem.Feasible (I.A *ᵥ v - Q.lower) := by
  rw [F.box_feasible_iff hF hR hQ, add_sub_cancel]
  refine ⟨hv, v, rfl, fun w hw ↦ ?_⟩
  exact (F.decode_mulVec hF w).symm.trans ((congrArg F.decode hw).trans (F.decode_mulVec hF v))

theorem box_optimal (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid)
    {x : Fin I.m → ℤ} (hx : (F.box R Q).problem.Correct (.optimal x)) :
    Q.Best (some (F.decode (Q.lower + x))) := by
  obtain ⟨hb, v, hv, _⟩ := (F.box_feasible_iff hF hR hQ x).mp hx.1
  rw [← hv, F.decode_mulVec hF, Window.Query.Best]
  refine ⟨by rw [hv]; exact hb, fun w hw ↦ ?_⟩
  have hc := hx.2 _ (F.box_encode hF hR hQ hw)
  have hp : 0 < (F.B.det.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hF.nonsingular
  rw [F.box_cost, F.box_cost, neg_le_neg_iff, Int.cast_le,
    ← add_le_add_iff_left (F.cost Q.f ⬝ᵥ Q.lower), F.cost_shift Q hF (add_sub_cancel _ _).symm,
    F.cost_shift Q hF hv, mul_le_mul_iff_right₀ hp] at hc
  exact hc

end GroupOptimization.GeneralDeltaIP.Pivot.Data
