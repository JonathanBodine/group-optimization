import GeneralDeltaIP.Lattice.Table

/-!
# A bounded equation-and-group instance

The word `z = ℓ + x` is represented by nonnegative integer coordinates
`x ≤ u - ℓ`. Multiplication by the signed adjugate gives integer costs
scaled by the positive content. The Paper II convention minimizes the
negative of these costs. Zero widths and inconsistent boxes are allowed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice.Factorization

open Matrix GroupSFM TrimodularIP.Short

variable {k m n : ℕ} {C : Matrix (Fin m) (Fin n) ℤ}
  (F : Factorization C) (H : Matrix (Fin k) (Fin m) ℤ) (R : Labelling.{0} n)
  (ℓ u : Fin m → ℤ) (f : Fin n → ℤ)

/-- The integral coefficients `g fᵀ J⁻¹ L`. -/
def cost (f : Fin n → ℤ) : Fin m → ℤ := f ᵥ* (IP.Lattice.numerator F.J * F.L)

theorem cost_mulVec (v : Fin n → ℤ) :
    F.cost f ⬝ᵥ (C *ᵥ v) = (Cap.content Cᵀ : ℤ) * (f ⬝ᵥ v) := by
  rw [cost, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← F.recoverBasis,
    IP.Lattice.numerator_mul, F.det_eq_content, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]

theorem cost_shift {x : Fin m → ℤ} {v : Fin n → ℤ} (hv : C *ᵥ v = ℓ + x) :
    F.cost f ⬝ᵥ ℓ + F.cost f ⬝ᵥ x = (Cap.content Cᵀ : ℤ) * (f ⬝ᵥ v) := by
  rw [← dotProduct_add, ← hv, F.cost_mulVec]

/-- A Paper II input on the original row labels, with all lower bounds zero. -/
def box : Center.Data where
  p := k
  n := m
  L := F.shifted R ℓ
  sys := ⟨H, -(H *ᵥ ℓ), fun _ ↦ some 0, fun i ↦ some (u i - ℓ i)⟩
  c := integers (-(F.cost f))

theorem box_cost (x : Fin m → ℤ) :
    IP.evaluate (F.box H R ℓ u f).problem.c x = -((F.cost f ⬝ᵥ x : ℤ) : ℚ) := by
  change IP.evaluate (integers (-(F.cost f))).val x = _
  rw [neg_val, eval_neg]

theorem box_le_iff {x y : Fin m → ℤ} {v w : Fin n → ℤ}
    (hv : C *ᵥ v = ℓ + x) (hw : C *ᵥ w = ℓ + y) :
    IP.evaluate (F.box H R ℓ u f).problem.c x ≤ IP.evaluate (F.box H R ℓ u f).problem.c y ↔
      f ⬝ᵥ w ≤ f ⬝ᵥ v := by
  have hp : 0 < (Cap.content Cᵀ : ℤ) := by
    rw [← F.det_eq_content]
    exact_mod_cast Int.natAbs_pos.mpr F.nonsingular
  rw [F.box_cost, F.box_cost, neg_le_neg_iff, Int.cast_le,
    ← add_le_add_iff_left (F.cost f ⬝ᵥ ℓ), F.cost_shift ℓ f hw, F.cost_shift ℓ f hv,
    mul_le_mul_iff_right₀ hp]

theorem box_not_unbounded (x d : Fin m → ℤ) :
    ¬ (F.box H R ℓ u f).problem.Correct (.unbounded x d) := by
  rintro ⟨_, ⟨⟨_, hl, hu⟩, _⟩, hd⟩
  have hz : d = 0 := funext fun i ↦ le_antisymm (hu i _ rfl) (hl i _ rfl)
  rw [hz] at hd
  rw [F.box_cost, dotProduct_zero, Int.cast_zero, neg_zero] at hd
  exact (lt_irrefl _ hd)

variable {H R}

theorem box_feasible_iff (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    (x : Fin m → ℤ) :
    (F.box H R ℓ u f).problem.Feasible x ↔
      0 ≤ x ∧ x ≤ u - ℓ ∧ ∃! v : Fin n → ℤ, C *ᵥ v = ℓ + x := by
  rw [F.shifted_lift_iff hR hH]
  constructor
  · rintro ⟨⟨h, hl, hu⟩, hg⟩
    exact ⟨fun i ↦ hl i _ rfl, fun i ↦ hu i _ rfl, h, hg⟩
  · rintro ⟨hl, hu, h, hg⟩
    refine ⟨⟨h, ?_, ?_⟩, hg⟩
    · intro i b hb
      rw [← Option.some.inj hb]
      exact hl i
    · intro i b hb
      rw [← Option.some.inj hb]
      exact hu i

theorem box_encode (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    {v : Fin n → ℤ} (hv : ℓ ≤ C *ᵥ v ∧ C *ᵥ v ≤ u) :
    (F.box H R ℓ u f).problem.Feasible (C *ᵥ v - ℓ) := by
  rw [F.box_feasible_iff ℓ u f hR hH, add_sub_cancel]
  refine ⟨sub_nonneg.mpr hv.1, sub_le_sub hv.2 (le_refl ℓ), v, rfl, ?_⟩
  intro w hw
  exact (F.decode_mulVec w).symm.trans ((congrArg F.decode hw).trans (F.decode_mulVec v))

theorem box_decode (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    {x : Fin m → ℤ} (hx : (F.box H R ℓ u f).problem.Feasible x) :
    C *ᵥ F.decode (ℓ + x) = ℓ + x ∧ ℓ ≤ ℓ + x ∧ ℓ + x ≤ u := by
  obtain ⟨hl, hu, v, hv, _⟩ := (F.box_feasible_iff ℓ u f hR hH x).mp hx
  refine ⟨?_, le_add_of_nonneg_right hl, ?_⟩
  · rw [← hv, F.decode_mulVec]
  · rw [add_comm]
    exact le_sub_iff_add_le.mp hu

theorem box_infeasible_iff (hR : IsTable F.J R) (hH : Cap.Presents H (equations C)) :
    (F.box H R ℓ u f).problem.Correct .infeasible ↔
      ∀ v : Fin n → ℤ, ¬ (ℓ ≤ C *ᵥ v ∧ C *ᵥ v ≤ u) := by
  constructor
  · exact fun h _ hv ↦ h _ (F.box_encode ℓ u f hR hH hv)
  · intro h (x : Fin m → ℤ) hx
    obtain ⟨he, hb⟩ := F.box_decode ℓ u f hR hH hx
    exact h (F.decode (ℓ + x)) (by rw [he]; exact hb)

/-- Decoding an optimizer preserves the original maximization objective. -/
theorem box_optimal (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    {x : Fin m → ℤ} (hx : (F.box H R ℓ u f).problem.Correct (.optimal x)) :
    let v := F.decode (ℓ + x)
    (ℓ ≤ C *ᵥ v ∧ C *ᵥ v ≤ u) ∧
      ∀ w : Fin n → ℤ, ℓ ≤ C *ᵥ w ∧ C *ᵥ w ≤ u → f ⬝ᵥ w ≤ f ⬝ᵥ v := by
  obtain ⟨he, hb⟩ := F.box_decode ℓ u f hR hH hx.1
  refine ⟨by rw [he]; exact hb, fun w hw ↦ ?_⟩
  exact (F.box_le_iff H R ℓ u f he (show C *ᵥ w = ℓ + (C *ᵥ w - ℓ) by
    rw [add_sub_cancel])).mp (hx.2 _ (F.box_encode ℓ u f hR hH hw))

end GroupOptimization.GeneralDeltaIP.Lattice.Factorization
