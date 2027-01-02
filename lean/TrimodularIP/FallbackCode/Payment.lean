import TrimodularIP.FallbackCode.Padded

/-! # Price inequalities for the expensive branch of the inner probe -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

variable {m n K : ℕ} {X : UnitBox (Fin m) n} {v u : Point n} {B : Mat ℤ n n}
    {D : Matrix (X.Tight v) (Fin n) ℤ} {H z r : Vec ℤ n} {p : ℤ}
    {x c : Fractions m} {a : Vec ℤ m}
variable {T : ℕ}

theorem payment (h : X.Coordinates v B D z 3)
    (expensive : ∀ y, ¬CheapBinary (Pad.matrix D) H (liftQ c.val) y)
    (r : Vec ℤ n) (hr : PositionRay D r) (hc : ¬ (3 : ℤ) ∣ H ⬝ᵥ r) :
    1 ≤ (liftQ (double c).val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r) := by
  rw [← tight_real,double_val]
  exact cover_of_not_cheap (Pad.tu h.tu) expensive r ((padded_ray h.identity).mpr hr) hc

theorem budget
    (hx : liftQ x.val = realMat (Pad.matrix D) *ᵥ coordinatesOf B v u)
    (hc : liftQ c.val ⬝ᵥ liftQ x.val ≤ (T : ℝ)) :
    1170 * ((liftQ (double c).val ∘ Subtype.val) ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u)) ≤
      ((2340 * T : ℕ) : ℝ) := by
  rw [← SupportCode.padded_eval,← hx,double_val,smul_dotProduct,smul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat]
  linarith

theorem nonneg (hc : 0 ≤ liftQ c.val) :
    0 ≤ liftQ (double c).val ∘ (Subtype.val : X.Tight v → Fin m) := by
  rw [double_val]
  exact fun i ↦ mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hc i.val)

/-- A single family indexes every price transcript reaching the expensive branch. -/
structure Index {Ω : Type} (G : Ω → PriceJob) where
  i : Ω
  c : Fractions (G i).m
  allowed : (G i).allowed c
  expensive : (G i).expensive c

end GroupOptimization.TrimodularIP.FallbackCode
