import GeneralDeltaIP.AstraPricing.Minimum
import GeneralDeltaIP.AstraPricing.Radix

/-! # Restricting the support inequalities to points of eligible levels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace Job

variable {k : ℕ} {J : Job k} {X : J.Family} {m : ℕ} {A : Quote k} {x : J.Point}
variable {xs : List J.Point}

def rows (J : Job k) (m : ℕ) (xs : List J.Point) : FM.System xs.length k :=
  fun i ↦ if J.eligible m (xs.get i) then ⟨J.residual (xs.get i),1,J.profit (xs.get i),by decide⟩
    else ⟨0,1,0,by decide⟩

def policy (J : Job k) : J.Rule := fun m xs ↦
  let H := FM.solve k (J.rows m xs)
  ⟨H.w,H.z,H.d,H.pos⟩

def restricted (J : Job k) (m : ℕ) (xs : List J.Point) (z : ℚ) (w : Vec ℚ k) :=
  0 ≤ z ∧ ∀ x ∈ xs, J.eligible m x → (J.profit x : ℚ) ≤ z + intVec ℚ (J.residual x) ⬝ᵥ w

theorem bind {z : ℚ} {w : Vec ℚ k} :
    FM.Fit (J.rows m xs) z w ↔ J.restricted m xs z w := by
  constructor
  · rintro ⟨h,t⟩
    refine ⟨h,fun x hx hx' ↦ ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    have e := t i
    simp only [rows,ite_eq_left hx',FM.Plane.eval,Int.cast_one,one_mul] at e
    linarith
  rintro ⟨h,t⟩
  refine ⟨h,fun i ↦ ?_⟩
  by_cases u : J.eligible m (xs.get i)
  · simp only [rows,ite_eq_left u,FM.Plane.eval,Int.cast_one,one_mul]
    linarith [t _ (List.get_mem xs i) u]
  rw [rows,ite_eq_right u]
  simpa [FM.Plane.eval,intVec,dotProduct] using h

theorem minimum (J : Job k) (m : ℕ) (xs : List J.Point) :
    J.restricted m xs (J.policy m xs).value (J.policy m xs).vec ∧
    ∀ z w, J.restricted m xs z w → (J.policy m xs).value ≤ z :=
  ⟨bind.mp (FM.correct _).1,fun z w h ↦ (FM.correct (J.rows m xs)).2 z w (bind.mpr h)⟩

theorem good_iff :
    ¬J.bad A x ↔ (J.profit x : ℚ) ≤ A.value + intVec ℚ (J.residual x) ⬝ᵥ A.vec := by
  have dp : (0:ℚ) < A.d := by exact_mod_cast A.pos
  have h : (intVec ℚ (J.residual x) ⬝ᵥ A.vec) =
      ((J.residual x ⬝ᵥ A.w : ℤ) : ℚ) / A.d := by
    simp [intVec,Quote.vec,dotProduct,Finset.sum_div,mul_div_assoc]
  rw [h,Quote.value,← add_div,le_div_iff₀ dp,bad,not_lt]
  norm_cast

theorem prices (J : Job k) (A : Quote k) (x : J.Point) :
    J.ask A ⬝ᵥ x = J.profit x * A.d - J.residual x ⬝ᵥ A.w -
      (J.offset * A.d + J.t ⬝ᵥ A.w) := by
  rw [ask,sub_dotProduct,smul_dotProduct,smul_eq_mul,mulVec_transpose,← dotProduct_mulVec,
    affine,residual,sub_dotProduct,dotProduct_comm A.w]
  ring

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
