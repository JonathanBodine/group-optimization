import TrimodularIP.Reduction.Lineality
import TrimodularIP.Reduction.Preprocess

/-!
# Undoing the objective clearing and unimodular substitution
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates
open scoped Classical

variable {m n : ℕ}

/-- The intermediate challenge asks for minimization. Reverse the sign
when passing to the unit-box maximizer. -/
def transformed (U : Mat ℤ n n) (c : Fractions n) : Vec ℤ n := -(clearVec c ᵥ* U)

theorem transformed_cost (U : Mat ℤ n n) (c : Fractions n) (x : Vec ℤ n) :
    ((transformed U c ⬝ᵥ x : ℤ) : ℚ) = -(factor c : ℚ) * evaluate c.val (U *ᵥ x) := by
  rw [transformed,neg_dotProduct,← dotProduct_mulVec,Int.cast_neg,neg_mul,
    evaluate_eq_dot,← smul_eq_mul,← smul_dotProduct,← cleared]
  simp [intVec,dotProduct]

theorem transformed_order (U : Mat ℤ n n) (c : Fractions n) (x y : Vec ℤ n) :
    transformed U c ⬝ᵥ y ≤ transformed U c ⬝ᵥ x ↔
    evaluate c.val (U *ᵥ x) ≤ evaluate c.val (U *ᵥ y) := by
  rw [← Int.cast_le (R := ℚ),transformed_cost,transformed_cost,neg_mul,neg_mul,
    neg_le_neg_iff,mul_le_mul_iff_right₀ (posQ c)]

theorem transformed_ray {U : Mat ℤ n n} {c : Fractions n} {d : Vec ℤ n}
    (h : 0 < transformed U c ⬝ᵥ d) : evaluate c.val (U *ᵥ d) < 0 := by
  have ha : 0 < ((transformed U c ⬝ᵥ d : ℤ):ℚ) := by exact_mod_cast h
  rw [transformed_cost,neg_mul,neg_pos] at ha
  exact neg_of_mul_neg_right ha (posQ c).le

def decode (U : Mat ℤ n n) (s : Vec ℤ n) (d : Option (Vec ℤ n)) {r : ℕ} :
    Option (Vec ℤ (n+r)) → Answer n
  | none => .infeasible
  | some z =>
    let x := U *ᵥ (s + Strip.restrict z)
    match d with
    | none => .optimal x
    | some a => .unbounded x (U *ᵥ a)

variable {I : TrimodularIP.Instance} {U : Mat ℤ I.n I.n}

theorem back {U : Mat ℤ n n} (hu : IsUnit U.det) (x : Vec ℤ n) :
    U *ᵥ (U⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]

theorem lift_empty (hu : IsUnit U.det) (h : ∀ x, ¬ (I.A * U) *ᵥ x ≤ I.b) :
    I.MinCorrect .infeasible := by
  intro x hx
  apply h (U⁻¹ *ᵥ x)
  rw [← mulVec_mulVec,back hu]
  exact hx

theorem lift_optimum (hu : IsUnit U.det) {q}
    (h : Maximizer (I.A * U) I.b (transformed U I.c) q) :
    I.MinCorrect (.optimal (U *ᵥ q)) := by
  refine ⟨by simpa only [mulVec_mulVec] using h.1,fun y hy ↦ ?_⟩
  have hf : (I.A * U) *ᵥ (U⁻¹ *ᵥ y) ≤ I.b := by
    rw [← mulVec_mulVec,back hu]
    exact hy
  have hq := (transformed_order U I.c q _).mp (h.2 _ hf)
  rwa [back hu] at hq

theorem lift_unbounded {q d} (h : (I.A * U) *ᵥ q ≤ I.b) (hd : (I.A * U) *ᵥ d ≤ 0)
    (hw : 0 < transformed U I.c ⬝ᵥ d) :
    I.MinCorrect (.unbounded (U *ᵥ q) (U *ᵥ d)) := by
  refine ⟨?_,?_,transformed_ray hw⟩
  · simpa only [mulVec_mulVec] using h
  · simpa only [mulVec_mulVec] using hd

end GroupOptimization.TrimodularIP.Short
