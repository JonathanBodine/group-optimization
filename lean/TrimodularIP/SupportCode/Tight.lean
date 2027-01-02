import TrimodularIP.SupportCode.Minimal
import TrimodularIP.Positive.Padded

/-! # Comparing costs and forms across the tight row embedding -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical

open TrimodularIP.Positive Sites
variable {m n K : ℕ} {X : UnitBox (Fin m) n} {v u : Vec ℝ n} {B : Mat ℤ n n}
  {D : Matrix (X.Tight v) (Fin n) ℤ} {p : ℤ} {w H : Vec ℤ n}
  {r : Vec ℤ m} {x : Vec ℚ m} {a : Vec ℝ m} {b : X.Tight v → ℤ}

def pad (a : X.Tight v → ℝ) : Vec ℝ m := fun i ↦
  if h : X.slack v i = 0 ∨ X.slack v i = 1 then a ⟨i,h⟩ else 0

theorem pad_at (a : X.Tight v → ℝ) (i : X.Tight v) : pad a i.val = a i := by
  simp [pad,i.property]

theorem padded_eval (D : Matrix (X.Tight v) (Fin n) ℤ) (a : Vec ℝ m) (z : Vec ℝ n) :
    a ⬝ᵥ (realMat (Pad.matrix D) *ᵥ z) = (a ∘ (Subtype.val : X.Tight v → Fin m)) ⬝ᵥ
      (realMat D *ᵥ z) := by
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ X.slack v i = 0 ∨ X.slack v i = 1)]
  refine Eq.trans (congrArg₂ (·+·) ?_ (sum_eq_zero fun i _ ↦ ?_)) (add_zero _)
  · exact sum_congr rfl fun i _ ↦ by rw [Pad.same]; rfl
  change a i.val * (realVec ((Pad.matrix D) i.val) ⬝ᵥ z) = 0
  rw [Pad.zero i.property]
  simp

theorem pad_eval (D : Matrix (X.Tight v) (Fin n) ℤ) (a : X.Tight v → ℝ) (z : Vec ℝ n) :
    pad a ⬝ᵥ (realMat (Pad.matrix D) *ᵥ z) = a ⬝ᵥ (realMat D *ᵥ z) := by
  rw [padded_eval,show (pad a ∘ Subtype.val : X.Tight v → ℝ) = a by ext; apply pad_at]

theorem pad_cost (a : X.Tight v → ℝ) (y : Vec ℝ m) :
    cost (pad a) y = cost a (y ∘ Subtype.val) := by
  rw [cost,← Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ X.slack v i = 0 ∨ X.slack v i = 1)]
  refine Eq.trans (congrArg₂ (·+·) ?_ (sum_eq_zero fun i _ ↦ ?_)) (add_zero _)
  · exact sum_congr rfl fun i _ ↦ by rw [pad_at]; rfl
  simp [pad,i.property]

theorem restrict_cost (a : Vec ℝ m) {y : Vec ℝ m} (hy : 0 ≤ y) :
    cost (a ∘ (Subtype.val : X.Tight v → Fin m)) (y ∘ Subtype.val) ≤ cost a y := by
  unfold cost
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ X.slack v i = 0 ∨ X.slack v i = 1)]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hy _))

theorem pad_support (b : X.Tight v → ℤ) :
    support (pad (realVec b)) ⊆ (selected b : Set (Fin m)) := by
  intro i hi
  by_cases he : X.slack v i = 0 ∨ X.slack v i = 1

  · rw [selected_indices]
    exact ⟨⟨⟨i,he⟩,by simpa [pad,he,mem_support] using hi⟩,rfl⟩
  exact (hi (by simp [pad,he])).elim

end GroupOptimization.TrimodularIP.UnitBox.SupportCode
