import TrimodularIP.Positive.Physical

/-!
# The tangent matrix, retaining all row labels

Pad the tight-basis chart by zero rows at the loose indices. Thus a
single index type represents every tangent space of the original slab.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

namespace Pad

variable {X : UnitBox τ n} {x : Fin n → ℝ} {A : Matrix (X.Tight x) (Fin n) ℤ}

def matrix {X : UnitBox τ n} {x : Fin n → ℝ} (A : Matrix (X.Tight x) (Fin n) ℤ) :
    Matrix τ (Fin n) ℤ := of fun i j ↦
  if hi : X.slack x i = 0 ∨ X.slack x i = 1 then A ⟨i,hi⟩ j else 0

theorem tight (i : X.Tight x) (A : Matrix (X.Tight x) (Fin n) ℤ) :
    matrix A i.val = A i := by
  ext j
  simp [matrix,i.property]

theorem same (i : X.Tight x) (A : Matrix (X.Tight x) (Fin n) ℤ) (y) :
    (realMat (matrix A) *ᵥ y) i.val = (realMat A *ᵥ y) i := by
  change realVec (matrix A i.val) ⬝ᵥ y = _
  rw [tight i]
  rfl

theorem zero {i : τ} (hi : ¬(X.slack x i = 0 ∨ X.slack x i = 1))
    (A : Matrix (X.Tight x) (Fin n) ℤ) : matrix A i = 0 := by
  ext j
  simp [matrix,hi]

theorem identity (ha : HasIdentityRows A) : HasIdentityRows (matrix A) := by
  intro j
  obtain ⟨i,hi⟩ := ha j
  exact ⟨i.val,fun y ↦ (same i A y).trans (hi y)⟩

theorem tu (ha : A.IsTotallyUnimodular) : (matrix A).IsTotallyUnimodular := by
  intro k I J hi hj
  by_cases ht : ∀ l, X.slack x (I l) = 0 ∨ X.slack x (I l) = 1
  · let I' : Fin k → X.Tight x := fun l ↦ ⟨I l,ht l⟩
    have hi' : Injective I' := fun _ _ h ↦ hi (congrArg Subtype.val h)
    have he : (matrix A).submatrix I J = A.submatrix I' J := by
      ext l m
      exact congrFun (tight (I' l) A) (J m)
    rw [he]
    exact ha k I' J hi' hj
  push Not at ht
  obtain ⟨l,hl,hu⟩ := ht
  have hz := zero (not_or.mpr ⟨hl,hu⟩) A
  rw [det_eq_zero_of_row_eq_zero (A := (matrix A).submatrix I J) l (fun j ↦ congrFun hz (J j))]
  exact ⟨0,rfl⟩



theorem bound {X : UnitBox τ n} {x : Fin n → ℝ} {A : Matrix (X.Tight x) (Fin n) ℤ}
    {d : ℝ} (hd : 0 ≤ d) (h : FullMinorBound (stacked A F) d) :
    FullMinorBound (stacked (matrix A) F) d := by
  intro I
  by_cases ht : ∀ i, ∃ j, stacked (matrix A) F (I i) = stacked A F j
  · choose J hJ using ht
    have he : (stacked (matrix A) F).submatrix I id = (stacked A F).submatrix J id := by
      ext i j
      exact congrFun (hJ i) j
    rw [he]
    exact h J
  push Not at ht
  obtain ⟨l,hl⟩ := ht
  have hz : stacked (matrix A) F (I l) = 0 := by
    generalize I l = i at hl ⊢
    rcases i with i|i
    · by_cases hi : X.slack x i = 0 ∨ X.slack x i = 1
      · apply False.elim
        apply hl (.inl ⟨i,hi⟩)
        exact congrArg realVec (tight (X := X) (x := x) ⟨i,hi⟩ A)
      change realVec (matrix A i) = 0
      rw [zero hi A]
      simp
    exact (hl (.inr i) rfl).elim
  rw [det_eq_zero_of_row_eq_zero (A := (stacked (matrix A) F).submatrix I id) l (fun j ↦ congrFun hz j),abs_zero]
  exact hd

end Pad

namespace Physical

variable {X : UnitBox (ι ⊕ κ) n} {B A : Matrix (Fin n) (Fin n) ℤ}
  {r u : Fin n → ℤ} {x : Fin n → ℝ} {p : ℤ}
  {M : Matrix (X.Tight x) (Fin n) ℤ}
  (g : Physical D F γ X B r) (he : realVec r + realMat B *ᵥ x = v)
  (hf : X.Frame x A M u p)
include g he hf

/-- Composition of the original tangent readings with the physical
coordinate map equals the padded chart of the active basis. -/
theorem transport (y : Fin n → ℝ) :
    T D F v (realMat B *ᵥ y) = realMat (Pad.matrix M) *ᵥ (realMat A *ᵥ y) := by
  ext i
  have hs : read D F v i = X.slack x i := by rw [g.slack,he]
  rw [T_eval,hs,mulVec_mulVec,← g.slopes]
  by_cases hi : X.slack x i = 0 ∨ X.slack x i = 1
  · let k : X.Tight x := ⟨i,hi⟩
    rw [Pad.same k,hf.positions,mulVec_mulVec,Matrix.mul_assoc,
      nonsing_inv_mul _ (det_isUnit hf.nonsing),Matrix.mul_one]
    change _ = realVec (X.tightMatrix x k) ⬝ᵥ y
    rcases hi with hi|hi
    · have hrow : X.tightMatrix x k = X.Q i := by
        ext j; simp [UnitBox.tightMatrix,k,hi]
      rw [hrow,hi,show inward 0 = 1 by simp [inward],one_mul]
      rfl
    · have hrow : realVec (X.tightMatrix x k) = -realVec (X.Q i) := by
        ext j; simp [UnitBox.tightMatrix,k,hi]
      rw [hrow,hi,show inward 1 = -1 by norm_num [inward],neg_dotProduct,neg_one_mul]
      rfl
  · change _ = realVec (Pad.matrix M i) ⬝ᵥ (realMat A *ᵥ y)
    rw [Pad.zero hi M]
    have hi' := not_or.mp hi
    simp [inward,hi'.1,hi'.2]

end Physical
end GroupOptimization.TrimodularIP.Positive
