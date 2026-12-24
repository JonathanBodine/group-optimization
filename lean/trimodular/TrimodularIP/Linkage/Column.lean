import TrimodularIP.Linkage.Joint

/-! # Normalized support-minimal columns and their bounds -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

/-- The zero positions of x together with a pivot p separate vectors. -/
def Pivot (D : Matrix ι (Fin n) ℤ) (x : Fin n → ℝ) (p : ι) :=
  position D p x = 1 ∧
    ∀ y, (∀ i, position D i x = 0 → position D i y = 0) → position D p y = 0 → y = 0

def Bounded (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (x : Fin n → ℝ) :=
  ∀ i, |(stacked D F *ᵥ x) i| ≤ 1

omit [Fintype ι] in
theorem Pivot.joint (h : Pivot D x i) : Joint D (fun _ : Unit ↦ x) := by
  refine ⟨fun _ ↦ i,fun j k ↦ ?_,fun y hz hp ↦ h.2 y (fun i hi ↦ hz i fun _ ↦ hi) (hp ())⟩
  simp [h.1]

theorem Pivot.integral (h : MassRows D F γ) (hp : Pivot D x i) :
    ∃ r : Fin n → ℤ, realVec r = x := by
  obtain ⟨f,j,_,he⟩ := hp.joint.inverse h
  exact ⟨((D.submatrix f id)⁻¹).col (j ()), (he ()).symm⟩

theorem Pivot.bound (h : MassRows D F γ) (hp : Pivot D x i) : Bounded D F x := by
  intro a
  have hm := hp.joint.minor h (fun _ : Fin 1 ↦ a) (fun _ ↦ ())
  rw [Matrix.det_fin_one] at hm
  exact hm

omit [Fintype ι] in
theorem Bounded.neg (hb : Bounded D F x) : Bounded D F (-x) := by
  intro j
  rw [mulVec_neg,Pi.neg_apply,abs_neg]
  exact hb j

omit [Fintype ι] in
theorem Bounded.pos (hb : Bounded D F x) (i : ι) :
    |position D i x| ≤ 1 := hb (.inl i)

omit [Fintype ι] in
theorem Bounded.hit (hb : Bounded D F x) (j : κ) :
    |centered F j x| ≤ 1 := by
  change |-(F *ᵥ x) j| ≤ 1
  rw [abs_neg]
  exact hb (.inr j)

omit [Fintype ι] in
theorem Pivot.eq (hp : Pivot D x i) (hy : ∀ k, position D k x = 0 → position D k y = 0) :
    y = position D i y • x := by
  apply sub_eq_zero.mp
  apply hp.2
  · intro k hk
    simp [hy k hk,hk]
  simp [hp.1]

end GroupOptimization.TrimodularIP.Linkage
