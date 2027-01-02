import TrimodularIP.Linkage.Frame

/-! # Positive bases on a deletion fiber

Genericity avoids annihilating any nonzero subspace obtained by fixing
position rows. In particular an independent nonnegative price support
on such a subspace is already a basis. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {Z A B : Set ι} {w : B → Fin n → ℝ}

def Fixed (D : Matrix ι (Fin n) ℤ) (Z : Set ι) (x : Fin n → ℝ) : Prop :=
  ∀ i ∈ Z, position D i x = 0

def Generic (D : Matrix ι (Fin n) ℤ) (c : Form n) :=
  ∀ Z, (∀ y, Fixed D Z y → c y = 0) → ∀ y, Fixed D Z y → y = 0

def vanishing (D : Matrix ι (Fin n) ℤ) (Z : Set ι) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | Fixed D Z x}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := fun hx hy i hi ↦ by rw [map_add,hx i hi,hy i hi,zero_add]
  smul_mem' := fun t _ hx i hi ↦ by rw [map_smul,hx i hi,smul_zero]

structure PositiveBasis (D : Matrix ι (Fin n) ℤ) (c : Form n)
    (Z B : Set ι) (w : B → Fin n → ℝ) : Prop where
  fixed : ∀ k, Fixed D Z (w k)
  unit : UnitRead D Subtype.val w
  positive : ∀ k, 0 < c (w k)
  sep : ∀ y, Fixed D Z y → Fixed D B y → y = 0

theorem positiveBasis (hg : Generic D c) (Z A : Set ι)
    (h : ∀ y, Fixed D Z y → (∀ i ∈ A, 0 ≤ position D i y) → 0 ≤ c y) :
    ∃ (B : Set ι) (_ : B ⊆ A) (w : B → Fin n → ℝ), PositiveBasis D c Z B w := by
  let V := vanishing D Z
  let R : V →ₗ[ℝ] (A → ℝ) := LinearMap.pi fun i ↦ (position D i.val).comp V.subtype
  let f : V →ₗ[ℝ] ℝ := c.comp V.subtype
  obtain ⟨_,a,_,ha,he,_,_⟩ := finiteLPDuality R 0 f ⟨0,by simp⟩ ⟨0,fun y hy ↦ by
    have hx := h (-y.val) ((V.neg_mem y.property) : -y.val ∈ V) fun i hi ↦ by
      rw [map_neg]
      exact neg_nonneg.mpr (hy ⟨i,hi⟩)
    rw [map_neg,neg_nonneg] at hx
    exact hx⟩
  obtain ⟨r,hr,he',_,hi⟩ := reduceSupport (LinearMap.range R) a 0 le_rfl
  have ev (y : V) : r ⬝ᵥ R y = c y.val := (he' (R y) ⟨y,rfl⟩).trans (he y)
  let B := Subtype.val '' (support r)
  have sub : B ⊆ A := by rintro _ ⟨i,_,rfl⟩; exact i.property
  have sep (y) (hz : Fixed D Z y) (hb : Fixed D B y) : y = 0 := by
    refine hg (Z ∪ B) (fun v hv ↦ ?_) y fun i hi ↦ hi.elim (hz i) (hb i)
    let u : V := ⟨v,fun i hi ↦ hv i (.inl hi)⟩
    change c u.val = _
    rw [← ev u,dotProduct]
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases hi : r i = 0
    · rw [hi,zero_mul]
    rw [show R u i = 0 from hv i.val (.inr ⟨i,hi,rfl⟩),mul_zero]
  have ex (k : B) : ∃ y : V, 0 < c y.val ∧
      ∀ l : B, position D l.val y.val = if l = k then 1 else 0 := by
    obtain ⟨i,hi',hk⟩ := k.property
    obtain ⟨_,⟨v,rfl⟩,hin,hoff⟩ := hi.isolate hi'
    let y : V := (R v i)⁻¹ • v
    have diag : R y i = 1 := by simp [y,hin]
    have off (j : A) (hj : j ∈ support r) (hne : j ≠ i) : R y j = 0 := by
      simp [y,hoff j hj hne]
    refine ⟨y,?_,fun l ↦ ?_⟩
    · rw [← ev y,dotProduct,sum_eq_single i,diag,mul_one]
      · exact pos_of_mul_pos_right (hr.strict hi') (ha i)
      · intro j _ hj
        by_cases hj' : r j = 0
        · rw [hj',zero_mul]
        rw [off j hj' hj,mul_zero]
      · simp
    obtain ⟨j,hj,hl⟩ := l.property
    by_cases hlk : l = k
    · rw [ite_eq_left hlk,hlk,← hk]
      exact diag
    rw [ite_eq_right hlk,← hl]
    exact off j hj (fun h ↦ hlk (Subtype.ext (hl.symm.trans (h ▸ hk))))
  choose y hy hp using ex
  exact ⟨B,sub,fun i ↦ (y i).val,fun i ↦ (y i).property,fun j k ↦ by rw [hp]; by_cases h : j = k <;> simp [h],hy,sep⟩

end GroupOptimization.TrimodularIP.Linkage
