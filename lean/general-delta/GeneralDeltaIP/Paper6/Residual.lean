import GeneralDeltaIP.Paper6.Ray

/-! # At most n homogeneous updates in total

Use dimension of the subspace vanishing on all currently zero image
coordinates as potential. This permits choosing a new active block at
each step and stores only one numerator vector and one denominator. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP Finset GroupSFM.Machine GroupConstrainedIP Circuits
open scoped Classical

variable {m n Δ : ℕ} {A : Mat ℤ m n}

def face (A : Mat ℤ m n) (u : Vec ℤ n) : Submodule ℝ (Vec ℝ n) where
  carrier := {x | ∀ i, (A *ᵥ u) i = 0 → (realMat A *ᵥ x) i = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun {x y} hx hy i hi ↦ by simp [mulVec_add,hx _ hi,hy _ hi]
  smul_mem' := fun c x hx i hi ↦ by simp [mulVec_smul,hx _ hi]

theorem self_face (A : Mat ℤ m n) (u : Vec ℤ n) : realVec u ∈ face A u := by
  intro i hi
  rw [← realVec_mulVec,realVec_apply,hi,Int.cast_zero]

structure State (n : ℕ) where
  u : Vec ℤ n
  d : ℤ
  pos : 0 < d

variable (C : Covering A Δ) (x : State n)

def coeff := ratio (A *ᵥ x.u) (A *ᵥ chooseRay C x.u)

def next : State n :=
  ⟨shift A x.u (chooseRay C x.u),(coeff C x).2 * x.d,
    mul_pos (ratio_nonneg _ _).2 x.pos⟩

def residual : ℕ → State n
  | 0 => x
  | k+1 => next C (residual k)

theorem next_along : Along (A *ᵥ (next C x).u) (A *ᵥ x.u) := by
  simp only [next,shifted]
  exact preserve (chooseRay_ok C _).1.1

theorem residual_along (k : ℕ) : Along (A *ᵥ (residual C x k).u) (A *ᵥ x.u) := by
  induction k with
  | zero => exact ⟨fun _ h ↦ h,fun _ ↦ mul_self_nonneg _⟩
  | succ k ih => exact (next_along _ _).trans ih

theorem next_drop (h : A *ᵥ x.u ≠ 0) :
    Module.finrank ℝ (face A (next C x).u) < Module.finrank ℝ (face A x.u) := by
  refine lt_of_not_ge fun hle ↦ ?_
  have le : face A (next C x).u ≤ face A x.u := fun _ hv i hi ↦ hv i ((next_along C x).1 _ hi)
  have eq := Submodule.eq_of_le_of_finrank_le le hle
  obtain ⟨i,hi,e⟩ := lose ((chooseRay_ok C x.u).2.2 h)
  have z : (A *ᵥ (next C x).u) i = 0 := by simp only [next,shifted,e]
  have y := eq.ge (self_face A x.u) i z
  rw [← realVec_mulVec,realVec_apply,Int.cast_eq_zero] at y
  exact hi y

theorem residual_drop (k : ℕ) (h : A *ᵥ (residual C x k).u ≠ 0) :
    Module.finrank ℝ (face A (residual C x k).u) + k ≤ n := by
  induction k with
  | zero =>
    have le := (face A x.u).finrank_le
    change Module.finrank ℝ (face A x.u) ≤ n
    simpa [Module.finrank_pi] using le
  | succ k ih =>
    rw [residual] at h ⊢
    have nz : A *ᵥ (residual C x k).u ≠ 0 := by
      intro hz
      exact h (funext fun i ↦ (next_along C _).1 _ (congrFun hz i))
    have a := ih nz
    have b := next_drop C _ nz
    omega

theorem done : A *ᵥ (residual C x n).u = 0 := by
  by_contra h
  have a := residual_drop C x n h
  have b := next_drop C _ h
  omega

def vectors : Mat ℤ n n := Matrix.of fun j ↦ chooseRay C (residual C x j.val).u

def pair (k : ℕ) : ℤ × ℤ :=
  ((coeff C (residual C x k)).1, (residual C x (k+1)).d)

theorem pairSigns (k : ℕ) : 0 ≤ (pair C x k).1 ∧ 0 < (pair C x k).2 :=
  ⟨(ratio_nonneg _ _).1,(residual C x _).pos⟩

def scale (k : ℕ) : ℝ := ((pair C x k).1 : ℝ) / ((pair C x k).2 : ℝ)

def value (A : Mat ℤ m n) (x : State n) : Vec ℝ m :=
  (x.d : ℝ)⁻¹ • realVec (A *ᵥ x.u)

theorem subtract (k : ℕ) :
    scale C x k • realVec (A *ᵥ chooseRay C (residual C x k).u) =
      value A (residual C x k) - value A (residual C x (k+1)) := by
  let y := residual C x k
  have t : ((coeff C y).2 : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < (coeff C y).2 from (ratio_nonneg _ _).2).ne'
  have p : (y.d : ℝ) ≠ 0 := by exact_mod_cast y.pos.ne'
  have eq : A *ᵥ (next C y).u =
      (coeff C y).2 • (A *ᵥ y.u) - (coeff C y).1 • (A *ᵥ chooseRay C y.u) :=
    shifted _ _ _
  ext i
  simp only [scale,pair,residual,value,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,realVec_apply]
  change ((coeff C y).1 : ℝ) / ((next C y).d : ℝ) * ((A *ᵥ chooseRay C y.u) i : ℝ) = _
  rw [show residual C x k = y from rfl,eq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,Int.cast_mul,
    show (next C y).d = (coeff C y).2 * y.d from rfl]
  field_simp
  ring

theorem expansion : ∑ j : Fin n, scale C x j.val • realVec (A *ᵥ vectors C x j) = value A x := by
  change ∑ j : Fin n, scale C x j.val •
    realVec (A *ᵥ chooseRay C (residual C x j.val).u) = _
  simp_rw [subtract]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ value A (residual C x i) -
    value A (residual C x (i+1))),sum_range_sub']
  simp [residual, value,done]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
