import TrimodularIP.Toolkit.Box

/-! # Recovering an integral optimum from a certified LP reply -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}

def InBox (A : Mat ℤ m n) (a b : Vec ℤ m) (l u z : Vec ℤ n) :=
  l ≤ z ∧ z ≤ u ∧ a ≤ A *ᵥ z ∧ A *ᵥ z ≤ b

def BestBox (A : Mat ℤ m n) (a b : Vec ℤ m) (l u c z : Vec ℤ n) :=
  InBox A a b l u z ∧ ∀ y, InBox A a b l u y → c ⬝ᵥ y ≤ c ⬝ᵥ z

theorem box_int_iff :
    intVec ℚ z ∈ boundedActivities A a b l u ↔ InBox A a b l u z := by
  change intVec ℚ l ≤ intVec ℚ z ∧ intVec ℚ z ≤ intVec ℚ u ∧
    intVec ℚ a ≤ overQ A *ᵥ intVec ℚ z ∧ overQ A *ᵥ intVec ℚ z ≤ intVec ℚ b ↔ _
  rw [← castVec]
  simp [intVec,Pi.le_def,InBox]

theorem reply (ht : A.IsTotallyUnimodular)
    (hf : (boundedActivities (K := ℚ) A a b l u).Nonempty)
    {out : Value}
    (hr : LPReply (boxMatrix A) (intVec ℚ (boxRhs a b l u)) (intVec ℚ c) out) :
    ∃ (X : Fractions n) (Y : Value) (z : Vec ℤ n),
      out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions X) Y) ∧
      intVec ℚ z = X.val ∧ BestBox A a b l u c z := by
  rcases hr with ⟨v,_,hn,he,hlt⟩|⟨_,d,_,_,hd,hlt⟩|⟨X,Y,ho,hx,hn,he,hv,hvert⟩
  · obtain ⟨x,hx⟩ := hf
    have hh := dotProduct_le_dotProduct_of_nonneg_right (box_iff.mpr hx) hn
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,he,zero_dotProduct] at hh
    exact (hlt.not_ge hh).elim
  · rw [box_ray hd,dotProduct_zero] at hlt
    exact (lt_irrefl _ hlt).elim
  obtain ⟨z,hz⟩ := box_integral ht (hvert (box_rank A))
  refine ⟨X,.fractions Y,z,ho,hz,box_int_iff.mp (hz.symm ▸ box_iff.mp hx),?_⟩
  intro y hy
  have hh := dotProduct_le_dotProduct_of_nonneg_right (box_iff.mpr (box_int_iff.mpr hy)) hn
  rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,he,← hv,← hz] at hh
  simp only [intVec,dotProduct] at hh
  unfold dotProduct
  exact_mod_cast hh


def engine : LPSolver := Classical.choose (α := LPSolver)
  (lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization)

theorem certified : LPCorrect engine ∧ LPProgram.{0} engine :=
  Classical.choose_spec (lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization)

def integralCost (w : Vec ℤ n) : Fractions n := ⟨w,1,fun _ ↦ zero_lt_one⟩

theorem integral_value (w : Vec ℤ n) : (integralCost w).val = intVec ℚ w := by
  ext; simp [integralCost,Fractions.val,intVec]

def answer (A : Mat ℤ m n) (a b : Vec ℤ m) (l u c : Vec ℤ n) : Value :=
  result engine (boxMatrix A) (integralCost (boxRhs a b l u)) (integralCost c)

theorem output (ht : A.IsTotallyUnimodular)
    (hf : (boundedActivities (K := ℚ) A a b l u).Nonempty) (c : Vec ℤ n) :
    ∃ z : Vec ℤ n, BestBox A a b l u c z ∧ ∃ (X : Fractions n) (Y : Value),
      answer A a b l u c = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions X) Y) ∧
      intVec ℚ z = X.val := by
  have hr : LPReply (boxMatrix A) (intVec ℚ (boxRhs a b l u)) (intVec ℚ c)
      (answer A a b l u c) := by
    rw [← integral_value,← integral_value]
    exact correct certified.1 _ _ _
  obtain ⟨X,Y,z,he,hz,hb⟩ := reply ht hf hr
  exact ⟨z,hb,X,Y,he,hz⟩

def optimum (ht : A.IsTotallyUnimodular)
    (hf : (boundedActivities (K := ℚ) A a b l u).Nonempty) (c : Vec ℤ n) :=
  (output ht hf c).choose

theorem optimum_spec (ht : A.IsTotallyUnimodular)
    (hf : (boundedActivities (K := ℚ) A a b l u).Nonempty) (c : Vec ℤ n) :
    BestBox A a b l u c (optimum ht hf c) := (output ht hf c).choose_spec.1

end GroupOptimization.TrimodularIP.Toolkit
