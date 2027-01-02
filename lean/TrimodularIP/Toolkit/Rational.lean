import TrimodularIP.Toolkit.Decomposition

/-! # Rational conformal expansion with padding to the ambient dimension -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}

open Circuits Representatives Sites
variable {p : Fin n} {w r q : Vec ℤ n}

variable {v : Fractions n}

theorem cleared_null (he : overQ A *ᵥ v.val = 0) : A *ᵥ clearVec v = 0 := by
  have h := castVec A (clearVec v)
  rw [cleared,mulVec_smul,he,smul_zero] at h
  ext i
  simpa [intVec] using congrFun h i

def Decodes (A : Mat ℤ m n) (v : Fractions n) (y : Value) :=
  ∃ (Q : Mat ℤ n n) (w : Fractions n),
    y = .pair (.integerMatrix Q) (.fractions w) ∧
    (∑ i, w.val i • intVec ℚ (Q i)) = v.val ∧
    ∀ i, (w.val i = 0 ∧ Q i = 0) ∨ (0 < w.val i ∧ Circuits.Circuit (null A) (Q i) ∧
      Conforms (realVec (Q i)) (fun j ↦ (v.val j : ℝ)))

variable (ht : A.IsTotallyUnimodular) (he : overQ A *ᵥ v.val = 0)

def weights : Fractions n :=
  ⟨coefficients ht (cleared_null he),fun _ ↦ factor v,fun _ ↦ positive v⟩

def encoded : Value := .pair (.integerMatrix (directions ht (cleared_null he)))
  (.fractions (weights ht he))

theorem clear_real (v : Fractions n) :
    realVec (clearVec v) = (factor v : ℝ) • (fun j ↦ (v.val j : ℝ)) := by
  ext i
  have h := congrArg (fun t : ℚ ↦ (t:ℝ)) (congrFun (cleared v) i)
  simpa [intVec] using h

theorem decodes : Decodes A v (encoded ht he) := by
  let h := cleared_null he
  refine ⟨directions ht h,weights ht he,rfl,?_,?_⟩
  · apply (smul_right_injective (Vec ℚ n) (posQ v).ne')
    dsimp only
    rw [← cleared,Finset.smul_sum]
    refine Eq.trans ?_ (congrArg (intVec ℚ) (expansion ht h))
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,intVec,Int.cast_sum,Int.cast_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    congr 1
    exact mul_div_cancel₀ _ (posQ v).ne'
  intro i
  rcases terms ht h i with ⟨hz,hq⟩|⟨hp,hq,hc⟩
  · exact .inl ⟨by simp [weights,Fractions.val,hz],hq⟩
  have hm : 0 < (factor v : ℝ) := by exact_mod_cast positive v
  refine .inr ⟨div_pos (by exact_mod_cast hp) (posQ v),hq,hc.trans ?_⟩
  rw [clear_real]
  exact (Conforms.refl _).scale hm.le

end GroupOptimization.TrimodularIP.Toolkit
