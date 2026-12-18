module

public import GroupOptimization.Circuits.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# Rational subspaces and support

Integer matrix images and kernels are stable under the coordinatewise
application of a ℚ-linear functional ℝ → ℚ. A functional taking one chosen
nonzero entry to 1 gives an integral vector on a subset of the support.
This argument is only used for existence and never for a charged operation.
-/

@[expose] public section

namespace GroupOptimization.Circuits

open Function Finset Matrix Module

variable {ι κ : Type} {U : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}

theorem realVec_mulVec [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    realVec (A *ᵥ v) = realMat A *ᵥ realVec v :=
  funext ((Int.castRingHom ℝ).map_mulVec A v)

/-- The real null space of an integer matrix. -/
def null [Fintype κ] (A : Matrix ι κ ℤ) :=
  LinearMap.ker (realMat A).mulVecLin

@[simp] theorem mem_null [Fintype κ] {A : Matrix ι κ ℤ} {v : κ → ℤ} :
    realVec v ∈ null A ↔ A *ᵥ v = 0 := by
  rw [null, LinearMap.mem_ker, mulVecLin_apply, ← realVec_mulVec, realVec_eq_zero]

def specialize (f : ℝ →ₗ[ℚ] ℚ) (x : ι → ℝ) : ι → ℝ := fun i ↦ (f (x i) : ℝ)

/-- The rationality property used in the proof. -/
def Stable (U : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ f : ℝ →ₗ[ℚ] ℚ, specialize f x ∈ U

theorem specialize_mulVec [Fintype κ] (A : Matrix ι κ ℤ) (x : κ → ℝ) (f : ℝ →ₗ[ℚ] ℚ) :
    specialize f (realMat A *ᵥ x) = realMat A *ᵥ specialize f x := by
  ext i
  simp only [specialize, mulVec, dotProduct, realMat, Matrix.map_apply, Int.coe_castRingHom,
    map_sum, Rat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]

theorem stable_columns [Fintype κ] (A : Matrix ι κ ℤ) : Stable (columns A) := by
  rintro _ ⟨x, rfl⟩ f
  exact ⟨specialize f x, (specialize_mulVec A x f).symm⟩

theorem stable_null [Fintype κ] (A : Matrix ι κ ℤ) : Stable (null A) := by
  intro x hx f
  change realMat A *ᵥ x = 0 at hx
  change realMat A *ᵥ specialize f x = 0
  rw [← specialize_mulVec, hx]
  ext i
  simp [specialize]

/-- Clear a vector's rational denominators simultaneously, allowing either sign. -/
theorem clear [Fintype ι] (y : ι → ℚ) :
    ∃ (d : ℤ) (w : ι → ℤ), d ≠ 0 ∧ realVec w = (d : ℝ) • (fun i ↦ (y i : ℝ)) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
  change ∀ i, ∃ a : ℤ, algebraMap ℤ ℚ a = (d : ℤ) • y i at hd
  choose w hw using hd
  refine ⟨d, w, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
  ext i
  simpa [zsmul_eq_mul] using congrArg (Rat.cast (K := ℝ)) (hw i)

/-- Every specified nonzero coordinate survives in some integral direction
using no new coordinates. We make no sign claim for this step. -/
theorem Stable.integral [Fintype ι] (h : Stable U) (hx : x ∈ U) {i : ι} (hi : x i ≠ 0) :
    ∃ w : ι → ℤ, realVec w ∈ U ∧ w i ≠ 0 ∧ support w ⊆ support x := by
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one ℚ hi
  obtain ⟨d, w, hd, he⟩ := clear (fun j ↦ f (x j))
  refine ⟨w, he.symm ▸ U.smul_mem (d : ℝ) (h x hx f), ?_, ?_⟩
  · intro hz
    have hh := congrFun he i
    simp [hf, hz] at hh
    exact hd (by exact_mod_cast hh.symm)
  · intro j hj
    by_contra hzero
    have hxj : x j = 0 := not_ne_iff.mp hzero
    exact hj (by simpa [hxj] using congrFun he j)

/-- A real elementary line contains a primitive integer generator. -/
theorem Elementary.generator [Fintype ι] (hx : Elementary U x) (h : Stable U) :
    ∃ g : ι → ℤ, Circuit U g ∧ ∃ a : ℝ, 0 < a ∧ realVec g = a • x := by
  obtain ⟨i, hi⟩ := exists_coord hx.ne
  obtain ⟨w, hw, hwi, hs⟩ := h.integral hx.mem hi
  have hw' : w ≠ 0 := fun hh ↦ hwi (congrFun hh i)
  obtain ⟨d, g, hd, hg, hprim⟩ := primitiveFactor hw'
  have he : realVec w = (d : ℝ) • realVec g := by ext j; simp [hg]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hm : realVec g ∈ U := by
    rw [he] at hw
    simpa [hd'] using U.smul_mem (d : ℝ)⁻¹ hw
  have hn : realVec g ≠ 0 := fun hg' ↦ hw' (realVec_eq_zero.mp (by rw [he, hg', smul_zero]))
  have hs' : support (realVec g) ⊆ support x := by
    rw [← support_realVec w, he] at hs
    intro j hj
    exact hs (mul_ne_zero hd' hj)
  have hc : Circuit U g := ⟨hx.of_support hm hn hs', hprim⟩
  obtain ⟨a, ha⟩ := hx.line hm hs'
  have ha' : a ≠ 0 := fun hh ↦ hn (by rw [ha, hh, zero_smul])
  rcases ha'.lt_or_gt with lt | gt
  · exact ⟨-g, hc.neg, -a, neg_pos.mpr lt, by rw [neg_smul, ← ha]; ext; simp⟩
  exact ⟨g, hc, a, gt, ha⟩

end GroupOptimization.Circuits
