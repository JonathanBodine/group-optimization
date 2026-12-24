import TrimodularIP.Representatives.Box
import TrimodularIP.Rounding.StandardOptimum

/-! # Integrality of vertices of standard form TU systems (Lemma 8.3) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Circuits Sites Representatives
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Round a feasible point of a TU equality system while weakly increasing
one objective. No sign conditions are imposed on the point or objective. -/
theorem roundTUEquation {A : Matrix κ ι ℤ} (ha : A.IsTotallyUnimodular)
    {x : ι → ℝ} {b : κ → ℤ} (hx : realMat A *ᵥ x = realVec b)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ z : ι → ℤ, realMat A *ᵥ realVec z = realVec b ∧
      (∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉) ∧ f x ≤ f (realVec z) := by
  let B := A.fromCols (1 : Matrix κ κ ℤ)
  have he : realMat B = (realMat A).fromCols 1 := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j => simp [B, realMat, Matrix.one_apply]
  let y := Sum.elim x (-realVec b)
  have hy : y ∈ null B := by
    change realMat B *ᵥ y = 0
    rw [he, fromCols_mulVec_sumElim, hx, one_mulVec, add_neg_cancel]
  let proj : (ι ⊕ κ → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.funLeft ℝ ℝ Sum.inl
  obtain ⟨w, hw, hbox, hf⟩ := (UnitSpace.of_null ha.fromCols_one).round hy (f.comp proj)
  have hr : realVec w ∘ Sum.inr = -realVec b := by
    ext i
    have h := hbox (.inr i)
    simp [y, ← Int.cast_neg] at h
    change (w (.inr i) : ℝ) = -(b i : ℝ)
    exact_mod_cast le_antisymm h.2 h.1
  change realMat B *ᵥ realVec w = 0 at hw
  rw [he, fromCols_mulVec, hr, one_mulVec, ← sub_eq_add_neg, sub_eq_zero] at hw
  exact ⟨w ∘ Sum.inl, hw, fun i ↦ hbox (.inl i), hf⟩

namespace Deletion

/-- Round within the smallest integral coordinate box. The difference lies
in the kernel and vanishes on the zero coordinates, hence is zero at a vertex. -/
theorem standard_integral {A : Matrix κ ι ℤ} (ha : A.IsTotallyUnimodular)
    {x : ι → ℝ} {b : κ → ℤ} (hx : realMat A *ᵥ x = realVec b)
    (hv : ∀ d, realMat A *ᵥ d = 0 → Function.support d ⊆ Function.support x → d = 0) :
    ∃ z : ι → ℤ, realVec z = x := by
  obtain ⟨z,hz,hbox,_⟩ := roundTUEquation ha hx 0
  refine ⟨z, sub_eq_zero.mp (hv _ ?_ ?_)⟩
  · rw [mulVec_sub, hz, hx, sub_self]
  · intro i hne hx'
    have e : x i = 0 := hx'
    have h := hbox i
    rw [e, Int.floor_zero, Int.ceil_zero] at h
    exact hne (by simp [e, le_antisymm h.2 h.1])

/-- A feasible standard form TU system with integral right hand side
and objective bounded below has an integral optimal vertex. -/
theorem integral_optimum {A : Matrix κ ι ℤ} (ha : A.IsTotallyUnimodular)
    (b : κ → ℤ) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (h : ∃ x, 0 ≤ x ∧ realMat A *ᵥ x = realVec b)
    (hlb : ∃ t : ℝ, ∀ x, 0 ≤ x → realMat A *ᵥ x = realVec b → t ≤ f x) :
    ∃ z : ι → ℤ, 0 ≤ z ∧ realMat A *ᵥ realVec z = realVec b ∧
      (∀ x, 0 ≤ x → realMat A *ᵥ x = realVec b → f (realVec z) ≤ f x) ∧
      ∀ d, realMat A *ᵥ d = 0 → Function.support d ⊆ Function.support (realVec z) → d = 0 := by
  obtain ⟨x,hx,he,hmin,hv⟩ := standard_optimum _ _ f h hlb
  obtain ⟨z,rfl⟩ := standard_integral ha he hv
  exact ⟨z, fun i ↦ by simpa using hx i, he, hmin, hv⟩

end Deletion
end GroupOptimization.TrimodularIP
