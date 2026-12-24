import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite linear programs used in §4

The projection theorem vendored in Paper II eliminates all primal variables
from the system `A x ≤ b, t ≤ f x`. A tight upper bound on the remaining
variable gives a nonnegative combination of the original inequalities.
This supplies dual multipliers over both the reals and the rationals.
The proof is about attainment and certificates, not the running time of LP.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Module

variable {K E ι : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype ι]

/-- Strong duality with pointwise complementary slackness, allowing empty
index sets and a finite-dimensional subspace as the variable space. -/
theorem finiteLPDuality (A : E →ₗ[K] (ι → K)) (b : ι → K) (f : E →ₗ[K] K)
    (feasible : ∃ x, A x ≤ b) (bounded : ∃ B, ∀ x, A x ≤ b → f x ≤ B) :
    ∃ (x : E) (y : ι → K), A x ≤ b ∧ 0 ≤ y ∧
      (∀ z, y ⬝ᵥ A z = f z) ∧ f x = y ⬝ᵥ b ∧
      ∀ i, y i * (b i - A x i) = 0 := by
  classical
  let e := (Module.finBasis K E).equivFun
  let P : E →ₗ[K] (Option ι → K) :=
    LinearMap.pi fun i ↦ i.elim (-f) (fun j ↦ (LinearMap.proj j).comp A)
  let M := LinearMap.toMatrix' (P.comp e.symm.toLinearMap)
  let N : Matrix (Option ι) Unit K := fun i _ ↦ i.elim 1 (fun _ ↦ 0)
  let d : Option ι → K := fun i ↦ i.elim 0 b
  obtain ⟨ρ, _, T, hn, hM, hp⟩ := Matrix.FourierMotzkin.exists_projection M N d
  let a := fun r ↦ T r none
  let c := T *ᵥ d
  have repr (v : E) : M *ᵥ e v = P v := by
    simp [M, LinearMap.toMatrix'_mulVec]
  have rhs (r : ρ) : c r = ∑ i, T r (some i) * b i := by
    simp [c, mulVec, dotProduct, Fintype.sum_option, d]
  have proj (t : K) :
      (∃ x, A x ≤ b ∧ t ≤ f x) ↔ ∀ r, a r * t ≤ c r := by
    have orig (v : E) :
        M *ᵥ e v + N *ᵥ (fun _ ↦ t) ≤ d ↔ A v ≤ b ∧ t ≤ f v := by
      rw [repr]
      constructor
      · intro h
        refine ⟨fun i ↦ ?_, ?_⟩
        · simpa [P, N, d, mulVec, dotProduct] using h (some i)
        · have hh : -f v + t ≤ 0 := by
            simpa [P, N, d, mulVec, dotProduct] using h none
          linarith
      · rintro ⟨h, h'⟩ (_ | i)
        · have hh : -f v + t ≤ 0 := by linarith
          simpa [P, N, d, mulVec, dotProduct] using hh
        · simpa [P, N, d, mulVec, dotProduct] using h i
    have lhs : (∃ x, A x ≤ b ∧ t ≤ f x) ↔ ∃ y, M *ᵥ y + N *ᵥ (fun _ ↦ t) ≤ d := by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨e x, (orig x).2 hx⟩
      · rintro ⟨y, hy⟩
        exact ⟨e.symm y, (orig _).1 (by simpa using hy)⟩
    rw [lhs, hp]
    have eq : (T * N) *ᵥ (fun _ ↦ t) = fun r ↦ a r * t := by
      ext r
      rw [← Matrix.mulVec_mulVec]
      simp [mulVec, dotProduct, N, Fintype.sum_option, a]
    rw [eq]
    rfl
  obtain ⟨w, hw⟩ := feasible
  obtain ⟨B, hB⟩ := bounded
  have zero (r : ρ) (hr : ¬0 < a r) : 0 ≤ c r := by
    have h₀ : a r = 0 := le_antisymm (le_of_not_gt hr) (hn r none)
    simpa [h₀] using (proj (f w)).1 ⟨w, hw, le_rfl⟩ r
  let S := univ.filter fun r ↦ 0 < a r
  have Spos : S.Nonempty := by
    by_contra hempty
    obtain ⟨v, hv, hv'⟩ := (proj (B+1)).2 fun r ↦ by
      have hr : ¬0 < a r := fun h ↦ hempty ⟨r, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      rw [show a r = 0 from le_antisymm (le_of_not_gt hr) (hn r none), zero_mul]
      exact zero r hr
    linarith [hB v hv]
  obtain ⟨r, hr, hmin⟩ := exists_min_image S (fun i ↦ c i / a i) Spos
  have ar : 0 < a r := (mem_filter.mp hr).2
  obtain ⟨x, hx, hopt⟩ := (proj (c r / a r)).2 fun s ↦ by
    by_cases hs : 0 < a s
    · rw [mul_comm]
      exact (le_div_iff₀ hs).mp (hmin s (mem_filter.mpr ⟨mem_univ _, hs⟩))
    · rw [show a s = 0 from le_antisymm (le_of_not_gt hs) (hn s none), zero_mul]
      exact zero s hs
  let y : ι → K := fun i ↦ T r (some i) / a r
  have hy : 0 ≤ y := fun i ↦ div_nonneg (hn _ _) ar.le
  have dual (z : E) : y ⬝ᵥ A z = f z := by
    have hm : (T *ᵥ P z) r = 0 := by
      rw [← repr z, mulVec_mulVec, hM, zero_mulVec, Pi.zero_apply]
    have h : T r none * -f z + ∑ i, T r (some i) * A z i = 0 := by
      simpa [mulVec, dotProduct, Fintype.sum_option, P] using hm
    simp only [dotProduct, y, div_mul_eq_mul_div, ← sum_div]
    apply (div_eq_iff ar.ne').2
    change _ = f z * T r none
    rw [mul_comm]
    rw [mul_neg] at h
    exact (neg_add_eq_zero.mp h).symm
  have he : f x = y ⬝ᵥ b := by
    apply le_antisymm
    · rw [← dual x]
      exact dotProduct_le_dotProduct_of_nonneg_left hx hy
    · simpa only [dotProduct, y, div_mul_eq_mul_div, ← sum_div, ← rhs] using hopt
  refine ⟨x, y, hx, hy, dual, he, fun i ↦ ?_⟩
  have hzero : y ⬝ᵥ (b - A x) = 0 := by rw [dotProduct_sub, dual, he, sub_self]
  exact (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun j _ ↦ mul_nonneg (hy j) (sub_nonneg.mpr (hx j)))).mp hzero i (mem_univ _)

end GroupOptimization.TrimodularIP
