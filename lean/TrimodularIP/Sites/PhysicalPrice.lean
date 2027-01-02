import TrimodularIP.Sites.Penalty
import TrimodularIP.Sites.Restriction

/-! # Thin price tests for the initial sites (§5) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

omit [Fintype κ] in
theorem thin_price (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hmin : Minimizes D γ Y I) (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    {b : ι → ℤ} (hb : 0 ≤ b) (hc : ((b ⬝ᵥ (D *ᵥ Y) : ℤ):ℝ) ≤ M)
    (hh : ∀ r, PositionRay D r → (∑ i ∈ I, (D *ᵥ r) i) = 1 → 0 < b ⬝ᵥ (D *ᵥ r)) :
    (I.card:ℝ) < thinBound (3*M) 1 := by
  let H := total D I
  let f := H + (3:ℤ) • (b ᵥ* D)
  have ht := total_admissible h
  have he (r) : f ⬝ᵥ r = H ⬝ᵥ r + 3 * (b ⬝ᵥ (D *ᵥ r)) := by
    unfold f
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_mulVec]
  have hf : AdmissibleHeight D γ f := by
    constructor
    · intro x hx
      rw [real_add,real_zsmul,add_dotProduct,smul_dotProduct,smul_eq_mul,pullback_eval]
      exact add_nonneg (ht.1 _ hx) (mul_nonneg (by norm_num)
        (sum_nonneg fun i _ ↦ mul_nonneg (by simpa using (show 0 ≤ b i from hb i)) (hx i)))
    intro r
    rw [he]
    have : (3:ℤ) ∣ H ⬝ᵥ r - γ ⬝ᵥ r := ht.2 r
    omega
  have hle (r) (hr : PositionRay D r) : 0 ≤ b ⬝ᵥ (D *ᵥ r) :=
    sum_nonneg fun i _ ↦ mul_nonneg (hb i) (hr.2 i)
  have hs (r) : H ⬝ᵥ r = ∑ i ∈ I, (D *ᵥ r) i :=
    display_eval (show H = ∑ i ∈ I, D.row i from rfl) r
  refine thin h.rows (ray_exclusion h.rows hex) hf (H := H) hmin hy ?_ zero_lt_one ?_ ?_
  · rw [he]
    push_cast
    linarith
  · intro r hr _
    rw [one_mul,← Int.cast_sum,← hs]
    exact_mod_cast (show H ⬝ᵥ r ≤ f ⬝ᵥ r by rw [he];have := hle _ hr;omega)
  intro r hr hp he'
  rw [he,hs] at he'
  have := hle r hr
  have := hh r hr (by omega)
  omega

end Projection
end GroupOptimization.TrimodularIP.Sites
