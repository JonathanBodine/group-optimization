import TrimodularIP.Structure.Packing
import TrimodularIP.Structure.CircuitRow
import TrimodularIP.Rounding.Selection
import TrimodularIP.Rounding.Dyadic

/-!
# Gain and loss in position coordinates

Work on the original coordinate set, restricting to supports by setting
coordinates to zero. The signed circuit estimate needs both signs of the
distinguished pivot, unlike the estimate for positive rays in §3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

theorem gain_row [Fintype ι] (h : MassRows D F γ) (j : κ) :
    ∃ a : ι → ℤ, ∀ x, realVec a ⬝ᵥ (realMat D *ᵥ x) = gain F j x := by
  choose I hI using h.identityRows
  choose t ht using h.residue j
  let g := fun i ↦ γ i + 3 * t i
  let a : ι → ℤ := ∑ i, Pi.single (I i) (g i)
  have he : realVec a = ∑ i, Pi.single (I i) ((g i : ℤ) : ℝ) := by
    ext k
    simp [a, Finset.sum_apply, Pi.single_apply]
  refine ⟨a, fun x ↦ ?_⟩
  rw [he, sum_dotProduct]
  unfold gain
  change _ = 3 * ∑ i, F j i * x i
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [single_dotProduct, hI, ← mul_assoc, ht]
  simp [g]

theorem extend_loss (h : MassRows D F γ) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x, c (realMat D *ᵥ x) = L x := by
  choose I hI using h.identityRows
  refine ⟨L.comp (LinearMap.funLeft ℝ ℝ I), fun x ↦ congrArg L ?_⟩
  exact funext fun j ↦ hI j x

variable [Fintype ι]

theorem signed_bound (h : MassRows D F γ) (i : κ) {a : ι → ℤ}
    (ha : ∀ x, realVec a ⬝ᵥ (realMat D *ᵥ x) = gain F i x) :
    ∀ q, Circuit (columns D) q → |a ⬝ᵥ q| ≤ 3 := by
  intro q hq
  obtain ⟨r, rfl⟩ := h.rounding.lift hq.elementary.mem
  have hb := signed_circuit_row (F := F) (hi := h.identityRows) h.tu
    (fun I ↦ h.minors n I id) hq i
  have he := ha (realVec r)
  rw [← realVec_mulVec, realVec_dot, gain] at he
  have hb' : |((a ⬝ᵥ (D *ᵥ r) : ℤ) : ℝ)| ≤ 3 := by
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact_mod_cast hb'

end GroupOptimization.TrimodularIP.Negative
