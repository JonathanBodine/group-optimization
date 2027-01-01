import GeneralDeltaChallenges.Paper5Children
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitProximity
import GroupOptimization.GroupConstrainedIP.Lemmas.TraceInterpolation

/-! # Splitting a TU displacement at an intermediate three-terminal trace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n h : ℕ}
open GroupOptimization.Ports GroupConstrainedIP

variable {T : Matrix (Fin h) (Fin n) ℤ} {τ : Fin 3 ↪ Fin n}
    {x y l u : Fin n → ℤ} {q : Triple} {γ : (Fin n → ℤ) →+ G} {r : G}

theorem kernelPortion (tu : T.IsTotallyUnimodular) (plane : ZeroTrace T τ)
    (hx : T *ᵥ x = 0) (hq : q ∈ W) (fits : Within q (x ∘ τ)) :
    ∃ y, T *ᵥ y = 0 ∧ Within y x ∧ y ∘ τ = q := by
  obtain ⟨L,eq,steps⟩ := Decomposition.steps tu x hx
  let f := L.get
  let a (i) := f i ∘ τ
  have sum : ∑ i, f i = x := by
    rw [show f = L.get from rfl,← List.sum_ofFn,List.ofFn_get,eq]
  have valid (i) : T *ᵥ f i = 0 := Decomposition.step_kernel (steps _ (L.get_mem i)).1
  have terms (i) (_ : i ∈ univ) : a i ∈ UnitTransferOrZero ∧ Within (a i) (x ∘ τ) := by
    obtain ⟨c,h⟩ := steps _ (L.get_mem i)
    exact ⟨⟨plane _ (valid i),fun j ↦ Decomposition.ternary tu c (τ j)⟩,fun j ↦ h (τ j)⟩
  have total : ∑ i, a i = x ∘ τ := by
    funext j
    simpa [a,sum_apply] using congrFun sum (τ j)
  obtain ⟨R,sub,trace⟩ := subcollection terms total hq fits
  refine ⟨∑ i ∈ R, f i,?_,?_,?_⟩
  · rw [Matrix.mulVec_sum]
    exact sum_eq_zero (fun i _ ↦ valid i)
  · have h := conformal_subsum (c := f) (z := x)
      (fun i _ ↦ (steps _ (L.get_mem i)).2) sub
    rwa [sum] at h
  funext j
  simpa [a,sum_apply] using congrFun trace j

theorem traceZero (a : Triple) : trace3 a ∈ W := by
  change (a 1 - a 0) + (a 2 - a 1) + (a 0 - a 2) = 0
  abel

theorem traceOrder (a b : Triple) :
    Within (trace3 (a ⊓ b) - trace3 a) (trace3 b - trace3 a) ∧
      trace3 (a ⊓ b) + trace3 (a ⊔ b) = trace3 a + trace3 b := by
  constructor
  · intro i
    simp only [Pi.sub_apply,trace3,Pi.inf_apply]
    omega
  ext i
  simp only [Pi.add_apply,trace3,Pi.inf_apply,Pi.sup_apply]
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S5
