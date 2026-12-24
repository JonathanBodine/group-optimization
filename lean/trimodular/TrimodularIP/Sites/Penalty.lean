import TrimodularIP.Sites.NegativeLift

/-! # A bounded integral price hitting every original unit lift -/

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

theorem Change.neg_range (c : Change D F D' F' v) (hm : MassRows D F γ)
    (hr : PositionRay D r) (ht : TargetResidue γ (-r)) {z : Fin n → ℤ}
    (he : c.point (realVec z) = realVec (-r)) (i : ι') :
    -1 ≤ (D' *ᵥ z) i ∧ (D' *ᵥ z) i ≤ 2 := by
  obtain ⟨a,ha⟩ := c.forward (.inl i,false)
  have hb := Projection.neg_range hm hr ht a
  rw [← he,point,← ha,slack_atom] at hb
  simp only [Bool.false_eq_true,ite_false,read_old,← realVec_mulVec,realVec_apply] at hb
  exact_mod_cast hb

theorem lower_cost (hq : 0 ≤ q) (hμ : InQ3 D F (initial Y)) :
    ((lowerPart q ⬝ᵥ (D *ᵥ Y) : ℤ):ℝ) ≤ 78 * slack D F q (initial Y) := by
  have ht := lower_value hq hμ
  rw [initial,mulVec_smul,dotProduct_smul,smul_eq_mul,← realVec_mulVec,realVec_dot] at ht
  unfold initial
  linarith

def testCost (m : ℕ) : ℝ := 4^m * (78 * (4*(m:ℝ)))

theorem Change.price (c : Change D F D' F' v)
    (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (G : Global h' x) (he : c.point x = initial Y) :
    ∃ b : ι → ℤ, 0 ≤ b ∧ ((b ⬝ᵥ (D *ᵥ Y) : ℤ):ℝ) ≤ testCost I'.card ∧
      ∀ r, PositionRay D r → (∑ i ∈ I, (D *ᵥ r) i) = 1 → 0 < b ⬝ᵥ (D *ᵥ r) := by
  have hμ : InQ3 D F (initial Y) := he ▸ (c.box x).mp G.common.feasible
  obtain ⟨Q,hQ,hneg⟩ := family_tests h' G.excludes G.common.feasible
  choose R hR hR' using fun a ↦ c.push (hQ a).1
  let b := ∑ a, lowerPart (R a)
  have hb : 0 ≤ b := sum_nonneg fun a _ ↦ lower_nn (hR a)
  refine ⟨b,hb,?_,fun r hr hw ↦ ?_⟩
  · unfold b
    rw [sum_dotProduct,Int.cast_sum]
    calc
      _ ≤ ∑ _a : I' → Fin 4, 78 * (4*(I'.card:ℝ)) := by
        refine sum_le_sum fun a _ ↦ (lower_cost (hR a) hμ).trans ?_
        rw [← he,hR']
        exact mul_le_mul_of_nonneg_left (hQ a).2 (by norm_num)
      _ = _ := by simp [testCost]
  have ht := neg_target h hw
  obtain ⟨w,hw'⟩ := c.onto (realVec (-r))
  obtain ⟨z,rfl,hz⟩ := (c.transfer h.rows h'.rows w).mpr ⟨-r,hw'.symm,ht⟩
  obtain ⟨a,ha⟩ := hneg z hz (fun i _ ↦ c.neg_range h.rows hr ht hw' i)
  rw [← hR',hw'] at ha
  have hp := lower_hit h.rows hr ht (hR a) ha
  unfold b
  rw [sum_dotProduct]
  exact hp.trans_le (single_le_sum (f := fun a ↦ lowerPart (R a) ⬝ᵥ (D *ᵥ r))
    (fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (lower_nn (hR i) j) (hr.2 j)) (mem_univ a))


end Projection
end GroupOptimization.TrimodularIP.Sites
