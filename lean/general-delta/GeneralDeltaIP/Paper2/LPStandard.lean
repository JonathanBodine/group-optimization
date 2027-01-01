import GeneralDeltaChallenges.Paper2Certifying
import GeneralDeltaIP.Paper2.PriceProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.LPData

/-! # Signed copies of the equations and the optimal vertex tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

open Certificates

variable {A : Mat ℤ m n} {b : Fractions m} {x : Vec ℚ n}

theorem full {v : Vec ℚ m} (h : ∃ x, Vertex A v x) : (overQ A).rank = n := by
  obtain ⟨x,hx⟩ := h
  have inj : Function.Injective (overQ A).mulVecLin := by
    intro y z e
    apply sub_eq_zero.mp
    apply hx.2
    intro i _
    rw [mulVec_sub,show overQ A *ᵥ y = overQ A *ᵥ z from e,sub_self,Pi.zero_apply]
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

def rhs (n : ℕ) (b : Fractions m) : Fractions (n+(m+m)) where
  num := target n b.num
  den := Fin.append (1 : Vec ℕ n) (Fin.append b.den b.den)
  pos := by
    simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
    exact ⟨fun _ ↦ zero_lt_one,b.pos,b.pos⟩

theorem rhs_val : (rhs n b).val = Fin.append (0 : Vec ℚ n) (Fin.append b.val (-b.val)) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [Fractions.val,rhs,target]
  | right i => cases i using Fin.addCases <;>
      simp only [Fractions.val,rhs,target,Fin.append_left,Fin.append_right] <;> simp [Fractions.val,neg_div]

theorem feasible (x : Vec ℚ n) : overQ (dual Aᵀ) *ᵥ x ≤ (rhs n b).val ↔
    0 ≤ x ∧ overQ A *ᵥ x = b.val := by
  rw [le_antisymm_iff (a := overQ A *ᵥ x),rhs_val]
  simp only [Pi.le_def,Fin.forall_fin_add,dual,overQ,Matrix.mulVec,Fin.append_left,
    Fin.append_right,stack_left,stack_right,Matrix.map_apply,transpose_apply,
    Pi.neg_apply,Pi.zero_apply,Int.coe_castRingHom]
  simp [dotProduct,Matrix.one_apply,ite_mul]

theorem ray (d : Vec ℚ n) : overQ (dual Aᵀ) *ᵥ d ≤ 0 ↔
    0 ≤ d ∧ overQ A *ᵥ d = 0 := by
  rw [dualZero]
  rfl

theorem vertex (h : Vertex (dual Aᵀ) (rhs n b).val x) : corner A x := by
  intro d hd hs
  apply h.2
  intro j hj
  rw [rhs_val] at hj
  cases j using Fin.addCases with
  | left i =>
    have hi : x i = 0 := by
      simpa [dual,overQ,mulVec,dotProduct,Matrix.one_apply,ite_mul] using hj
    simp [dual,overQ,mulVec,dotProduct,Matrix.one_apply,ite_mul,hs i hi]
  | right i =>
    cases i using Fin.addCases with
    | left i => simpa [dual,overQ,mulVec,dotProduct] using congrFun hd i
    | right i =>
      simp only [dual,overQ,mulVec,Matrix.map_apply,stack_right]
      simpa [overQ,mulVec,dotProduct] using congrFun hd i

def diff (n m : ℕ) (v : Vec ℚ (n+(m+m))) : Vec ℚ m :=
  fun i ↦ v (Fin.natAdd n (i.castAdd m)) - v (Fin.natAdd n (Fin.natAdd m i))

theorem dot (v : Vec ℚ (n+(m+m))) :
    (rhs n b).val ⬝ᵥ v = b.val ⬝ᵥ diff n m v := by
  simp only [rhs_val,dotProduct,Fin.sum_univ_add,diff,Fin.append_left,Fin.append_right,
    mul_sub,Finset.sum_sub_distrib]
  simp [sub_eq_add_neg]

theorem slack (v : Vec ℚ (n+(m+m))) (h : 0 ≤ v) :
    (overQ (dual Aᵀ))ᵀ *ᵥ v ≤ (overQ A)ᵀ *ᵥ diff n m v := by
  intro j
  have e : ((overQ (dual Aᵀ))ᵀ *ᵥ v) j =
      -v (j.castAdd (m+m)) + ((overQ A)ᵀ *ᵥ diff n m v) j := by
    simp only [dual,overQ,mulVec,dotProduct,Fin.sum_univ_add,diff,mul_sub,
      Finset.sum_sub_distrib,Matrix.map_apply,transpose_apply,stack_left,stack_right]
    simp [sub_eq_add_neg,Matrix.one_apply,ite_mul]
  rw [e]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (h _))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying
