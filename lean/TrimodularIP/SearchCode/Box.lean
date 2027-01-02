import TrimodularIP.Algorithm.BoxDisplay
import TrimodularIP.SearchCode.Projection

/-!
# Explicit row and column orders for the outer search LP

This choice of ordering makes the LP arrays computable from the raw
instance without accessing a noncanonical enumeration of a finite type.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Margin
open scoped Classical

namespace Margin.Display
variable {κ ν : Type} [Fintype ν] {m n k : ℕ}
    (P : Display (Fin k) κ ν) (r : Fin m ≃ κ) (c : Fin n ≃ ν)

abbrev ordered : Shadow k where
  m := m
  n := n
  A := P.A.submatrix r c
  b := P.b ∘ r
  coord := c.symm ∘ P.coord

theorem ordered_points : (P.ordered r c).points = P.feasible := by
  have eval (x : ν → ℝ) (i : Fin m) :
      (realMatrix (P.ordered r c).A *ᵥ (x ∘ c)) i =
        (realMatrix P.A *ᵥ x) (r i) :=
    c.sum_comp fun j ↦ (P.A (r i) j : ℝ) * x j
  ext w
  constructor
  · rintro ⟨y,hy,he⟩
    let x := y ∘ c.symm
    have eq : x ∘ c = y := by ext; simp [x,Function.comp_def]
    refine ⟨x,?_,he⟩
    intro j
    obtain ⟨i,rfl⟩ := r.surjective j
    rw [← eval,eq]
    exact hy i
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x ∘ c,fun i ↦ ?_,?_⟩
    · rw [eval]
      exact hx _
    ext
    simp [ordered]

end Margin.Display

namespace UnitBox

variable {m n : ℕ} (X : UnitBox (Fin m) n) (ℓ : Fin n → ℤ) (t : ℤ)

def boxOrder (m : ℕ) : Fin (((m + m)+(m + m))+1) ≃ BoxRows (Fin m) :=
  finSuccEquiv _ |>.trans (Equiv.optionCongr
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)))

theorem boxOrder_zero : boxOrder m 0 = none := by
  simp only [boxOrder,Equiv.trans_apply,finSuccEquiv_zero,Equiv.optionCongr_apply,Option.map_none]

abbrev boxLP := (X.boxDisplay ℓ t).ordered (boxOrder m) finSumFinEquiv.symm

theorem boxLP_points : (X.boxLP ℓ t).points = X.Relaxed ℓ t := by
  rw [boxLP,Display.ordered_points,box_region]

theorem boxLP_coord : (X.boxLP ℓ t).coord = Fin.castAdd n := by
  ext i
  simp [boxLP,Display.ordered,boxDisplay]

def zeroRow (ℓ : Fin n → ℤ) (m : ℕ) : Query (m+n) :=
  Fin.append (0 : Query m) (fun j ↦ -(ℓ j : ℚ))

def unitRow (n : ℕ) (i : Fin m) : Query (m+n) :=
  Fin.append (Pi.single i 1) (0 : Query n)

def slackEq (i : Fin m) : Query (m+n) :=
  Fin.append (Pi.single i 1) (fun j ↦ -(X.Q i j : ℚ))

theorem boxLP_mat : (X.boxLP ℓ t).A = Matrix.of (Fin.cons (zeroRow ℓ m)
    (Fin.append (Fin.append (fun i : Fin m ↦ -unitRow n i) (unitRow n))
      (Fin.append X.slackEq (fun i ↦ -X.slackEq i)))) := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.addCases <;>
      simp [boxOrder_zero,boxDisplay,zeroRow]
  | succ i =>
    induction i using Fin.addCases <;> rename_i i <;>
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [boxOrder,boxDisplay,Matrix.submatrix_apply,Matrix.of_apply,
        Fin.cons_succ,Fin.append_left,Fin.append_right,Equiv.trans_apply,Equiv.optionCongr_apply,
        finSuccEquiv_succ,Option.map_some,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr] <;>
      simp [unitRow,slackEq,slackRow,Pi.single_apply]

theorem boxLP_rhs : (X.boxLP ℓ t).b = Fin.cons (-(t : ℚ))
    (Fin.append (Fin.append (0 : Query m) (fun i ↦ if i ∈ X.fixed then 0 else 1))
      (Fin.append (fun i ↦ (X.a i : ℚ)) (fun i ↦ -(X.a i : ℚ)))) := by
  ext i
  induction i using Fin.cases with
  | zero => simp [boxOrder_zero,boxDisplay]
  | succ i =>
    induction i using Fin.addCases <;> rename_i i <;>
      induction i using Fin.addCases <;>
      simp only [boxOrder,boxDisplay,Function.comp_apply,
        Fin.cons_succ,Fin.append_left,Fin.append_right,Equiv.trans_apply,Equiv.optionCongr_apply,
        finSuccEquiv_succ,Option.map_some,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Pi.zero_apply]

end UnitBox
end GroupOptimization.TrimodularIP
