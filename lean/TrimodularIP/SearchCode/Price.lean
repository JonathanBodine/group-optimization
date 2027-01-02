import TrimodularIP.SearchCode.BoxCode
import TrimodularIP.SearchCode.FractionSearch
import TrimodularIP.Algorithm.PricePolytope

/-! # The explicit inner LP, with the budget row cleared of fractions -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates IP Polyhedra Margin
open scoped Classical

def priceOrder (m : ℕ) : Fin (m + m + 1) ≃ Option (Fin m ⊕ Fin m) :=
  (finSuccEquiv _).trans (Equiv.optionCongr finSumFinEquiv.symm)

theorem priceOrder_zero {m : ℕ} : priceOrder m 0 = none := by
  simp only [priceOrder,Equiv.trans_apply,finSuccEquiv_zero,Equiv.optionCongr_apply,Option.map_none]

variable {m : ℕ} (x : Fractions m) (T : ℕ)

abbrev priceLP := (priceDisplay (intVec ℚ (clearVec x)) (factor x * T)).ordered
  (priceOrder m) (Equiv.refl _)

theorem clearedReal : toReal (intVec ℚ (clearVec x)) = (factor x : ℝ) • toReal x.val := by
  rw [cleared]
  ext i
  simp [toReal]

theorem priceLP_points : (priceLP x T).points = (priceDisplay x.val T).feasible := by
  rw [priceLP,Display.ordered_points]
  ext c
  rw [priceDisplay_iff, priceDisplay_iff, clearedReal, dotProduct_smul,
    smul_eq_mul,Nat.cast_mul,mul_le_mul_iff_right₀ (by exact_mod_cast positive x : 0 < (factor x : ℝ))]

theorem priceLP_integer : (priceLP x T).Integral := by
  let P := priceDisplay (intVec ℚ (clearVec x)) (factor x * T)
  have h (i) (j) : Whole (P.A i j) := by
    rcases i with _|(i|i)
    · exact ⟨clearVec x j,rfl⟩
    · by_cases e : j = i <;> simp [P,priceDisplay,e,Whole.zero,Whole.one.neg]
    · by_cases e : j = i <;> simp [P,priceDisplay,e,Whole.zero,Whole.one]
  have g (i) : Whole (P.b i) := by
    rcases i with _|(i|i)
    · exact Whole.ofNat _
    · exact .zero
    · exact .one
  exact ⟨fun i j ↦ h (priceOrder m i) j,fun i ↦ g (priceOrder m i)⟩

def priceUnits (i : Fin m) : Query m := Pi.single i 1

theorem priceLP_matrix : (priceLP x T).A = Matrix.of (Fin.cons (intVec ℚ (clearVec x))
    (Fin.append (fun i : Fin m ↦ -priceUnits i) priceUnits)) := by
  ext i j
  induction i using Fin.cases with
  | zero => simp [priceOrder_zero,priceDisplay]
  | succ i =>
    induction i using Fin.addCases <;>
      simp only [priceOrder,priceDisplay,Matrix.submatrix_apply,Matrix.of_apply,Equiv.refl_apply,
        Fin.cons_succ,Fin.append_left,Fin.append_right,Equiv.trans_apply,Equiv.optionCongr_apply,
        finSuccEquiv_succ,Option.map_some,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd] <;> simp [priceUnits,Pi.single_apply]

theorem priceLP_rhs : (priceLP x T).b = Fin.cons ((factor x : ℚ) * T)
    (Fin.append (0 : Query m) (1 : Query m)) := by
  ext i
  induction i using Fin.cases with
  | zero => simp [priceOrder_zero,priceDisplay]
  | succ i =>
    induction i using Fin.addCases <;>
      simp only [priceOrder,priceDisplay,Function.comp_apply,Fin.cons_succ,Fin.append_left,
        Fin.append_right,Equiv.trans_apply,Equiv.optionCongr_apply,finSuccEquiv_succ,
        Option.map_some,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
        Pi.zero_apply,Pi.one_apply]

namespace Margin.Code
variable {Ω : Type} {E : Env Ω} {M : Ω → ℕ} {v : ∀ u, Fractions (M u)} {t : Ω → ℕ}

theorem priceCode (h : SP E (fun u ↦ .fractions (v u))) (ht : SP E (fun u ↦ .idx (t u))) :
    SP E (fun u ↦ (priceLP (v u) (t u)).encode) := by
  have n := h.fst.len
  have a : SP E (fun u ↦ .mat (Matrix.of (fun i : Fin (M u) ↦ priceUnits i))) :=
    n.vec fun D l hi ↦ singleQ (n.pull l) hi (.oneQ D)
  have A := consRow (clearProgram h) (stackQ (minusRows a) a)
  have b := ((factors h).mulQ ht.castQ).consQ
    (appendQ (zeroVector n) (n.vector (x := fun u ↦ (1 : Query (M u))) fun D _ _ ↦ Run.oneQ D))
  refine n.both ((A.congr (fun i ↦ congrArg Value.mat (priceLP_matrix (v i) (t i)).symm)).both
    ((b.congr (fun i ↦ congrArg Value.rats (priceLP_rhs (v i) (t i)).symm)).both
      (Q := fun _ _ ↦ True) ?_))
  exact n.vec fun _ _ hi ↦ hi

end Margin.Code
end GroupOptimization.TrimodularIP
