import GeneralDeltaIP.AstraRegular.Lower
import Mathlib.Data.List.Sublists

/-! # A small exact checker for maximal minors -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Cofactor

open Matrix Cap Finset Function

def alternating (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => alternating f n + if n % 2 = 0 then f n else -f n

theorem alternating_eq (f : ℕ → ℤ) (n : ℕ) :
    alternating f n = ∑ i : Fin n, (-1 : ℤ)^i.val * f i.val := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    rw [alternating,ih,Fin.sum_univ_castSucc,Fin.val_last,neg_one_pow_eq_ite]
    simp [Nat.even_iff]

variable {E : Type} [Inhabited E] {n : ℕ}

def laplace : {n : ℕ} → Matrix (Fin n) E ℤ → List E → ℤ
  | 0,_,_ => 1
  | n+1,A,x => alternating (fun j ↦
      let a := A 0 (x[j]?.getD default)
      if a = 0 then 0 else a * laplace (A.submatrix Fin.succ id) (x.eraseIdx j)) (n+1)

theorem laplace_eq (A : Matrix (Fin n) E ℤ) (x : List E) (h : x.length = n) :
    laplace A x = (A.submatrix id (fun j : Fin n ↦ x[j.val]'(by omega))).det := by
  induction n generalizing x with
  | zero => simp [laplace]
  | succ n ih =>
    rw [laplace,alternating_eq,det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    rw [List.getElem?_eq_getElem (show j.val < x.length by omega),Option.getD_some]
    have e : (x.eraseIdx j.val).length = n := by
      rw [List.length_eraseIdx_of_lt (by omega),h]; rfl
    have cols (k : Fin n) : (x.eraseIdx j.val)[k.val]'(by omega) =
        x[(j.succAbove k).val]'(by omega) := by
      rw [List.getElem_eraseIdx]
      by_cases lt : k.val < j.val
      · simp [lt,Fin.succAbove_of_castSucc_lt j k lt]
      · simp [lt,Fin.succAbove_of_le_castSucc j k (le_of_not_gt lt)]
    dsimp
    rw [ih _ _ e,funext cols]
    split
    · rename_i z
      simp [z]
    exact (mul_assoc _ _ _).symm

def valid (A : Matrix (Fin n) E ℤ) (xs : List E) (D : ℕ) : Bool :=
  (xs.sublistsLen n).all fun x ↦ decide ((laplace A x).natAbs ≤ D)

theorem bound (A : Matrix (Fin n) E ℤ) (xs : List E) (all : ∀ x, x ∈ xs) (D : ℕ)
    (ok : valid A xs D = true) (I : Fin n → E) : magnitude A I ≤ D := by
  by_cases inj : Injective I
  · obtain ⟨x,perm,sub⟩ := List.subperm_of_subset (List.nodup_ofFn.mpr inj)
      (show List.ofFn I ⊆ xs from fun i _ ↦ all i)
    have len : x.length = n := perm.length_eq.trans List.length_ofFn
    let J := fun j : Fin n ↦ x[j.val]'(by omega)
    have matchI (i : Fin n) : ∃ j, J j = I i := by
      obtain ⟨j,eq⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
      exact ⟨j.cast len,eq⟩
    choose f hf using matchI
    have fi : Injective f := fun i j eq ↦ inj (by rw [← hf i,← hf j,eq])
    let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp fi)
    have h : (laplace A x).natAbs ≤ D := of_decide_eq_true
      (List.all_eq_true.mp ok _ (List.mem_sublistsLen.mpr ⟨sub,len⟩))
    rw [laplace_eq A x len] at h
    have eq : A.submatrix id I = (A.submatrix id J).submatrix (Equiv.refl _) e := by
      ext i j
      exact congrArg (A i) (hf j).symm
    rw [magnitude,eq,← Int.natAbs_abs,abs_det_submatrix_equiv_equiv,Int.natAbs_abs]
    exact h
  unfold Injective at inj
  push Not at inj
  obtain ⟨i,j,eq,ne⟩ := inj
  rw [magnitude,det_zero_of_column_eq ne (fun k ↦ congrArg (A k) eq)]
  exact Nat.zero_le _

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Cofactor
