import GeneralDeltaChallenges.AstraHostSystem
import GeneralDeltaIP.Binary.Duality

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open Polyhedra

/-! # Kernel and row space of the assembled system -/

open Function

variable {v t : ℕ} {p n : Fin t → ℕ}

theorem diag_vec (M : ∀ i, Mat ℤ (p i) (n i)) (x : Labels n → ℚ) :
    overQ (diagonalBlocks M) *ᵥ x = 0 ↔ ∀ i, overQ (M i) *ᵥ (fun j ↦ x ⟨i,j⟩) = 0 := by
  have eq (i j) : (overQ (diagonalBlocks M) *ᵥ x) ⟨i,j⟩ =
      (overQ (M i) *ᵥ (fun k ↦ x ⟨i,k⟩)) j := by
    rw [mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [diagonalBlocks,mulVec,dotProduct,overQ]
    intro l _ ne
    simp [diagonalBlocks,overQ,ne.symm]
  exact ⟨fun e i ↦ funext fun j ↦ (eq i j).symm.trans (congrFun e _),
    fun h ↦ funext fun ⟨i,j⟩ ↦ (eq i j).trans (congrFun (h i) j)⟩

theorem shared_vec (P : ∀ i, Mat ℤ v (n i)) (x : Labels n → ℚ) :
    overQ (sharedRows P) *ᵥ x = ∑ i, overQ (P i) *ᵥ (fun k ↦ x ⟨i,k⟩) := by
  ext j
  rw [Finset.sum_apply,mulVec,dotProduct,Fintype.sum_sigma]
  rfl

theorem rows_zero {I J K : Type} [Fintype K] (M : Matrix I K ℤ) (P : Matrix J K ℤ)
    (x : K → ℚ) : overQ (M.fromRows P) *ᵥ x = 0 ↔
      overQ M *ᵥ x = 0 ∧ overQ P *ᵥ x = 0 := by
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i),funext fun j ↦ congrFun h (.inr j)⟩,
    fun ⟨a,b⟩ ↦ funext (Sum.rec (fun i ↦ congrFun a i) (fun j ↦ congrFun b j))⟩

theorem dual_rows {I J : Type} [Fintype J] (M : Matrix I J ℤ) (x : J → ℚ) :
    x ∈ Binary.dual (rationalRows M) ↔ overQ M *ᵥ x = 0 := by
  rw [Binary.mem_dual]
  constructor
  · intro h
    exact funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  intro h
  have le : rationalRows M ≤ LinearMap.ker ((dotProductBilin ℚ ℚ).flip x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun h i)
  exact fun y e ↦ LinearMap.mem_ker.mp (le e)

namespace System

variable (S : System) (F : S.Replacements)

theorem kernel (tr : ∀ i, (F i).Transfers (S.B i)) (x : S.E → ℚ) :
    overQ S.original *ᵥ x = 0 ↔ overQ (S.result F) *ᵥ S.extend F x = 0 := by
  rw [original,result,rows_zero,rows_zero,rows_zero,diag_vec,diag_vec,diag_vec,
    shared_vec,shared_vec]
  let y := fun i j ↦ x ⟨i,j⟩
  have eq (h : ∀ i, overQ (S.B i).M *ᵥ y i = 0) :
      (∑ i, overQ (F i).P *ᵥ (fun j ↦ S.extend F x ⟨i,j⟩)) =
      ∑ i, overQ (S.B i).P *ᵥ y i :=
    Finset.sum_congr rfl fun i _ ↦ (tr i (y i)).2 (h i)
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun i ↦ ((tr i (y i)).1.mpr (h i)).1,fun i ↦ ((tr i (y i)).1.mpr (h i)).2,
      (eq h).trans g⟩
  rintro ⟨a,b,c⟩
  have h := fun i ↦ (tr i (y i)).1.mp ⟨a i,b i⟩
  exact ⟨h,(eq h).symm.trans c⟩

end System

/-! # Restriction to the original column set -/

namespace System

variable (S : System) (F : S.Replacements) (h : ∀ i, (S.B i).n ≤ (F i).e)

theorem incl_inj : Function.Injective (S.incl F h) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ e
  have u : i = a := congrArg Sigma.fst e
  subst a
  have v : j.val = b.val := congrArg (fun l : S.cols F ↦ l.2.val) e
  rw [Fin.ext v]

theorem reads (x : S.E → ℚ) (i : S.E) : S.extend F x (S.incl F h i) = x i := by
  rcases i with ⟨i,j⟩
  simp [extend,incl,Family.zeroExtend]

theorem outside (x : S.E → ℚ) (i) (u : i ∉ Set.range (S.incl F h)) : S.extend F x i = 0 := by
  rcases i with ⟨i,j⟩
  change Family.zeroExtend _ _ j = 0
  unfold Family.zeroExtend
  split
  · rename_i a
    exact (u ⟨⟨i,⟨_,a⟩⟩,rfl⟩).elim
  rfl

theorem dot (x : S.E → ℚ) (y : S.cols F → ℚ) :
    S.restrict F h y ⬝ᵥ x = y ⬝ᵥ S.extend F x := by
  refine Fintype.sum_of_injective _ (S.incl_inj F h) _ _
    (fun i u ↦ ?_) (fun i ↦ ?_)
  · rw [S.outside F h x _ u,mul_zero]
  rw [S.reads F h x]
  rfl

theorem restriction (tr : ∀ i, (F i).Transfers (S.B i)) : rationalRows S.original =
    (rationalRows (S.result F)).map (S.restrict F h) := by
  have e : Binary.dual (rationalRows S.original) =
      Binary.dual ((rationalRows (S.result F)).map (S.restrict F h)) := by
    ext x
    rw [dual_rows,S.kernel F tr,← dual_rows,Binary.mem_dual,Binary.mem_dual]
    constructor
    · rintro a _ ⟨y,hy,rfl⟩
      rw [S.dot F h]
      exact a y hy
    intro a y hy
    rw [← S.dot F h]
    exact a _ (Submodule.mem_map_of_mem hy)
  simpa using congrArg Binary.dual e

theorem correct (v : ∀ i, (F i).Valid (S.B i)) (tr : ∀ i, (F i).Transfers (S.B i)) :
    S.Correct F := by
  have le := fun i ↦ (v i).extendsCols
  have eq := S.restriction F le tr
  exact ⟨v,tr,S.incl_inj F le,
    fun x ↦ ⟨funext (S.reads F le x),S.outside F le x⟩,S.kernel F tr,eq,congrArg Cap.rho eq⟩

end System

end GroupOptimization.GeneralDeltaIP.Astra.Host
