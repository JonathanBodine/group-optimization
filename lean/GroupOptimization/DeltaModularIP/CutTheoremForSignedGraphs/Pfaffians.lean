import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.PfaffiansHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow

private theorem pfaffians_aux_block [Field K] [Fintype I] [LinearOrder I]
    (M : Matrix I I K) (S T : Finset I) (cover : S ∪ T = Finset.univ)
    (ord : ∀ i ∈ S, ∀ j ∈ T, i < j) (h : block M S T = 0) :
    Pf M = Pf (block M S S) * Pf (block M T T) := by
  let b := fun i j ↦ M i j
  have sub (U : Finset I) : Pf (block M U U) = Wick.pf b (U.sort (· ≤ ·)) := by
    let f : U ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
    have eq : Finset.univ.map f = U := by ext; simp [f]
    have he := Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·) (fun _ _ _ _ ↦ Iff.rfl)
    rw [eq] at he
    rw [pfaffians_aux_wick,← he,Wick.pf_map]
    rfl
  have eq : (Finset.univ : Finset I).sort (· ≤ ·) = S.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
    apply Finset.univ.sortedLT_sort.eq_of_mem_iff
    · exact List.sortedLT_append.mpr ⟨S.sortedLT_sort,T.sortedLT_sort,fun i hi j hj ↦
        ord i ((Finset.mem_sort _).mp hi) j ((Finset.mem_sort _).mp hj)⟩
    · intro i
      simp only [List.mem_append,Finset.mem_sort,← Finset.mem_union,cover]
  rw [pfaffians_aux_wick,eq,sub,sub]
  apply Wick.wickProduct
  intro i hi j hj
  exact congrArg (fun A ↦ A ⟨i,(Finset.mem_sort _).mp hi⟩ ⟨j,(Finset.mem_sort _).mp hj⟩) h

/-- Lemma I.5 (Pfaffians). Congruence multiplies the Pfaffian by the
determinant. Ordered diagonal blocks give a product, as do an invertible
initial block T and its Schur complement Fᵀ T⁻¹ F when the last block vanishes. -/
theorem pfaffians [Field K] [CharZero K] [Fintype I] [LinearOrder I]
    (M : Matrix I I K) (hM : Mᵀ = -M) (q : ℕ) (hI : Fintype.card I = 2 * q) :
    (∀ «Π» : Matrix I I K, Pf («Π»ᵀ * M * «Π») = «Π».det * Pf M) ∧
    ∀ I₁ I₂ : Finset I, I₁ ∪ I₂ = Finset.univ → (∀ i ∈ I₁, ∀ j ∈ I₂, i < j) →
      let T := block M I₁ I₁
      let F := block M I₁ I₂
      (F = 0 → Pf M = Pf T * Pf (block M I₂ I₂)) ∧
      (T.det ≠ 0 → block M I₂ I₂ = 0 → Pf M = Pf T * Pf (Fᵀ * T⁻¹ * F)) := by
  obtain ⟨A,hA⟩ := pfaffians_aux_alt (I := I) M hM
  have cong (C : Matrix I I K) : Pf (Cᵀ * M * C) = C.det * Pf M := by
    have base : A (Pi.basisFun K I) = Pf M := by
      have eq : (Pi.basisFun K I : I → I → K) = (1 : Matrix I I K).col := by
        ext i j
        simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
      rw [eq,hA,transpose_one,one_mul,mul_one]
    have eq := DFunLike.congr_fun (A.eq_smul_basis_det (Pi.basisFun K I)) C.col
    rw [_root_.smul_apply,Pi.basisFun_det_apply,base,hA,smul_eq_mul,
      show Matrix.of C.col = Cᵀ from rfl, det_transpose,mul_comm (Pf M)] at eq
    exact eq
  refine ⟨cong,?_⟩
  intro S T cover ord U F
  refine ⟨pfaffians_aux_block M S T cover ord,?_⟩
  intro unit zero
  let f : S ⊕ T → I := Sum.elim Subtype.val Subtype.val
  have bij : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact ((ord _ i.property _ j.property).ne he).elim
      · exact ((ord _ j.property _ i.property).ne' he).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    · intro i
      rcases Finset.mem_union.mp (show i ∈ S ∪ T by simp [cover]) with h|h
      · exact ⟨.inl ⟨i,h⟩,rfl⟩
      · exact ⟨.inr ⟨i,h⟩,rfl⟩
  let e := Equiv.ofBijective f bij
  let B : Matrix (S ⊕ T) (S ⊕ T) K := fromBlocks 1 (-(U⁻¹ * F)) 0 1
  let C := B.submatrix e.symm e.symm
  have dc : C.det = 1 := by
    rw [show C = B.submatrix e.symm e.symm from rfl,det_submatrix_equiv_self]
    simp [B]
  have ec : C.submatrix e e = B := by ext; simp [C]
  have em : M.submatrix e e = fromBlocks U F (-Fᵀ) 0 := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact congrArg (fun A : Matrix I I K ↦ A j.val i.val) hM
    · exact congrArg (fun A ↦ A i j) zero
  let N := Cᵀ * M * C
  have en : N.submatrix e e = fromBlocks U 0 ((-(U⁻¹ * F))ᵀ * U + -Fᵀ)
      (Fᵀ * U⁻¹ * F) := by
    have cancel : U * (U⁻¹ * F) = F := by
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr unit),Matrix.one_mul]
    unfold N
    rw [Matrix.mul_assoc,← submatrix_mul_equiv _ _ e e e,← transpose_submatrix,
      ← submatrix_mul_equiv M C e e e,ec,em]
    simp [B,fromBlocks_multiply,fromBlocks_transpose,cancel,← Matrix.mul_assoc]
  have upper : block N S T = 0 := by
    ext i j
    exact congrArg (fun A ↦ A (.inl i) (.inr j)) en
  have left : block N S S = U := by
    ext i j
    exact congrArg (fun A ↦ A (.inl i) (.inl j)) en
  have right : block N T T = Fᵀ * U⁻¹ * F := by
    ext i j
    exact congrArg (fun A ↦ A (.inr i) (.inr j)) en
  have result := pfaffians_aux_block N S T cover ord upper
  rw [left,right,show Pf N = Pf M by rw [show N = Cᵀ * M * C from rfl,cong,dc,one_mul]] at result
  exact result

end GroupOptimization.DeltaModularIP.Cut
end
