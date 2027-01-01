import GeneralDeltaChallenges.AstraStarsCenter
import GeneralDeltaIP.AstraStars.Reading
import GroupOptimization.TU.RankWitness

/-! # Recovering the R10 labels of the certified matrix display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open GroupSFM.Machine Binary PortChart Paper.S4 Paper.S4.Center
open Paper.S4.Pruning (Tree)
open scoped Classical

variable {e n m k : ℕ}

open Matrix Module Classify GroupConstrainedIP
open BinaryMatroids
open private signedDecomposition_aux_simple signedDecomposition_aux_ontoClasses
  signedDecomposition_aux_classOf signedDecomposition_aux_expand
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition

variable {r : ℕ} {A : Matrix (Fin r) (Fin n) Bin} {M : Matroid (Fin n)}

theorem ker_cycle (hM : M.E = Set.univ) (hA : Represents A M) (x : Fin n → Bin) :
    x ∈ Binary.dual (BinaryCode.space A) ↔ IsCycle M {i | x i ≠ 0} := by
  have eq : x ∈ Binary.dual (BinaryCode.space A) ↔ A *ᵥ x = 0 := by
    constructor
    · intro h
      exact funext fun i ↦ Binary.mem_dual.mp h _ (Submodule.subset_span ⟨i,rfl⟩)
    intro h
    apply Binary.mem_dual.mpr
    intro y hy
    obtain ⟨t,rfl⟩ := (BinaryCode.mem_space_iff _ _).mp hy
    rw [← dotProduct_mulVec,h,dotProduct_zero]
  rw [eq,binaryCycles _ _ _ hA,and_iff_right (by rw [hM]; exact Set.subset_univ _)]
  apply Eq.to_iff
  congr 1
  rw [mulVec_eq_sum]
  rw [← Finset.sum_subset (Finset.subset_univ ({i | x i ≠ 0} : Set _).toFinset)
    (f := fun i ↦ MulOpposite.op (x i) • Aᵀ i) (by intro i _ hi; simp [show x i = 0 by simpa using hi])]
  exact Finset.sum_congr (by ext; simp) fun i hi ↦ by
    have one : x i = 1 := (by decide : ∀ a : Bin, a ≠ 0 → a = 1) _ (by simpa using hi)
    simp [one,Matrix.col]

theorem copy_eq (A : Matrix (Fin r) (Fin n) Bin) (g : Fin m → Fin n) :
    BinaryCode.space (A.submatrix id g) = Replication.copies (BinaryCode.space A) g := by
  ext x
  rw [BinaryCode.mem_space_iff]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,(BinaryCode.mem_space_iff ..).mpr ⟨c,rfl⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨c,rfl⟩ := (BinaryCode.mem_space_iff ..).mp hy
  exact ⟨c,rfl⟩

theorem ten_rank : finrank Bin (BinaryCode.space ten) = 5 := by
  obtain ⟨R,⟨hR,hA⟩,_⟩ := exists_column_matroid ten Set.univ
  have h : IsR10 R := ⟨hR,hA⟩
  have rank := (exceptionalModels.2.2.1 R h).2.1
  rw [rank_columns hA Set.Subset.rfl,hR,Set.image_univ] at rank
  rw [BinaryCode.space,← Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_cols]
  exact rank

theorem ten_space (hM : M.E = Set.univ) (hA : Represents A M)
    (h : Decomposition.IsR10Copy M) :
    ∃ f : Fin n ≃ Fin 10, BinaryCode.space A = Replication.copies (BinaryCode.space ten) f := by
  obtain ⟨R,l,r10,rfl⟩ := h
  have all : Function.Surjective l := by
    rw [Matroid.mapEmbedding_ground_eq,r10.1,Set.image_univ] at hM
    exact Set.range_eq_univ.mp hM
  let f := (Equiv.ofBijective l ⟨l.injective,all⟩).symm
  refine ⟨f,?_⟩
  let B := ten.submatrix id f
  obtain ⟨N,⟨hN,rep⟩,_⟩ := exists_column_matroid B Set.univ
  have same : R.mapEmbedding l = N := by
    apply Matroid.ext_indep (hM.trans hN.symm)
    intro X _
    let Y := f '' X
    have sub : Y ⊆ R.E := r10.1.symm ▸ Set.subset_univ _
    have eq : l '' Y = X := by
      change f.symm '' (f '' X) = X
      rw [Equiv.symm_image_image]
    have left : BinaryMatroids.rank (R.mapEmbedding l) X = BinaryMatroids.rank R Y := by
      rw [← eq]
      exact congrArg ENat.toNat (R.eRk_map l.injective.injOn sub)
    rw [indep_iff_rank,indep_iff_rank,left,rank_columns r10.2 sub,
      rank_columns rep (hN.symm ▸ Set.subset_univ _)]
    unfold Y
    rw [Set.image_image]
    rfl
  rw [← copy_eq]
  apply_fun Binary.dual using fun U V h ↦ by simpa using congrArg Binary.dual h
  ext x
  rw [ker_cycle hM hA, same]
  exact (ker_cycle hN rep x).symm

theorem display_cases {D : Matrix (Fin r) (Fin n) ℤ} (B : Matrix (Fin r) (Fin n) ℤ)
    (eq : Resign.modTwo D = Resign.modTwo B)
    (cert : Classify.certificate (signedDecomposition_aux_simple B)) :
    (∀ x ∈ Binary.rowSpace D, ∀ i j, x i = x j) ∨ parallel Set.univ (Binary.rowSpace D) := by
  let U := Resign.modTwo (signedDecomposition_aux_simple B)
  let g := signedDecomposition_aux_classOf B
  have span : Binary.rowSpace D = Replication.copies (BinaryCode.space U) g := by
    change BinaryCode.space (Resign.modTwo D) = _
    rw [eq,← signedDecomposition_aux_expand B,← copy_eq]
    rfl
  rw [span]
  rcases cert with small|⟨M,hM,rep,h⟩
  · left
    rintro _ ⟨y,_,rfl⟩ i j
    exact congrArg y (show g i = g j from Fin.ext (by omega))
  right
  obtain ⟨f,he⟩ := ten_space hM rep h
  rw [show BinaryCode.space U = _ from he]
  refine ⟨f ∘ g,fun a ↦ ?_,fun x ↦ ?_⟩
  · obtain ⟨i,hi⟩ := signedDecomposition_aux_ontoClasses B (f.symm a)
    exact ⟨i,Set.mem_univ _,(congrArg f hi).trans (f.apply_symm_apply _)⟩
  simp only [Set.indicator_univ]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
