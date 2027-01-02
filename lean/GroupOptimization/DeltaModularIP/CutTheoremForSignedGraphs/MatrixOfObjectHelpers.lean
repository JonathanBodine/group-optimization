import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

section

variable [Field K]

theorem matrixOfObject_aux_mul {M : Type} [AddCommGroup M] [Module K M]
    (pr : (I → K) →ₗ[K] M) (A : Matrix I (Fin 2) K) (N : Matrix (Fin 2) (Fin 2) K)
    (i : Fin 2) : pr ((A * N).col i) = ∑ j, N j i • pr (A.col j) := by
  have h : (A * N).col i = ∑ j, N j i • A.col j := by
    ext
    simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
  rw [h,map_sum]
  simp only [map_smul]

theorem matrixOfObject_aux_lift [Fintype I] (Y : Matrix I I K)
    (P Q : Matrix I (Fin 2) K) (M : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ i, (Q - P * M).col i ∈ Equality.space Y) :
    ∃ U : Matrix I (Fin 2) K, Q = P * M + Y * U := by
  choose u hu using h
  refine ⟨Matrix.of (fun i j ↦ u j i),?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  ext i j
  exact (congrFun (hu j) i).symm

theorem matrixOfObject_aux_count {M : Type} [AddCommGroup M] [Module K M]
    [Fintype J] (v : J × Fin 2 → M) (ind : LinearIndependent K v)
    (D : J → Matrix (Fin 2) (Fin 2) K) (S : Submodule K M) [Module.Finite K S]
    (mem : ∀ o i, ∑ j, D o j i • v (o,j) ∈ S) :
    {o | D o ≠ 0}.ncard ≤ finrank K S := by
  let T := {o | D o ≠ 0}
  have nonzero (o : T) : ∃ j i, D o.val j i ≠ 0 := by
    by_contra! h
    exact o.property (Matrix.ext h)
  choose j i nz using nonzero
  let w (o : T) := ∑ k, D o.val k (i o) • v (o.val,k)
  have li : LinearIndependent K w := by
    apply linearIndependent_iff_notMem_span.mpr
    intro o m
    obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem
      (linearIndependent_iff_notMem_span.mp ind (o.val,j o))
    have z (p : J) (k) (ne : (p,k) ≠ (o.val,j o)) : f (v (p,k)) = 0 :=
      LinearMap.mem_ker.mp (ker (Submodule.subset_span ⟨_,⟨Set.mem_univ _,ne⟩,rfl⟩))
    have outside : Submodule.span K (w '' (Set.univ \ {o})) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      apply Submodule.sum_mem
      intro k _
      exact (LinearMap.ker f).smul_mem _ (LinearMap.mem_ker.mpr
        (z _ _ (fun h ↦ hp.2 (Subtype.ext (Prod.mk.inj h).1))))
    have eq := LinearMap.mem_ker.mp (outside m)
    unfold w at eq
    rw [map_sum,Finset.sum_eq_single (j o)] at eq
    · rw [map_smul,smul_eq_mul] at eq
      exact mul_ne_zero (nz o) hf eq
    · intro k _ ne
      rw [map_smul,z _ _ (fun h ↦ ne (Prod.mk.inj h).2),smul_zero]
    · simp
  have le : Submodule.span K (Set.range w) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨o,rfl⟩; exact mem _ _)
  have card := Submodule.finrank_mono le
  rw [finrank_span_eq_card li] at card
  simpa [Set.ncard,Set.encard,T] using card

end
end GroupOptimization.DeltaModularIP.Cut
end
