import GeneralDeltaChallenges.MarkGraph
import GroupOptimization.Matroid.TutteGraphic

/-! # Binary representations with the original column labels

Number the labels temporarily to apply the binary cut and dual kernel
identity. On returning to the original labels each graphic representation
has precisely the binary differences of vertex potentials as its row space.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Classification

open Matrix Set BinaryMatroids GraphicMatroids
open scoped Classical

variable {ι : Type} {r s : ℕ} {M : Matroid ι}
    {A : Matrix (Fin r) ι (ZMod 2)} {B : Matrix (Fin s) ι (ZMod 2)}

theorem relabel {κ : Type} (q : κ ≃ ι) (ground : M.E = univ) (rep : Represents A M) :
    Represents (A.submatrix id q) (M.mapEquiv q.symm) := by
  intro X _
  rw [Matroid.mapEquiv_indep_iff,Equiv.symm_symm,rep _ (ground.symm ▸ subset_univ _)]
  exact (linearIndepOn_equiv q).symm

variable [Fintype ι]

theorem cut_eq_kernel (ground : M.E = univ) (rep : Represents A M)
    (opp : Represents B M.dual) :
    LinearMap.range A.vecMulLinear = LinearMap.ker B.mulVecLin := by
  let q := (Fintype.equivFin ι).symm
  have hg : (M.mapEquiv q.symm).E = univ := by
    rw [Matroid.mapEquiv_ground_eq,ground,image_univ,q.symm.surjective.range_eq]
  have hb := relabel q (show M.dual.E = univ from ground) opp
  rw [← show (M.mapEquiv q.symm).dual = M.dual.mapEquiv q.symm from
    Matroid.map_dual (hf := q.symm.injective.injOn)] at hb
  have eq := binary_cut_eq_dual_kernel hg (relabel q ground rep) hb
  ext x
  have test : x ∘ q ∈ LinearMap.range (A.submatrix id q).vecMulLinear ↔
      x ∈ LinearMap.ker B.mulVecLin := by
    rw [eq,LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,
      submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    rfl
  rw [← test]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,rfl⟩
  rintro ⟨u,hu⟩
  refine ⟨u,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := q.surjective j
  exact congrFun hu i

/-- Two binary representations of the same full-ground matroid have
identical labelled row spaces, even with redundant rows. -/
theorem same_rows (ground : M.E = univ) (rep : Represents A M)
    (rep' : Represents B M) :
    LinearMap.range A.vecMulLinear = LinearMap.range B.vecMulLinear := by
  obtain ⟨_,_,opp⟩ := binary_dual (M := M) ⟨r,A,rep⟩
  exact (cut_eq_kernel ground rep opp).trans (cut_eq_kernel ground rep' opp).symm

theorem endpoint_matrix (ground : M.E = univ) (graphic : Graphic M) :
    ∃ (v : ℕ) (G : Ends ι (Fin v)) (D : Matrix (Fin v) ι (ZMod 2)),
      Represents D M ∧ LinearMap.range D.vecMulLinear = tension G := by
  obtain ⟨v,D,rep,ends⟩ := (graphic_iff_endpoint_rep M).mp graphic
  choose a b hab using fun j ↦ ends j (ground.symm ▸ mem_univ _)
  let G : Ends ι (Fin v) := ⟨a,b⟩
  have eq : D.vecMulLinear = G.diff := by
    apply LinearMap.ext
    intro t
    funext j
    change t ⬝ᵥ D.col j = t (b j) - t (a j)
    rw [hab j]
    simp only [dotProduct,endCol,mul_sub,Finset.sum_sub_distrib,mul_ite]
    simp
  exact ⟨v,G,D,rep,congrArg LinearMap.range eq⟩

end GroupOptimization.GeneralDeltaIP.Mark.Classification
