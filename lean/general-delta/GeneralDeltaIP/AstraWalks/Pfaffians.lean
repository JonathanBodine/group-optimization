import GeneralDeltaIP.AstraWalks.Alternating
import GeneralDeltaIP.AstraWalks.Schur

/-! # Determinant covariance and block identities -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K I J G : Type} [Field K]

variable [Fintype I] [DecidableEq I] [CharZero K]

def bilinear (M : Matrix I I K) : (I → K) →ₗ[K] (I → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ x ⬝ᵥ M *ᵥ y)
    (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct])
    (by intros; simp [mulVec_add,dotProduct_add])
    (by intros; simp [mulVec_smul,dotProduct_smul])

theorem conjugate_pf (M U : Matrix I I K) (L : List I) (sk : Mᵀ = -M)
    (nd : L.Nodup) (all : ∀ i, i ∈ L) :
    pf (fun i j ↦ (Uᵀ * M * U) i j) L = U.det * pf (fun i j ↦ M i j) L := by
  have h : Skew (pairing (bilinear M)) := by
    intro x y
    change x ⬝ᵥ M *ᵥ y = -(y ⬝ᵥ M *ᵥ x)
    rw [dotProduct_mulVec,← mulVec_transpose,sk,neg_mulVec,neg_dotProduct,dotProduct_comm]
  obtain ⟨F,e⟩ := alternate h nd all
  let b := Pi.basisFun K I
  have d : b.det U.col = U.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have c := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b F) U.col
  rw [_root_.smul_apply,smul_eq_mul,d,mul_comm,e,e,pf_map,pf_map] at c
  have k (i j) : pairing (bilinear M) (b i) (b j) = M i j := by
    simp [pairing,b,bilinear]
  simp only [k] at c
  rw [Matrix.mul_assoc]
  exact c

theorem pfaffians : Pfaffians := by
  intro K _ _
  exact ⟨fun M U ↦ conjugate_pf M U,fun M ↦ wickProduct (fun i j ↦ M i j),fun T F ↦ schur T F⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
