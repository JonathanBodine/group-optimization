import GeneralDeltaIP.AstraDisk.Presentation
import GeneralDeltaIP.Paper3.BoundaryBasis
import GeneralDeltaIP.Paper3.BoundaryInterpolation
import GeneralDeltaIP.InterpolationChart.Results
import GeneralDeltaIP.RepairUniform.Results

/-! # The physical row space, chart solution and repair for all bases -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Matrix Binary Relations Block PairRepair Interpolation CyclicTest
open scoped Classical

variable {E M L : Type} [Fintype E] [Fintype M] [Fintype L]
  {Q : Relations.Rel E M} {R : Matrix L E (ZMod 2)} {N : Matrix L M (ZMod 2)}
  {Y : Bits E →ₗ[ZMod 2] Bits M}

omit [Fintype E] [Fintype M] in
lemma display_matrix (eq : Y.comp R.vecMulLinear = N.vecMulLinear) (y : Bits E) (v : Bits M) :
    Sum.elim y v ∈ display (LinearMap.range R.vecMulLinear) Y ↔ ∃ z, y = z ᵥ* R ∧ v = z ᵥ* N := by
  rw [(displaySpec _ _).2.2.2]
  change y ∈ LinearMap.range R.vecMulLinear ∧ v = Y y ↔ _
  have ev (z) : Y (z ᵥ* R) = z ᵥ* N := DFunLike.congr_fun eq z
  constructor
  · rintro ⟨⟨z,rfl⟩,rfl⟩
    exact ⟨z,rfl,ev z⟩
  rintro ⟨z,rfl,rfl⟩
  exact ⟨⟨z,rfl⟩,(ev z).symm⟩

lemma sum_dot (u x : Bits E) (v y : Bits M) :
    Sum.elim u v ⬝ᵥ Sum.elim x y = u ⬝ᵥ x + v ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type]

lemma presents.display_eq (spec : presents Q R N) (eq : Y.comp R.vecMulLinear = N.vecMulLinear) :
    dual Q = display (LinearMap.range R.vecMulLinear) Y := by
  let D := display (LinearMap.range R.vecMulLinear) Y
  have test (w : Bits E) (a : Bits M) :
      Sum.elim w a ∈ Q ↔ Sum.elim w a ∈ dual D := by
    rw [spec,mem_dual]
    constructor
    · intro h y hy
      rw [← splitValue y] at hy ⊢
      obtain ⟨z,hu,hv⟩ := (display_matrix eq _ _).mp hy
      rw [hu,hv,sum_dot,← dotProduct_mulVec,← dotProduct_mulVec,h,CharTwo.add_self_eq_zero]
    intro h
    funext i
    let z : Bits L := Pi.single i 1
    have row := h _ ((display_matrix eq _ _).mpr ⟨z,rfl,rfl⟩)
    rw [sum_dot,← dotProduct_mulVec,← dotProduct_mulVec] at row
    simp only [z,single_dotProduct,one_mul] at row
    exact (show ∀ a b : ZMod 2, a+b = 0 → a = b by decide) _ _ row
  have h : Q = dual D := by
    ext y
    rw [← splitValue y]
    exact test _ _
  rw [h,dual_dual]

lemma presents.charts (spec : presents Q R N) (shift : translation Q)
    (eq : Y.comp R.vecMulLinear = N.vecMulLinear) : vertexCoordinates Q R N Y := by
  have d := spec.display_eq eq
  have even := (coeffBasics Q univ).2.1 shift
  simp only [coeff,compl_univ,image_empty,cut_empty] at even
  refine ⟨eq,fun y v ↦ by rw [d,display_matrix eq],d,even,?_,?_⟩
  · intro I v coord w pins a
    rw [spec]
    exact Paper.S3.Boundary.solve eq coord pins a
  intro c low
  rw [d] at even ⊢
  exact tableRepair _ _ (displaySpec _ _).1 even ((chartTable _ _ _).mpr low)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
