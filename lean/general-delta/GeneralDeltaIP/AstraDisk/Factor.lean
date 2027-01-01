import GeneralDeltaIP.AstraDisk.Coordinates
import GeneralDeltaIP.InterpolationCoordinates.Results
import GeneralDeltaIP.InterpolationTranspose.Results
import GeneralDeltaIP.CyclicOrder.Results

/-! # Factoring the right-hand matrix through gap incidence -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Matrix Binary Relations Block PairRepair Interpolation CyclicTest
open scoped Classical

variable {E M L : Type} [Fintype E] [Fintype M] [Fintype L]
  {Q : Relations.Rel E M} {R : Matrix L E (ZMod 2)} {N : Matrix L M (ZMod 2)}
  {Y : Bits E →ₗ[ZMod 2] Bits M}

omit [Fintype E] [Fintype M] in
lemma transposeFactor (F : Bits L →ₗ[ZMod 2] Bits M) :
    F = (LinearMap.toMatrix' F)ᵀ.vecMulLinear := by
  apply LinearMap.ext
  intro x
  rw [vecMulLinear_apply,vecMul_transpose,LinearMap.toMatrix'_mulVec]

theorem freeCoordinates : FreeCoordinates := by
  constructor
  · intro E M L _ _ _ Q R free shift independent ker
    refine ⟨uniquePresentation free ker,?_⟩
    intro N spec
    obtain ⟨Y,h⟩ := Paper.S3.Boundary.coordinatesExist R N independent
    exact ⟨spec.zero shift,Y,spec.charts shift h⟩
  intro E L _ _ n Q R N Y free shift spec coord
  obtain ⟨U,hU⟩ := putCoordinates Q (cyclic n) (derivative n) (cyclicTranspose n).1
    (cyclicReading n).2.1 (cycleLaws n).1 shift free
  have d := coord.2.2.1
  have dom : domain (dual Q) = LinearMap.range R.vecMulLinear := by
    rw [d]
    exact (displaySpec _ _).2.1
  rw [dom] at hU
  have matchRows (y) (hy : y ∈ LinearMap.range R.vecMulLinear) :
      Y y = derivative n (U y) := by
    have mem : Sum.elim y (Y y) ∈ display (LinearMap.range R.vecMulLinear) Y :=
      ((displaySpec _ _).2.2.2 _).mpr ⟨hy,rfl⟩
    rw [← d,hU.2.2] at mem
    exact (((displaySpec _ _).2.2.2 _).mp mem).2
  let H := (LinearMap.toMatrix' (U.comp R.vecMulLinear))ᵀ
  have lift : U.comp R.vecMulLinear = H.vecMulLinear := transposeFactor _
  have factor : N = H * LinearMap.toMatrix' (cyclic n) := by
    have same (z : Bits L) : z ᵥ* N = z ᵥ* (H * LinearMap.toMatrix' (cyclic n)) := by
      have a : Y (z ᵥ* R) = z ᵥ* N := DFunLike.congr_fun coord.1 z
      have b : U (z ᵥ* R) = z ᵥ* H := DFunLike.congr_fun lift z
      rw [← a,matchRows (z ᵥ* R) ⟨z,rfl⟩,b,← vecMul_vecMul]
      rfl
    ext i j
    simpa using congrFun (same (Pi.single i 1)) j
  refine ⟨H,U,factor,?_,lift,hU,fun _ _ h _ hi ↦ matchRows _ (h.2 _ hi).1⟩
  intro w a
  rw [spec,factor,← mulVec_mulVec,LinearMap.toMatrix'_mulVec]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
