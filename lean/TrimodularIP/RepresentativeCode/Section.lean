import TrimodularIP.RepresentativeCode.Erase
import TrimodularIP.Toolkit.Section

/-! # An explicit section of coordinate projection

Lift through the original column generators first. Subtract the unique
internal vector with the same internal pivot coordinates. This realizes
the normalized section of Lemma 2.1(b) by rational matrix operations.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

variable (A : Mat ℚ m n) (I : Finset (Fin m))

def selector : Mat ℚ A.rank m := (1 : Mat ℚ m m).submatrix (pivot A) id

theorem selector_apply (x : Fin m → ℝ) :
    extend (selector A) *ᵥ x = fun i ↦ x (pivot A i) := by
  have he : extend (1 : Mat ℚ m m) *ᵥ x = x := by
    rw [extend,Matrix.map_one _ (map_zero _) (map_one _),one_mulVec]
  exact funext fun i ↦ congrFun he (pivot A i)

def coeff : Mat ℚ n m :=
  let D := Resign.reduced A
  Dᵀ * (D * Dᵀ)⁻¹ * selector A

theorem coeff_any (x : Fin m → ℝ) :
    extend A *ᵥ (extend (coeff A) *ᵥ x) =
      extend (inverseColumns A) *ᵥ (fun i ↦ x (pivot A i)) := by
  have he : A * coeff A = inverseColumns A * selector A := by
    simp only [coeff,inverseColumns,Matrix.mul_assoc]
  rw [mulVec_mulVec,← extend_mul,he,extend_mul,← mulVec_mulVec,selector_apply]


def raw : Mat ℚ m m := A * coeff (erased A I)

def sectionMatrix : Mat ℚ m m :=
  let W := restricted A I
  raw A I - inverseColumns W * (raw A I).submatrix (pivot W) id

theorem section_apply (x : Fin m → ℝ) :
    let y := extend (raw A I) *ᵥ x
    let W := restricted A I
    extend (sectionMatrix A I) *ᵥ x =
      y - extend (inverseColumns W) *ᵥ (fun i ↦ y (pivot W i)) := by
  dsimp only
  have h {B C : Mat ℚ m m} : extend (B - C) = extend B - extend C := by
    ext
    simp [extend]
  rw [sectionMatrix,h,sub_mulVec,extend_mul,← mulVec_mulVec]
  rfl

theorem interior_unit (hv : UnitSpace (image A)) :
    UnitSpace (image (restricted A I)) := by
  rw [image_restricted]
  exact unit_inside hv _

theorem internalBasis (hv : UnitSpace (image A)) :
    CoordBasis (inside (image A) I) (Set.range (pivot (restricted A I))) :=
  image_restricted A I ▸ pivotBasis (interior_unit A I hv)

theorem normal_any (hv : UnitSpace (image A)) (x : Fin m → ℝ) :
    Toolkit.NormalLift (image A) I (Set.range (pivot (restricted A I)))
      (extend (inverseColumns (erased A I)) *ᵥ (fun i ↦ x (pivot (erased A I) i)))
      (extend (sectionMatrix A I) *ᵥ x) := by
  let y := extend (raw A I) *ᵥ x
  let W := restricted A I
  let t := fun i ↦ y (pivot W i)
  have hy : y ∈ image A := image_iff.mpr ⟨extend (coeff (erased A I)) *ᵥ x,by unfold y raw; rw [extend_mul,mulVec_mulVec]⟩
  have he : hide I y = extend (inverseColumns (erased A I)) *ᵥ (fun i ↦ x (pivot (erased A I) i)) := by
    unfold y raw
    rw [extend_mul,← mulVec_mulVec,← erased_eq]
    exact coeff_any _ _
  have hz : extend (inverseColumns W) *ᵥ t ∈ inside (image A) I := by
    rw [← image_restricted,← integralRange (interior_unit A I hv)]
    exact ⟨t,by rw [Matrix.mulVecLin_apply,integralEq]⟩
  rw [section_apply]
  refine ⟨(image A).sub_mem hy hz.1,?_,?_⟩
  · change forget I (y - _) = extend (inverseColumns (erased A I)) *ᵥ (fun i ↦ x (pivot (erased A I) i))
    rw [map_sub,LinearMap.mem_ker.mp hz.2,sub_zero]
    exact he
  rintro _ ⟨j,rfl⟩
  have e : (extend (inverseColumns W) *ᵥ t) (pivot W j) = t j := by
    have hh (i) : extend (inverseColumns W) (pivot W j) i = if j = i then 1 else 0 :=
      inverseValue W j i
    simp [mulVec,dotProduct,hh]
  exact sub_eq_zero.mpr e.symm

theorem normal (hv : UnitSpace (image A)) {x} (hx : x ∈ project (image A) I) :
    Toolkit.NormalLift (image A) I (Set.range (pivot (restricted A I))) x
      (extend (sectionMatrix A I) *ᵥ x) := by
  have hs := normal_any A I hv x
  rw [rebuild _ ((image_erased A I).symm ▸ hx)] at hs
  exact hs

theorem exteriorUnit (hv : UnitSpace (image A)) :
    UnitSpace (image (erased A I)) := by rw [image_erased]; exact unit_project hv _

theorem sectionIntegral (hv : UnitSpace (image A)) (x : Fin m → ℤ) :
    ∃ v, realVec v = extend (sectionMatrix A I) *ᵥ realVec x := by
  have h := normal_any A I hv (realVec x)
  let xp := fun i ↦ x (pivot (erased A I) i)
  have he : hide I (extend (sectionMatrix A I) *ᵥ realVec x) =
      realVec (integralColumns (exteriorUnit A I hv) *ᵥ xp) := by
    rw [h.2.1,← Toolkit.real_product,integralEq]
    rfl
  have hs : Separates (image A) ((I : Set (Fin m))ᶜ ∪ Set.range (pivot (restricted A I))) := by
    intro z hz hz0
    apply (internalBasis A I hv).sep z _ (fun i hi ↦ hz0 i (.inr hi))
    exact mem_inside.mpr ⟨hz,fun i hi ↦ by by_contra hn; exact hi (hz0 i (.inl hn))⟩
  apply Toolkit.integral_on_separating hv hs h.1
  rintro i (hi|hi)
  · refine ⟨(integralColumns (exteriorUnit A I hv) *ᵥ xp) i,?_⟩
    exact (hide_of_notMem _ hi).symm.trans (congrFun he i)
  exact ⟨0,by rw [h.2.2 i hi,Int.cast_zero]⟩

def liftMatrix (hv : UnitSpace (image A)) : Mat ℤ m m :=
  Matrix.of fun i j ↦ (sectionIntegral A I hv (Pi.single j 1)).choose i

theorem liftReal (hv : UnitSpace (image A)) :
    realMat (liftMatrix A I hv) = extend (sectionMatrix A I) := by
  ext i j
  have e := (sectionIntegral A I hv (Pi.single j 1)).choose_spec
  change (realMat (liftMatrix A I hv)).col j =
    extend (sectionMatrix A I) *ᵥ realVec (Pi.single j 1) at e
  rw [show realVec (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) by
    ext k; by_cases he : k = j <;> simp [he],Matrix.mulVec_single_one] at e
  exact congrFun e i

theorem liftQ (hv : UnitSpace (image A)) :
    overQ (liftMatrix A I hv) = sectionMatrix A I := by
  ext i j
  apply Rat.cast_injective (α := ℝ)
  simpa [realMat,extend,overQ] using congrFun (congrFun (liftReal A I hv) i) j

theorem liftCircuit (hv : UnitSpace (image A)) {q : Fin m → ℤ}
    (hq : Circuits.Circuit (project (image A) I) q) :
    Circuits.Circuit (image A) (liftMatrix A I hv *ᵥ q) ∧ hide I (liftMatrix A I hv *ᵥ q) = q := by
  have h := normal A I hv hq.elementary.mem
  rw [← liftReal A I hv,Toolkit.real_product] at h
  obtain ⟨L,hL,_,hc⟩ := Toolkit.section_preserves (internalBasis A I hv) hv
  obtain ⟨r,hr,he⟩ := hc _ hq
  have hh : liftMatrix A I hv *ᵥ q = r := by
    apply realVec_injective
    rw [← he]
    exact Toolkit.lift_unique (internalBasis A I hv) h ⟨(L _).property,hL _⟩
  refine ⟨hh.symm ▸ hr,realVec_injective ?_⟩
  rw [← hide_realVec,h.2.1]

end GroupOptimization.TrimodularIP.RepresentativeCode
