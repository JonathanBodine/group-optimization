import TrimodularIP.RepresentativeCode.Image

/-! # Rational normal form at a greedy coordinate basis -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

def pivot (A : Mat ℚ m n) := Greedy.order A ∅ rfl

theorem pivot_inj (A : Mat ℚ m n) : Function.Injective (pivot A) := by
  intro i j e
  exact (Greedy.order_spec A ∅ rfl).2.injective (congrArg A e)

def inverseColumns (A : Mat ℚ m n) : Mat ℚ m A.rank :=
  let D := Resign.reduced A
  A * Dᵀ * (D * Dᵀ)⁻¹

theorem inverseRows (A : Mat ℚ m n) :
    (inverseColumns A).submatrix (pivot A) id = 1 := by
  let D := Resign.reduced A
  have he : (inverseColumns A).submatrix (pivot A) id = (D * Dᵀ) * (D * Dᵀ)⁻¹ := rfl
  exact he.trans (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Resign.reduced_gram A)))

theorem inverseProduct (A : Mat ℚ m n) : inverseColumns A * Resign.reduced A = A := by
  have h := zero_product A
  simp only [Resign.project,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc] at h
  exact (sub_eq_zero.mp h).symm

theorem rebuild (A : Mat ℚ m n) {x} (hx : x ∈ image A) :
    extend (inverseColumns A) *ᵥ (fun i ↦ x (pivot A i)) = x := by
  obtain ⟨u,rfl⟩ := image_iff.mp hx
  change extend (inverseColumns A) *ᵥ (extend (Resign.reduced A) *ᵥ u) = _
  rw [mulVec_mulVec,← extend_mul,inverseProduct]

theorem pivotSeps (A : Mat ℚ m n) : Separates (image A) (Set.range (pivot A)) := by
  intro z hz he
  have hn : (fun i ↦ z (pivot A i)) = 0 := funext fun i ↦ he _ ⟨i,rfl⟩
  rw [← rebuild A hz,hn,mulVec_zero]

theorem inverseMem (A : Mat ℚ m n) (j : Fin A.rank) :
    (extend (inverseColumns A)).col j ∈ image A := by
  rw [image_iff]
  have he : (extend (inverseColumns A)).col j =
      extend (inverseColumns A) *ᵥ Pi.single j 1 := by simp
  rw [he,inverseColumns,extend_mul,extend_mul,← mulVec_mulVec,← mulVec_mulVec]
  exact ⟨_,rfl⟩

theorem inverseValue (A : Mat ℚ m n) (i j : Fin A.rank) :
    (extend (inverseColumns A)).col j (pivot A i) = if i = j then 1 else 0 := by
  have h : inverseColumns A (pivot A i) j = if i = j then 1 else 0 :=
    congrFun (congrFun (inverseRows A) i) j |>.trans Matrix.one_apply
  change (inverseColumns A (pivot A i) j : ℝ) = _
  rw [h]
  split <;> simp

theorem pivotBasis {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    CoordBasis (image A) (Set.range (pivot A)) := by
  apply Toolkit.basis_of_tests hv (pivotSeps A)
  rintro i ⟨j,rfl⟩
  refine ⟨_,inverseMem A j,by rw [inverseValue]; simp,?_⟩
  rintro _ ⟨k,rfl⟩ hk
  rw [inverseValue,ite_eq_right (fun e ↦ hk (congrArg _ e))]

def integralColumns {A : Mat ℚ m n} (hv : UnitSpace (image A)) : Mat ℤ m A.rank :=
  (Toolkit.coord (pivotBasis hv)).submatrix id (Equiv.ofInjective _ (pivot_inj A))

theorem integralTU {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    (integralColumns hv).IsTotallyUnimodular :=
  (Toolkit.coord_tu (pivotBasis hv) hv).submatrix _ _

theorem atPivot {A : Mat ℚ m n} (hv : UnitSpace (image A)) (i j : Fin A.rank) :
    integralColumns hv (pivot A i) j = if i = j then 1 else 0 := by
  let e := Equiv.ofInjective _ (pivot_inj A)
  have h := Toolkit.identity (pivotBasis hv) (e i) (e j)
  simp only [e.injective.eq_iff] at h
  exact h

theorem integralEq {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    realMat (integralColumns hv) = extend (inverseColumns A) := by
  ext i j
  have he : (realMat (integralColumns hv)).col j = (extend (inverseColumns A)).col j := by
    apply (pivotSeps A).ext _ (inverseMem A j)
    · rintro _ ⟨k,rfl⟩
      rw [inverseValue]
      change (integralColumns hv (pivot A k) j : ℝ) = _
      rw [atPivot]
      split <;> simp
    exact (Toolkit.coord_spec (pivotBasis hv) (Equiv.ofInjective _ (pivot_inj A) j)).1.elementary.mem
  exact congrFun he i

theorem integralQ {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    overQ (integralColumns hv) = inverseColumns A := by
  ext i j
  apply Rat.cast_injective (α := ℝ)
  simpa [realMat,extend,overQ] using congrFun (congrFun (integralEq hv) i) j

theorem integralRange {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    columns (integralColumns hv) = image A := by
  ext x
  change (∃ u, realMat (integralColumns hv) *ᵥ u = x) ↔ _
  rw [integralEq]
  constructor
  · rintro ⟨y,rfl⟩
    rw [image_iff,inverseColumns,extend_mul,extend_mul,← mulVec_mulVec,← mulVec_mulVec]
    exact ⟨_,rfl⟩
  exact fun hx ↦ ⟨_,rebuild A hx⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
