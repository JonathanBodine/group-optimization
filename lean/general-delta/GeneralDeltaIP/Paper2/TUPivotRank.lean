import GeneralDeltaChallenges.Paper2TUPivots
import GroupOptimization.TU.Basic

/-! # Ranks in a standard tableau and single exchanges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch

open Matrix Finset
open scoped Classical

variable {r n : ℕ} {K : Type} {P : Chart K r n}

def positions (P : Chart K r n) (X : Set (Fin n)) :=
  Finset.univ.filter fun i ↦ P.base i ∈ X

@[simp] theorem mem_positions {i : Fin r} {X : Set (Fin n)} :
    i ∈ positions P X ↔ P.base i ∈ X := by simp [positions]

theorem total (P : Chart K r n) (X : Set (Fin n)) :
    (positions P X).card + (positions P Xᶜ).card = r := by
  simpa [positions] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ P.base i ∈ X))

variable [Field K]

theorem Standard.identity (h : Standard P) : P.table.submatrix id P.base = 1 := by
  ext i j
  simp [h i j,Matrix.one_apply]

theorem Standard.full (h : Standard P) : P.table.rank = r := by
  have le := P.table.rank_submatrix_le id P.base
  rw [h.identity,Matrix.rank_one,Fintype.card_fin] at le
  exact le_antisymm (by simpa using P.table.rank_le_card_height) le

theorem Standard.size (h : Standard P) : r ≤ n := by
  simpa [h.full] using P.table.rank_le_card_width

theorem Standard.lower (h : Standard P) (X : Set (Fin n)) :
    (positions P X).card ≤ shoreRank P X := by
  let D := positions P X
  let R := P.table.submatrix id (Subtype.val : ↥X → Fin n)
  let f : ↥D → ↥X := fun i ↦ ⟨P.base i.val,mem_positions.mp i.property⟩
  have eq : R.submatrix (Subtype.val : ↥D → Fin r) f = 1 := by
    ext i j
    change P.table i.val (P.base j.val) = _
    rw [h i.val j.val,Matrix.one_apply]
    by_cases e : i = j
    · subst j
      simp
    · rw [ite_eq_right e,ite_eq_right (fun eq ↦ e (Subtype.ext eq))]
  have le := R.rank_submatrix_le (Subtype.val : ↥D → Fin r) f
  rw [eq,Matrix.rank_one,Fintype.card_coe] at le
  exact le

/-- All entries in the off-diagonal block into X vanish. -/
def Closed (P : Chart K r n) (X : Set (Fin n)) :=
  ∀ i j, j ∈ X → P.table i j ≠ 0 → P.base i ∈ X

theorem Closed.upper {X : Set (Fin n)} (h : Closed P X) :
    shoreRank P X ≤ (positions P X).card := by
  let D := positions P X
  let R := P.table.submatrix id (Subtype.val : ↥X → Fin n)
  let E : Matrix (Fin r) ↥D K := Matrix.of fun i j ↦ if j.val = i then 1 else 0
  have eq : R = E * R.submatrix Subtype.val id := by
    ext i j
    change R i j = ∑ k : ↥D, (if k.val = i then (1 : K) else 0) * R k.val j
    by_cases hi : i ∈ D
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : ↥D)]
      · simp
      · intro k _ hk
        have ne : k.val ≠ i := fun e ↦ hk (Subtype.ext e)
        simp [ne]
      · simp
    have zero : R i j = 0 := by
      by_contra ne
      exact hi (mem_positions.mpr (h i j.val j.property ne))
    rw [zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have ne : k.val ≠ i := fun e ↦ hi (e ▸ k.property)
    simp [ne]
  change R.rank ≤ D.card
  rw [eq]
  exact (rank_mul_le_left ..).trans (by simpa using E.rank_le_card_width)

theorem update_entry (P : Chart K r n) (a : Pivot r n) (i : Fin r) (j : Fin n) :
    (update P a).val.table i j =
      if i = a.1 then P.table a.1 j / P.table a.1 a.2
      else P.table i j - P.table i a.2 * (P.table a.1 j / P.table a.1 a.2) := by
  simp only [update,Counted.dense,Matrix.of_apply]
  split <;> rfl

theorem update_base (P : Chart K r n) (a : Pivot r n) (i : Fin r) :
    (update P a).val.base i = if i = a.1 then a.2 else P.base i := by
  simp [update,Function.update_apply]

theorem Standard.step (h : Standard P) {a : Pivot r n} (ha : P.table a.1 a.2 ≠ 0) :
    Standard (update P a).val := by
  intro i j
  rw [update_entry,update_base]
  by_cases hj : j = a.1
  · subst j
    by_cases hi : i = a.1
    · simp [hi,div_self ha]
    simp [hi,div_self ha]
  by_cases hi : i = a.1
  · simp [hi,hj,h _ _,Ne.symm hj]
  simp [hi,hj,h _ _,Ne.symm hj]

private def action (P : Chart K r n) (a : Pivot r n) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j ↦
    if i = a.1 then (if j = a.1 then 1 / P.table a.1 a.2 else 0)
    else (if j = i then 1 else 0) - (if j = a.1 then P.table i a.2 / P.table a.1 a.2 else 0)

private theorem as_product (P : Chart K r n) (a : Pivot r n) :
    (update P a).val.table = action P a * P.table := by
  ext i j
  rw [update_entry, Matrix.mul_apply]
  by_cases hi : i = a.1 <;>
    simp [action,hi,ite_mul,sub_mul,Finset.sum_sub_distrib,div_eq_mul_inv] <;> ring

private theorem right_inverse (h : Standard P) {a : Pivot r n} (ha : P.table a.1 a.2 ≠ 0) :
    action P a * P.table.submatrix id (update P a).val.base = 1 := by
  have e := (h.step ha).identity
  rw [as_product] at e
  exact e

theorem Standard.preserve (h : Standard P) {a : Pivot r n} (ha : P.table a.1 a.2 ≠ 0)
    (X : Set (Fin n)) : shoreRank (update P a).val X = shoreRank P X := by
  have hu : IsUnit (action P a).det := by
    have e := congrArg Matrix.det (right_inverse h ha)
    rw [det_mul,det_one] at e
    exact isUnit_of_mul_isUnit_left (e ▸ isUnit_one)
  unfold shoreRank
  rw [as_product]
  exact Matrix.rank_mul_eq_right_of_isUnit_det (action P a)
    (P.table.submatrix id (Subtype.val : ↥X → Fin n)) hu

/-- The updated standard tableau lifts to a TU integer tableau. This
works over the binary field too, where arbitrary signs reduce to one. -/
theorem Standard.preserve_tu (h : Standard P) {a : Pivot r n} (ha : P.table a.1 a.2 ≠ 0)
    (tu : TULift P) : TULift (update P a).val := by
  obtain ⟨D,hd,e⟩ := tu
  let b := (update P a).val.base
  let U := D.submatrix id b
  let φ := Int.castRingHom K
  have eq : action P a * U.map φ = 1 := by
    have eq := right_inverse h ha
    rw [e] at eq
    exact eq
  have unit : IsUnit U.det := by
    have ne : U.det ≠ 0 := by
      intro hz
      apply Matrix.det_ne_zero_of_left_inverse eq
      exact (φ.map_det U).symm.trans (by simp [hz])
    have bound := abs_le.mp ((Polyhedra.sign_iff_abs_le _).mp ((Matrix.isTotallyUnimodular_iff_fintype _).mp hd (Fin r) id b))
    change -1 ≤ U.det ∧ U.det ≤ 1 at bound
    exact Int.isUnit_iff.mpr (by omega)
  have joined : (U.fromCols D).IsTotallyUnimodular := by
    have e : U.fromCols D = D.submatrix id (Sum.elim b id) := by
      ext i (j|j) <;> rfl
    rw [e]
    exact hd.submatrix _ _
  refine ⟨U⁻¹ * D,Polyhedra.tu_basis_coordinates U D joined unit,?_⟩
  have right : U.map φ * U⁻¹.map φ = 1 := by
    rw [← Matrix.map_mul,Matrix.mul_nonsing_inv U unit]
    ext i j
    simp [Matrix.one_apply,apply_ite φ]
  have ep := left_inv_eq_right_inv eq right
  rw [as_product,e,Matrix.map_mul,ep]

end GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch
