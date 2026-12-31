import GeneralDeltaChallenges.PortRules
import GeneralDeltaIP.Cap.Presentation
import GeneralDeltaIP.ScaledChart.Shape

/-! # Recovering relative signs from normalized pivot rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix GroupConstrainedIP OddPivot
open scoped Classical

variable {n r : ℕ} {I : Fin r → Fin n} {A B : Matrix (Fin r) (Fin n) ℤ}

private def switched (X : Set (Fin n)) (I : Fin r → Fin n) (M : Matrix (Fin r) (Fin n) ℚ) :=
  Matrix.of fun i j ↦ if tag X (I i) + tag X j = 0 then M i j else -M i j

private theorem switched_row (X : Set (Fin n)) (I : Fin r → Fin n)
    (M : Matrix (Fin r) (Fin n) ℚ) (i : Fin r) :
    (switched X I M).row i =
      if I i ∈ X then -flip X (M.row i) else flip X (M.row i) := by
  funext j
  by_cases hi : I i ∈ X <;> by_cases hj : j ∈ X <;>
    simp [switched,tag,flip,hi,hj,show (1 : ZMod 2) + 1 = 0 by decide]

private theorem pivot (v : valid A I) : (chart A I).submatrix id I = 1 := by
  exact nonsing_inv_mul ((overQ A).submatrix id I) (isUnit_iff_ne_zero.mpr v)

private theorem switched_pivot (v : valid A I) (X : Set (Fin n)) :
    (switched X I (chart A I)).submatrix id I = 1 := by
  ext i j
  have entry : chart A I i (I j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) (pivot v)
  by_cases ij : i = j
  · subst j
    by_cases hi : I i ∈ X <;> simp [switched,entry,tag,hi,show (1 : ZMod 2) + 1 = 0 by decide]
  simp [switched,entry,ij]

private theorem chartSpan (v : valid A I) :
    Submodule.span ℚ (Set.range (chart A I).row) = Cap.rowSpace A := by
  have span := Gain.chart_span (overQ A) ((overQ A).submatrix id I) v one_ne_zero
  rw [one_smul] at span
  exact span

private theorem switched_eq (v : valid A I) {X : Set (Fin n)}
    (h : Matches X (Cap.rowSpace A) (Cap.rowSpace B)) :
    valid B I ∧ switched X I (chart A I) = chart B I := by
  let M := switched X I (chart A I)
  have rows (i) : M.row i ∈ Cap.rowSpace B := by
    have row : (chart A I).row i ∈ Cap.rowSpace A := by
      rw [← chartSpan v]
      exact Submodule.subset_span (Set.mem_range_self i)
    have mem := (h _).mp row
    unfold M
    rw [switched_row]
    split
    · exact (Cap.rowSpace B).neg_mem mem
    exact mem
  simp only [Cap.rowSpace_eq_range,LinearMap.mem_range,mulVecLin_apply,
    mulVec_transpose] at rows
  choose c hc using rows
  let C := Matrix.of c
  have eq : C * overQ B = M := Matrix.ext fun i j ↦ congrFun (hc i) j
  have idM : M.submatrix id I = 1 := switched_pivot v X
  have unit : C * (overQ B).submatrix id I = 1 := by
    rw [← eq] at idM
    exact idM
  have validB : valid B I := by
    have det := congrArg Matrix.det unit
    rw [det_mul,det_one] at det
    exact right_ne_zero_of_mul_eq_one det
  have inv : C = ((overQ B).submatrix id I)⁻¹ := by
    rw [← Matrix.one_mul ((overQ B).submatrix id I)⁻¹,← unit,Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr validB), Matrix.mul_one]
  exact ⟨validB,eq.symm.trans (by rw [inv]; rfl)⟩

private theorem map_rows (va : valid A I) (vb : valid B I) {X : Set (Fin n)}
    (eq : switched X I (chart A I) = chart B I) :
    ∀ x ∈ Cap.rowSpace A, flip X x ∈ Cap.rowSpace B := by
  let f : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := flip X
      map_add' := by
        intro x y
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj,add_comm]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj] }
  change Cap.rowSpace A ≤ (Cap.rowSpace B).comap f
  rw [← chartSpan va]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have good : (chart B I).row i ∈ Cap.rowSpace B := by
    rw [← chartSpan vb]
    exact Submodule.subset_span (Set.mem_range_self i)
  rw [← eq,switched_row] at good
  split at good
  · exact (Cap.rowSpace B).neg_mem_iff.mp good
  exact good

theorem charts : Charts := by
  rintro r n A B I va _ ⟨Y,matched⟩
  have vb := (switched_eq va matched).1
  refine ⟨vb,fun X ↦ ⟨?_,?_⟩⟩
  · rintro h _ _ b _ _ i rfl
    rw [← (switched_eq va h).2]
    rfl
  intro ok
  have eq : switched X I (chart A I) = chart B I := by
    ext i j
    by_cases ne : I i = j
    · subst j
      exact congrArg (fun M ↦ M i i) ((switched_pivot va X).trans (pivot vb).symm)
    exact (ok _ (mem_univ _) _ (mem_univ _) ne i rfl).symm
  have back : switched X I (chart B I) = chart A I := by
    rw [← eq]
    ext i j
    simp only [switched,Matrix.of_apply]
    split <;> simp
  intro x
  refine ⟨map_rows va vb eq x, fun h ↦ ?_⟩
  have inv : flip X (flip X x) = x := by
    funext j
    by_cases hj : j ∈ X <;> simp [flip,hj]
  exact inv ▸ map_rows vb va back _ h

end GroupOptimization.GeneralDeltaIP.PortSign
