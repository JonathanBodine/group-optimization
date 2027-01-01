import GeneralDeltaIP.Paper3.BlocksBasis
import GeneralDeltaIP.FlowEquality.Restricted

/-!
# Rectangles, rank and cuts with specified identity columns
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test

open Flow.Equality Matrix

variable {K I E : Type} [Field K] {M : Matrix I E K}
  {R R' : Set I} {C C' : Set E} {p : I → E}

def rect (M : Matrix I E K) (R : Set I) (C : Set E) : Matrix I E K :=
  Matrix.of fun i e ↦ if i ∈ R ∧ e ∈ C then M i e else 0

@[simp] theorem rect_apply (M : Matrix I E K) (R : Set I) (C : Set E) (i : I) (e : E) :
    rect M R C i e = if i ∈ R ∧ e ∈ C then M i e else 0 := rfl

theorem rect_of_rect (M : Matrix I E K) (hr : R ⊆ R') (hc : C ⊆ C') :
    rect (rect M R' C') R C = rect M R C := by
  ext i e
  by_cases h : i ∈ R ∧ e ∈ C
  · simp [h,hr h.1,hc h.2]
  simp only [rect_apply,ite_eq_right h]

theorem rect_sub (M N : Matrix I E K) (R : Set I) (C : Set E) :
    rect (M-N) R C = rect M R C - rect N R C := by
  ext i e
  simp only [rect_apply,Matrix.sub_apply]
  split <;> simp

theorem rect_split_rows (M : Matrix I E K) (R : Set I) (C : Set E) (D : Set I) :
    rect M R C = rect M (R ∩ D) C + rect M (R \ D) C := by
  ext i e
  by_cases h : i ∈ D <;> simp [h]

theorem rect_split_cols (M : Matrix I E K) (R : Set I) (C : Set E) (D : Set E) :
    rect M R C = rect M R (C ∩ D) + rect M R (C \ D) := by
  ext i e
  by_cases h : e ∈ D <;> simp [h]

variable [Fintype I] [Fintype E]

theorem rect_rank (M : Matrix I E K) (R : Set I) (C : Set E) :
    (rect M R C).rank ≤ M.rank := by
  let A := Matrix.diagonal (R.indicator (1 : I → K))
  let B := Matrix.diagonal (C.indicator (1 : E → K))
  have eq : rect M R C = A * M * B := by
    ext i e
    rw [rect_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hi : i ∈ R <;> by_cases he : e ∈ C <;> simp [hi,he]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rect_mono (M : Matrix I E K) (hr : R ⊆ R') (hc : C ⊆ C') :
    (rect M R C).rank ≤ (rect M R' C').rank := by
  rw [← rect_of_rect M hr hc]
  exact rect_rank _ _ _

omit [Fintype E] in
theorem id_mem {X : Set E} (id : Identity M p) (x : I → K)
    (supp : ∀ i, p i ∉ X → x i = 0) : x ∈ cols M X := by
  rw [← (Pi.basisFun K I).sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : p i ∈ X
  · rw [Pi.basisFun_apply,← id i]
    exact Submodule.smul_mem _ _ (col_mem hi)
  simp [supp i hi]

theorem rect_inter {X Y : Set E} (id : Identity M p)
    (cover : ∀ i, p i ∈ X ∨ p i ∈ Y)
    (hr : ∀ i ∈ R, p i ∈ Y) (hc : C ⊆ X) :
    (rect M R C).rank ≤ finrank K ↥(cols M X ⊓ cols M Y) := by
  let D := p ⁻¹' Y
  refine (rect_mono M (show R ⊆ D from fun _ hi ↦ hr _ hi) Set.Subset.rfl).trans ?_
  rw [rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  constructor
  · by_cases he : e ∈ C
    · have diff : M.col e - (rect M D C).col e ∈ cols M X := by
        apply id_mem id
        intro i hi
        have mem : i ∈ D := (cover i).resolve_left hi
        simp [mem,he]
      simpa using (cols M X).sub_mem (col_mem (hc he)) diff
    have eq : (rect M D C).col e = 0 := by ext; simp [he]
    rw [eq]
    exact Submodule.zero_mem _
  apply id_mem id
  intro i hi
  have notin : i ∉ D := hi
  simp [notin]

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
