import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowFrame

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP GroupSFM GroupSFM.Machine
open Circuits (columns realMat μ)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w v : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}

def short (h : Retained T w D) (i : Fin k) :=
  divided D (raw (frameAt T w i) (pivot h i) (w i).w)

theorem short_mem (h : Retained T w D) (i : Fin k) (hu : columns (frameAt T w i) ≤ U) :
    realVec (short h i) ∈ U ↔ realVec (w i).w ∈ U := by
  let A := frameAt T w i
  let K := pivot h i
  let x := (w i).w
  let c := coeff A K x
  let d := divisor D (raw A K x)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (divisor_ok D (raw A K x)).1.ne'
  have ht : (orderedDet A K : ℝ) ≠ 0 := by exact_mod_cast pivot_ne h i
  have he : (d : ℝ) • realVec (short h i) =
      (orderedDet A K : ℝ) • realVec x - realVec (A *ᵥ c) := by
    ext j
    have eq := congrFun (scale_divided D (raw A K x)) j
    change (d : ℤ) * short h i j = orderedDet A K * x j - (A *ᵥ c) j at eq
    simp only [Pi.smul_apply,realVec,smul_eq_mul,Pi.sub_apply]
    exact_mod_cast eq
  have hm : realVec (A *ᵥ c) ∈ U := by
    rw [realVec_mulVec]
    exact hu ⟨realVec c,rfl⟩
  rw [← U.smul_mem_iff hd,he, U.sub_mem_iff_left hm,U.smul_mem_iff ht]

theorem spans (h : Retained T w D) (hv : ∀ i, (v i).w = short h i) :
    ∀ j hj, columns (H T w j hj)ᵀ = columns (H T v j hj)ᵀ := by
  intro j
  induction j with
  | zero =>
    intro hj
    apply le_antisymm
    · rw [prefix_le]
      exact ⟨((prefix_le _ hj).mp le_rfl).1, fun i hi ↦ by omega⟩
    rw [prefix_le]
    exact ⟨((prefix_le _ hj).mp le_rfl).1, fun i hi ↦ by omega⟩
  | succ j ih =>
    intro hj
    let i : Fin k := ⟨j,hj⟩
    have e : columns (frameAt T w i) = columns (frameAt T v i) := by
      rw [frame_eq,frame_eq]
      exact ih _
    have iff (U : Submodule ℝ (Vec ℝ n)) :
        columns (H T w (i.val+1) i.isLt)ᵀ ≤ U ↔ columns (H T v (i.val+1) i.isLt)ᵀ ≤ U := by
      rw [next_le i,next_le i,← e,hv]
      exact and_congr_right fun hh ↦ (short_mem h i hh).symm
    exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

theorem orthRows {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℤ) :
    orth (columns Mᵀ) = kernel M := by
  ext x
  change (∀ y ∈ columns Mᵀ, x ⬝ᵥ y = 0) ↔ (realMat Mᵀ)ᵀ *ᵥ x = 0
  rw [mulVec_transpose]
  constructor
  · intro h
    ext i
    apply h
    rw [columns, range_mulVecLin]
    exact Submodule.subset_span ⟨i, rfl⟩
  · rintro h _ ⟨z,rfl⟩
    rw [mulVecLin_apply,dotProduct_mulVec,h,zero_dotProduct]

theorem indep_iff {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℤ) :
    LinearIndependent ℚ (overQ M).row ↔
      Fintype.card ι = Module.finrank ℝ (columns Mᵀ) := by
  rw [Distance.columns_rank,linearIndependent_iff_card_eq_finrank_span]
  change _ ↔ _ = (overQ M)ᵀ.rank
  rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_span_row]
  rfl

end GroupOptimization.GroupConstrainedIP.RowBound
