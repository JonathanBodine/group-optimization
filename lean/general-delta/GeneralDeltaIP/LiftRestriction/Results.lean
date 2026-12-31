import GeneralDeltaChallenges.RankLift
import GeneralDeltaIP.StackedBound.Pivot
import GeneralDeltaIP.Complement.Basic
import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.Replication.Spectrum

/-! # Restricting the stacked equations to a set of columns

Reindex the full stack to obtain the original cap bound. Projection
cannot increase it, even when columns are deleted across a rank drop.
The gain rank is bounded separately by the number of gain rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap Replication

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- Reading a list of coordinates is a projection followed by a
surjective relabelling of the retained coordinates. -/
private theorem read_cap {q : ℕ} (U : Submodule ℚ (Fin N → ℚ)) (f : Fin q → Fin N) :
    rho (copies U f) ≤ rho U := by
  classical
  let g : Fin q → Set.range f := fun i ↦ ⟨f i,i,rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have he : copies (Binary.project U (Set.range f)) g = copies U f := by
    rw [copies,Binary.project,← Submodule.map_comp]
    rfl
  rw [← he,rho_copies hg]
  exact rho_project_le _ _

theorem BoundedStack.joint_cap (s : BoundedStack T W d) :
    rho (rowSpace T ⊔ rowSpace W) ≤ d := by
  obtain ⟨I,hI⟩ := s.pivot
  let K := I ∘ (finSumFinEquiv (m := h) (n := r)).symm
  have hp : ((stack T W).submatrix id K).det ≠ 0 := by
    rw [← StackedBound.pivot_det]
    simpa [K,Function.comp_def] using hI
  rw [← Complement.stack_space,rho_le_iff]
  refine ⟨_,stack T W,⟨?_,rfl⟩,fun J ↦ (Nat.div_le_self _ _).trans ?_⟩
  · apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ (stack T W))ᵀ).mpr
    refine ⟨K,?_⟩
    rw [← transpose_submatrix,det_transpose]
    change (((stack T W).submatrix id K).map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hp
  · rw [magnitude,← StackedBound.pivot_det]
    exact s.bound _

theorem BoundedStack.restricted_cap (s : BoundedStack T W d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W)) ≤ d := by
  let f : Fin F.card → Fin N := F.orderEmbOfFin rfl
  have he : rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W) =
      copies (rowSpace T ⊔ rowSpace W) f := by
    rw [copies,Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (span_read T f) (span_read W f)
  rw [he]
  exact (read_cap _ f).trans s.joint_cap

theorem gainRank_le (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) : gainRank T W F ≤ r := by
  have hw : finrank ℚ ↥(rowSpace (restrictCols F W)) ≤ r := by
    rw [rowSpace,← rank_eq_finrank_span_row]
    exact (rank_le_card_height _).trans (Fintype.card_fin _).le
  have := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpace (restrictCols F T)) (rowSpace (restrictCols F W))
  unfold gainRank
  omega

end GroupOptimization.GeneralDeltaIP.Gain
