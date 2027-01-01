import GeneralDeltaIP.AstraApprox.Eliminate

/-! # The zero-, one- and two-row interval matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortMinor PortSign Schur

variable {E F R : Type} {r m : ℕ}


def digit (c : ℚ) := c = 0 ∨ c = 1 ∨ c = -1

theorem scalar (c : ℚ) : c ∈ Set.range SignType.cast ↔ digit c := by
  constructor
  · rintro ⟨u,rfl⟩
    cases u <;> norm_num [digit]
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨-1,by simp⟩

theorem one_row (x : Fin 1 → ℚ) :
    permits (Set.range (J 1).col) x ↔ digit (x 0) := by
  simp only [permits,J,Set.mem_range,funext_iff,Sum.exists,Fin.forall_fin_one,
    Fin.exists_fin_one,Pi.neg_apply,Pi.zero_apply,Matrix.col_apply]
  simp [digit]
  grind

theorem two_rows (x : Fin 2 → ℚ) :
    permits (Set.range (J 2).col) x ↔
      digit (x 0) ∧ digit (x 1) ∧ digit (x 0 - x 1) := by
  simp only [permits,J,Set.mem_range,funext_iff,Sum.exists,Fin.forall_fin_two,
    Fin.exists_fin_two,Pi.neg_apply,Pi.zero_apply,Matrix.col_apply]
  norm_num [Matrix.one_apply,digit,Fin.exists_fin_one]
  grind

theorem two_det (a b c d : ℚ)
    (h : digit a ∧ digit b ∧ digit (a-b)) (k : digit c ∧ digit d ∧ digit (c-d)) :
    digit (a*d-c*b) := by
  unfold digit at *
  grind

theorem columns (h : r ≤ 2) (M : Matrix (Fin r) E ℚ) :
    Units (M.fromCols (J r)) ↔ ∀ j, permits (Set.range (J r).col) (M.col j) := by
  constructor
  · have iden : (M.fromCols (J r)).submatrix id (fun i ↦ .inr (.inl i)) = 1 := rfl
    intro u j
    have tu := of_unit iden u
    have entry (i : Fin r) : digit (M i j) :=
      (scalar _).mp (tu.apply i (.inl j))
    interval_cases r
    · exact .inl (Subsingleton.elim _ _)
    · exact (one_row _).mpr (entry 0)
    apply (two_rows _).mpr
    refine ⟨entry 0,entry 1,(scalar _).mp ?_⟩
    have k := (isTotallyUnimodular_iff _).mp tu 2 id ![.inl j,.inr (.inr 0)]
    change ((M.fromCols (J 2)).submatrix id ![.inl j,.inr (.inr 0)]).det ∈ _ at k
    rw [Matrix.det_fin_two] at k
    change M 0 j * 1 - 1 * M 1 j ∈ _ at k
    simpa using k
  intro a
  have ok (j : E ⊕ Marker r) :
      permits (Set.range (J r).col) ((M.fromCols (J r)).col j) := by
    rcases j with j|j
    · exact a j
    exact .inr (.inl ⟨j,rfl⟩)
  apply units_det.mpr
  intro f
  rw [scalar]
  interval_cases r
  · simp [digit]
  · rw [Matrix.det_fin_one]
    exact (one_row ((M.fromCols (J 1)).col (f 0))).mp (ok (f 0))
  rw [Matrix.det_fin_two]
  exact two_det _ _ _ _ ((two_rows _).mp (ok (f 0))) ((two_rows _).mp (ok (f 1)))

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal
