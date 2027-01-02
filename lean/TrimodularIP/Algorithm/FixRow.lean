import TrimodularIP.Algorithm.Bisect

/-!
# Fixing one bit, Theorem 3.6 Step 3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n}
  {ℓ : Fin n → ℤ} {t : ℤ} {T : ℕ}

/-- Select the zero bit, or complement a row and then select zero. -/
def fixRow (X : UnitBox ι n) (i : ι) (b : Bool) : UnitBox ι n where
  Q := Matrix.of fun j ↦ if j = i ∧ b then - X.Q j else X.Q j
  a := fun j ↦ if j = i ∧ b then 1 - X.a j else X.a j
  fixed := insert i X.fixed

theorem fixRow_sign (X : UnitBox ι n) (i : ι) (b : Bool) (j : ι) :
    realMat (X.fixRow i b).Q j =
      if j = i ∧ b then -realMat X.Q j else realMat X.Q j := by
  split <;> rename_i he <;> ext k <;> simp [fixRow,realMat,he]

theorem fixRow_admissible (h : X.Admissible) (i : ι) (b : Bool) :
    (X.fixRow i b).Admissible := by
  constructor
  · apply mulVec_injective_iff.mp
    intro x y he
    apply mulVec_injective_iff.mpr h.full
    ext j
    have hh := congrFun he j
    change realMat (X.fixRow i b).Q j ⬝ᵥ x = realMat (X.fixRow i b).Q j ⬝ᵥ y at hh
    rw [X.fixRow_sign] at hh
    split at hh
    · rw [neg_dotProduct,neg_dotProduct,neg_inj] at hh
      exact hh
    · exact hh
  · have hs : SignedRows (realMat X.Q) (realMat (X.fixRow i b).Q) := by
      intro j
      rw [X.fixRow_sign]
      split
      · exact ⟨j,-1,by norm_num,by simp⟩
      · exact ⟨j,1,abs_one,by simp⟩
    intro f
    have he := (original_bounds h.minors).select hs f
    rw [← cast_orderedDet] at he
    change |orderedDet _ f| ≤ 3
    exact_mod_cast he

theorem fixRow_slack (X : UnitBox ι n) (i : ι) (b : Bool) (u : Fin n → ℝ) (j : ι) :
    (X.fixRow i b).slack u j =
      if j = i ∧ b then 1 - X.slack u j else X.slack u j := by
  change ((X.fixRow i b).a j:ℝ) + realMat (X.fixRow i b).Q j ⬝ᵥ u = _
  rw [X.fixRow_sign]
  unfold slack
  change _ = if j = i ∧ b then 1 - ((X.a j:ℝ) + realMat X.Q j ⬝ᵥ u) else
    (X.a j:ℝ) + realMat X.Q j ⬝ᵥ u
  split <;> rename_i he <;> simp [fixRow,he,neg_dotProduct]
  ring

theorem fixRow_iff {i : ι} (hi : i ∉ X.fixed) (b : Bool) (u : Fin n → ℝ) :
    (X.fixRow i b).Feasible u ↔ X.Feasible u ∧ X.slack u i = if b then 1 else 0 := by
  have he (j : ι) (hj : j ∈ X.fixed) : (X.fixRow i b).slack u j = X.slack u j := by
    have hn : j ≠ i := fun eq ↦ hi (eq ▸ hj)
    simp [fixRow_slack,hn]
  have hb : (X.fixRow i b).slack u i = 0 ↔ X.slack u i = if b then 1 else 0 := by
    cases b <;> simp [fixRow_slack,sub_eq_zero]
    exact eq_comm
  constructor
  · rintro ⟨h,hf⟩
    refine ⟨⟨fun j ↦ ?_, fun j hj ↦ (he j hj).symm.trans (hf j (Or.inr hj))⟩,
      hb.mp (hf i (Or.inl rfl))⟩
    have hh := h j
    rw [fixRow_slack] at hh
    split at hh
    · constructor <;> linarith
    exact hh
  · rintro ⟨⟨h,hf⟩,hi'⟩
    constructor
    · intro j
      rw [fixRow_slack]
      split
      · have := h j
        constructor <;> linarith
      exact h j
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl|hj
      · exact hb.mpr hi'
      exact (he j hj).trans (hf j hj)

end GroupOptimization.TrimodularIP.UnitBox
