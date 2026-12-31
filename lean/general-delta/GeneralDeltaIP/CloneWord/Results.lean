import GeneralDeltaChallenges.TypePacking
import GeneralDeltaIP.PositiveCircuit.Results

/-!
# Moving a positive word to matching columns

Several coordinates can move to the same label. The resulting positive
kernel vector may have entries greater than one, so round on its support
to obtain a new binary word.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain Matrix

variable {N h c : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem move_word {S R : Finset (Fin N)} {x : Fin N → ℤ} (word : PositiveWord T S x)
    (p : Fin N → Fin N) (inside : ∀ i ∈ S, p i ∈ R) (eq : ∀ i, T.col (p i) = T.col i) :
    ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ realMatrix T *ᵥ v = 0 ∧ On R v := by
  let w (i : Fin N) : Fin N → ℝ := Pi.single (p i) (realGain x i)
  have pos (i j) : 0 ≤ w i j := by
    by_cases hj : j = p i
    · rcases word.2.1 i with hi | hi <;> simp [w, hj, realGain, hi]
    · simp [w, hj]
  refine ⟨∑ i, w i, fun j ↦ ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact sum_nonneg fun i _ ↦ pos i j
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp word.2.2.2
    have one : x i = 1 := (word.2.1 i).resolve_left hi
    have large : w i (p i) ≤ (∑ j, w j) (p i) := by
      rw [Finset.sum_apply]
      exact single_le_sum (fun j _ ↦ pos j (p i)) (mem_univ i)
    intro hz
    rw [hz] at large
    simp [w, realGain, one] at large
    exact not_le_of_gt zero_lt_one large
  · have same : T.submatrix id p = T := by
      ext j i
      exact congrFun (eq i) j
    have cast : realMatrix T *ᵥ realGain x = realGain (T *ᵥ x) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec T x j).symm
    calc
      _ = realMatrix (T.submatrix id p) *ᵥ realGain x := by
        unfold w
        rw [mulVec_sum]
        simp_rw [mulVec_single]
        funext j
        rw [Finset.sum_apply]
        rfl
      _ = 0 := by rw [same, cast, word.2.2.1]; ext; simp [realGain]
  · intro j hj
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · exact Pi.single_eq_of_ne (show j ≠ p i by rintro rfl; exact hj (inside i hi)) _
    · simp [w, realGain, word.1 i hi]

theorem clone_word {F : Finset (Fin N)} {τ : Fin N → Fin c}
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (col : ∀ i ∈ F, ∀ j ∈ F, τ i = τ j → T.col i = T.col j)
    {S R : Finset (Fin N)} (hs : S ⊆ F) (hr : R ⊆ F) (same : S.image τ ⊆ R.image τ)
    {x : Fin N → ℤ} (word : PositiveWord T S x) : ∃ y, PositiveWord T R y := by
  have choose_col (i) : ∃ j, (i ∈ S → j ∈ R) ∧ T.col j = T.col i := by
    by_cases hi : i ∈ S
    · obtain ⟨j, hj, e⟩ := mem_image.mp (same (mem_image_of_mem τ hi))
      exact ⟨j, fun _ ↦ hj, col j (hr hj) i (hs hi) e⟩
    · exact ⟨i, fun h ↦ (hi h).elim, rfl⟩
  choose p inside eq using choose_col
  obtain ⟨v, pos, ne, ker, support⟩ := move_word word p inside eq
  obtain ⟨y, bin, hy, nz, pins⟩ := positive_subword tu full v pos ne ker
  exact ⟨y, fun i hi ↦ pins i (support i hi), bin, hy, nz⟩

end GroupOptimization.GeneralDeltaIP.Packing
