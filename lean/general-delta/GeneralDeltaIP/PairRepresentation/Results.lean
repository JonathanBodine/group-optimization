import GeneralDeltaChallenges.PairPricing
import GeneralDeltaIP.Complement.Basic

/-! # Disjointly supported presentations give a parallel family -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Cap

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (B : Finset (Fin N))

private theorem left_entry (i : Fin h) (j : Fin N) :
    stack T W (i.castAdd r) j = T i j :=
  congrFun (Fin.append_left T W i) j

private theorem right_entry (i : Fin r) (j : Fin N) :
    stack T W (i.natAdd h) j = W i j :=
  congrFun (Fin.append_right T W i) j

private theorem separate_stack (left : ∀ i j, j ∉ B → T i j = 0)
    (right : ∀ i j, j ∈ B → W i j = 0) : Flow.Separable (stack T W) B := by
  intro x hx
  funext i
  cases i using Fin.addCases with
  | left i =>
    refine Eq.trans ?_ (congrFun hx (i.castAdd r))
    simp only [mulVec, dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ B
    · simp [hj]
    simp [realMatrix, left_entry, left i j hj]
  | right i =>
    simp only [mulVec, dotProduct, Pi.zero_apply]
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ B
    · simp [realMatrix, right_entry, right i j hj]
    simp [hj]

private theorem restricted_stack :
    rowSpace (restrictCols B (stack T W)) =
      rowSpace (restrictCols B T) ⊔ rowSpace (restrictCols B W) := by
  rw [← Complement.stack_space]
  congr 1
  ext i j
  cases i using Fin.addCases <;> simp [restrictCols, left_entry, right_entry]

private theorem zero_restriction (zero : ∀ i j, j ∈ B → T i j = 0) :
    rowSpace (restrictCols B T) = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change ((restrictCols B T).map (Int.castRingHom ℚ)).row i = 0
  funext j
  simp [restrictCols, zero i _ (B.orderEmbOfFin_mem rfl j)]

theorem pairRepresentation : PairRepresentation := by
  intro E F P Q D ep fq cp cq N X z display
  obtain ⟨A, _, rfl, ready⟩ := display
  let B := univ.filter fun j ↦ A.side j = false
  have left (i j) (hj : j ∉ B) : (A.part false).T i j = 0 :=
    ready.support false i j (fun eq ↦ hj (mem_filter.mpr ⟨mem_univ _, eq⟩))
  have right (i j) (hj : j ∈ B) : (A.part true).T i j = 0 :=
    ready.support true i j (by simp [(mem_filter.mp hj).2])
  refine ⟨_, stack (A.part false).T (A.part true).T, Complement.stack_space _ _,
    B, separate_stack _ _ B left right, ?_, ?_⟩
  · rw [Fits, restricted_stack, zero_restriction _ B right, sup_bot_eq]
    exact cp (A.part false).T (ep _ _ _ ready.left.display) B
  · rw [Fits, restricted_stack, zero_restriction (A.part false).T _
        (fun i j hj ↦ left i j (mem_sdiff.mp hj).2), bot_sup_eq]
    exact cq (A.part true).T (fq _ _ _ ready.right.display) _

end GroupOptimization.GeneralDeltaIP.Gain
