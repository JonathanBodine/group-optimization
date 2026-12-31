import GeneralDeltaChallenges.OddSteps
import GeneralDeltaIP.OddDecrease.Results
import GeneralDeltaIP.OddRatio.Results
import GeneralDeltaIP.OddValues.Results

/-! # Termination of the deterministic odd pivot search -/

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Matrix Finset Function Cap GroupConstrainedIP
open scoped Classical

theorem decrease : Decrease := decrease_of ratio

variable {r n : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}

private theorem step_cases (A : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n) :
    (ready A ∧ advance A I = I) ∨
    ∃ i j, bad (A i j) ∧ advance A I = update I i j := by
  by_cases live : (rows A).Nonempty
  · let i := (rows A).min' live
    have hi : i ∈ rows A := min'_mem _ _
    have opts : (options A i).Nonempty := (mem_filter.mp hi).2
    let j := (options A i).min' opts
    have hj : j ∈ options A i := min'_mem _ _
    refine Or.inr ⟨i, j, (mem_filter.mp hj).2, ?_⟩
    funext k
    have picked : StarCode.step ∅ (rows A) = {i} := by
      rw [StarCode.step, dite_eq_left live]
      rfl
    by_cases eq : k = i
    · subst k
      simp [advance, picked, ForestCode.prefer, opts, j]
    · simp [advance, picked, eq]
  · refine Or.inl ⟨?_, ?_⟩
    · intro i j h
      exact live ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩⟩
    · funext k
      simp [advance, StarCode.step, live]

private theorem positive_of_unready (v : valid H I) (h : ¬ ready (chart H I)) :
    0 < cost H I := by
  obtain ⟨i, j, badij, _⟩ := (step_cases (chart H I) I).resolve_left (fun f ↦ h f.1)
  exact Nat.zero_lt_of_lt (decrease H I v i j badij).2

theorem progress : Progress := by
  intro r n H I v t
  induction t with
  | zero =>
    refine ⟨v, or_iff_not_imp_left.mpr fun h ↦ ⟨le_rfl, positive_of_unready v h⟩⟩
  | succ t ih =>
    obtain ⟨ok, alt⟩ := ih
    rw [search]
    dsimp only
    rcases step_cases (chart H (search H I t)) (search H I t) with
      ⟨done, fixed⟩ | ⟨i, j, fail, move⟩
    · rw [fixed]
      exact ⟨ok, Or.inl done⟩
    · rw [move]
      obtain ⟨next, lt⟩ := decrease H _ ok i j fail
      have bound := (alt.resolve_left fun done ↦ done i j fail).1
      exact ⟨next, or_iff_not_imp_left.mpr fun h ↦ ⟨by omega, positive_of_unready next h⟩⟩

theorem search_ok : Search := by
  intro r n D H I v bound
  obtain ⟨ok, alt⟩ := progress H I v (Nat.log 2 D)
  refine ⟨ok, alt.resolve_right ?_⟩
  have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v, rfl⟩
  have limit := pres.atMost_iff.mp (rho_le_iff.mp bound) I
  have le : cost H I ≤ Nat.log 2 D := (cost_le H I v).trans (Nat.log_mono_right limit)
  omega

end GroupOptimization.GeneralDeltaIP.OddPivot
