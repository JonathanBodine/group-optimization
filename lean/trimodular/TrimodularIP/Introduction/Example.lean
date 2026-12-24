import TrimodularChallenges.Main

/-! # A slack inequality changes the integer optimum (eq:example) -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Introduction

open Matrix Polyhedra IP

/-- Rows in manuscript order, with the lower bound written as -x ≤ 0. -/
def A : Mat ℤ 4 2 := !![-1, 0; 3, 0; 0, 1; -2, 1]

def b : Vec ℤ 4 := ![0, 2, 0, -1]

def problem : Instance := ⟨4, 2, A, b, ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by decide⟩⟩

/-- Full column rank, an upper bound for every rank-order minor, and
the two tight rows attaining that bound. -/
theorem delta : (overQ A).rank = 2 ∧ RankMinors A 3 ∧
    (A.submatrix ![1, 2] id).det = 3 := by
  have hn : ((overQ A).submatrix ![1, 2] id).det ≠ 0 := by
    rw [det_fin_two]
    norm_num [submatrix_apply, overQ, A]
  have hr : (overQ A).rank = 2 := by
    have h := (overQ A).rank_submatrix_le ![1, 2] id
    rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hn)), Fintype.card_fin] at h
    exact le_antisymm (by simpa using rank_le_card_width (overQ A)) h
  refine ⟨hr, ?_, by rw [det_fin_two]; norm_num [submatrix_apply, A]⟩
  intro r h
  rw [hr] at h
  subst r
  intro I J
  rw [det_fin_two]
  simp only [submatrix_apply]
  have bound : ∀ i j : Fin 4, ∀ k l : Fin 2,
      (A i k * A j l - A i l * A j k).natAbs ≤ 3 := by decide
  exact bound _ _ _ _

def slack (z : Vec ℝ 2) (i : Fin 4) : ℝ :=
  (b i : ℝ) - (A.map (Int.castRingHom ℝ) *ᵥ z) i

def v : Vec ℝ 2 := ![2/3, 0]

theorem slacks : slack v = ![2/3, 0, 0, 1/3] := by
  funext i
  fin_cases i <;> norm_num [slack, v, A, b, mulVec, dotProduct, Fin.sum_univ_two]

theorem tight_rows (i : Fin 4) : slack v i = 0 ↔ i = 1 ∨ i = 2 := by
  rw [slacks]
  fin_cases i <;> norm_num

theorem lp_optimum : v 0 + v 1 = 2/3 ∧ (∀ i, 0 ≤ slack v i) ∧
    ∀ z : Vec ℝ 2, (∀ i, 0 ≤ slack z i) →
      z 0 + z 1 ≤ 2/3 ∧ (z 0 + z 1 = 2/3 → z = v) := by
  refine ⟨by norm_num [v], ?_, ?_⟩
  · intro i
    rw [slacks]
    fin_cases i <;> norm_num
  intro z hz
  have hx := hz 1
  have hy := hz 2
  norm_num [slack, A, b, mulVec, dotProduct, Fin.sum_univ_two] at hx hy
  refine ⟨by linarith, fun he ↦ ?_⟩
  funext i
  fin_cases i <;> norm_num [v] <;> linarith

def tightFeasible (z : Vec ℤ 2) : Prop :=
  ∀ i, slack v i = 0 → (A *ᵥ z) i ≤ b i

theorem tight_optimum : tightFeasible 0 ∧
    ∀ z, tightFeasible z → z 0 + z 1 ≤ 0 ∧ (z 0 + z 1 = 0 → z = 0) := by
  constructor
  · intro i hi
    rcases (tight_rows i).mp hi with rfl | rfl <;> norm_num [b]
  intro z hz
  have hx := hz 1 ((tight_rows 1).mpr (.inl rfl))
  have hy := hz 2 ((tight_rows 2).mpr (.inr rfl))
  norm_num [A, b, mulVec, dotProduct, Fin.sum_univ_two] at hx hy
  refine ⟨by omega, fun he ↦ ?_⟩
  funext i
  fin_cases i <;> simp <;> omega

theorem omitted_row : slack v 3 = 1/3 ∧ b 3 < (A *ᵥ (0 : Vec ℤ 2)) 3 := by
  rw [slacks]
  norm_num [b]

theorem integer_optimum : A *ᵥ ![0, -1] ≤ b ∧
    ∀ z, A *ᵥ z ≤ b → z 0 + z 1 ≤ -1 ∧ (z 0 + z 1 = -1 → z = ![0, -1]) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [A, b, mulVec, dotProduct, Fin.sum_univ_two]
  intro z hz
  have hx := hz 1
  have hy := hz 3
  change ![3, 0] ⬝ᵥ z ≤ 2 at hx
  change ![-2, 1] ⬝ᵥ z ≤ -1 at hy
  norm_num [dotProduct, Fin.sum_univ_two] at hx hy
  refine ⟨by omega, fun he ↦ ?_⟩
  funext i
  fin_cases i <;> simp <;> omega

theorem correct : RankMinors problem.A 3 ∧ problem.Correct (.optimal ![0, -1]) := by
  refine ⟨delta.2.1, integer_optimum.1, fun z hz ↦ ?_⟩
  have he := (integer_optimum.2 z hz).1
  change evaluate (fun _ : Fin 2 ↦ (1 : ℚ) / 1) z ≤ evaluate (fun _ ↦ (1 : ℚ) / 1) ![0, -1]
  norm_num [evaluate, Fin.sum_univ_two]
  exact_mod_cast he

end GroupOptimization.TrimodularIP.Introduction
