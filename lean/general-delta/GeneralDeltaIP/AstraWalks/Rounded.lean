import GeneralDeltaChallenges.AstraWalksPortions

/-! # Arithmetic of rounded directed distances -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable {P : Family n k C} {A : Config n k} {s : Fin k → ℚ}
    {i j l : Fin k} {v x y : Fin n} {t q : ℕ}

theorem Grid.add {x y : ℚ} (a : Grid C n x) (b : Grid C n y) : Grid C n (x+y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by rw [Int.cast_add,mul_add]⟩

theorem Grid.sub {x y : ℚ} (a : Grid C n x) (b : Grid C n y) : Grid C n (x-y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i-j,by rw [Int.cast_sub,mul_sub]⟩

theorem grid_zero : Grid C n 0 := ⟨0,by simp⟩

theorem Grid.floor {r s : ℚ} (p : 0 < eta C n) (g : Grid C n r) (l : r ≤ s) :
    r ≤ floorAt C n s := by
  obtain ⟨z,rfl⟩ := g
  unfold floorAt
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (Int.le_floor.mpr
    ((le_div_iff₀ p).mpr (by rwa [mul_comm])))) p.le

theorem floor_le {s : ℚ} (p : 0 < eta C n) : floorAt C n s ≤ s := by
  unfold floorAt
  rw [mul_comm]
  exact (le_div_iff₀ p).mp (Int.floor_le _)

namespace Family

variable (P)
include P

theorem many : (1:ℚ) ≤ fragments C := by
  exact_mod_cast (P.pos.trans (Nat.le_add_right _ (discarded C)))

theorem small : 0 < a C ∧ a C ≤ 1/500 := by
  have m := P.many
  unfold a
  exact ⟨by positivity,by gcongr; linarith⟩

theorem positive : 0 < eta C n := by
  have u : (1:ℚ) ≤ n := by exact_mod_cast P.size
  exact div_pos P.small.1 (by positivity)

theorem grid_a : Grid C n (a C) := by
  have u : (1:ℚ) ≤ n := by exact_mod_cast P.size
  refine ⟨2*n,?_⟩
  push_cast
  exact (div_mul_cancel₀ _ (by positivity : (2:ℚ)*n ≠ 0)).symm

theorem eighth : Grid C n (1/8) := by
  have u : (1:ℚ) ≤ n := by exact_mod_cast P.size
  have m := P.many
  refine ⟨125*fragments C*n,?_⟩
  push_cast
  unfold eta a
  field_simp
  ring

@[simp] theorem diag (v : Fin n) : rho P v v = 0 := by simp [rho,rounded,P.self]

theorem bound (x y) : rho P x y ≤ 1 := min_le_left ..

theorem grid {x y} (l : rho P x y < 1) : Grid C n (rho P x y) := by
  unfold rho rounded at *
  exact ⟨_,min_eq_right (le_of_lt ((min_lt_iff.mp l).resolve_left (lt_irrefl _)))⟩

theorem lower {x y} (l : rho P x y < 1) : P.d x y ≤ rho P x y := by
  have t := (div_le_iff₀ P.positive).mp (Int.le_ceil (P.d x y / eta C n))
  rw [mul_comm] at t
  unfold rho rounded at *
  rw [min_eq_right (le_of_lt ((min_lt_iff.mp l).resolve_left (lt_irrefl _)))]
  exact t

theorem nonnegative (x y) : 0 ≤ rho P x y := by
  rcases lt_or_ge (rho P x y) 1 with h|h
  · exact (P.nn x y).trans (P.lower h)
  linarith

theorem upper {x y} {r : ℚ} (g : Grid C n r) (h : P.d x y ≤ r) : rho P x y ≤ r := by
  obtain ⟨z,rfl⟩ := g
  unfold rho rounded
  apply min_le_of_right_le
  apply mul_le_mul_of_nonneg_left _ P.positive.le
  exact Int.cast_le.mpr (Int.ceil_le.mpr ((div_le_iff₀ P.positive).mpr (by rwa [mul_comm])))

theorem test {x y} {r : ℚ} (g : Grid C n r) (l : r < 1) :
    rho P x y ≤ r ↔ P.d x y ≤ r :=
  ⟨fun h ↦ (P.lower (h.trans_lt l)).trans h,P.upper g⟩

theorem triangle (x y z) : rho P x z ≤ rho P x y + rho P y z := by
  by_cases h : 1 ≤ rho P x y + rho P y z
  · exact (P.bound _ _).trans h
  have a : rho P x y < 1 := by linarith [P.nonnegative y z]
  have b : rho P y z < 1 := by linarith [P.nonnegative x y]
  exact P.upper ((P.grid a).add (P.grid b)) ((P.tri x y z).trans (add_le_add (P.lower a) (P.lower b)))

theorem along (u : t ≤ q) (h : q ≤ P.last i) :
    rho P (P.x i t) (P.x i q) ≤ P.psi i t - P.psi i q := by
  induction q,u using Nat.le_induction with
  | base => simp
  | succ q l ih =>
    have a : rho P (P.x i q) (P.x i (q+1)) ≤ _ := P.cost i q h
    exact (P.triangle _ (P.x i q) _).trans (by linarith [ih (by omega)])

end Family
end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
