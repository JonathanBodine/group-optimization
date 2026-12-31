import GeneralDeltaChallenges.Minimum
import GeneralDeltaIP.Cost.Basic

/-! # Minimization over label counts and caps -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Minimum

open Binary Cap Saturation

variable {D j : ℕ}

/-- The set of possible label counts lives in the naturals even though
the competing spaces can have different label types. -/
theorem exists_minimal_of_witness {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}
    (hD : rho L ≤ D) (hj : j ≤ regularCost (modTwo L)) :
    ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)), Minimal D j M := by
  classical
  let P (n : ℕ) := ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)),
    rho M ≤ D ∧ j ≤ regularCost (modTwo M) ∧ Fintype.card κ = n
  have ex : ∃ n, P n := ⟨_, ι, inferInstance, L, hD, hj, rfl⟩
  obtain ⟨κ, inst, M, hm, hc, he⟩ := Nat.find_spec ex
  refine ⟨κ, inst, M, hm, hc, ?_⟩
  intro η i N hN ht
  exact he.trans_le (Nat.find_min' ex ⟨η, i, N, hN, ht, rfl⟩)

theorem exists_minimal (h : ¬ BoundedDistanceAt D) (j : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)), Minimal D j L := by
  by_contra hn
  apply h
  refine ⟨j, ?_⟩
  intro ι i L hL
  have hc : regularCost (modTwo L) < j :=
    lt_of_not_ge fun hj ↦ hn (exists_minimal_of_witness (rho_le_iff.mpr hL) hj)
  exact (regularDistance_le_regularCost _).trans hc.le

/-- For a general input use its own cost as the threshold. Its minimum
witness has at least that cost, bounded by twice the tested distance. -/
theorem boundedDistanceAt_iff_minimal (D : ℕ) :
    BoundedDistanceAt D ↔ ∃ a : ℕ, ∀ (j : ℕ) {ι : Type} [Fintype ι]
      (L : Submodule ℚ (ι → ℚ)), Minimal D j L → d₂ L ≤ a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro j ι i L h
    exact ha L (rho_le_iff.mp h.1)
  · rintro ⟨a, ha⟩
    refine ⟨2 * a, ?_⟩
    intro ι i L hL
    obtain ⟨κ, inst, M, hm⟩ := exists_minimal_of_witness (rho_le_iff.mpr hL) le_rfl
    exact (regularDistance_le_regularCost _).trans (hm.2.1.trans
      ((regularCost_le_twice_regularDistance _).trans (Nat.mul_le_mul_left 2 (ha _ M hm))))

theorem minimumTest : MinimumTest := boundedDistanceAt_iff_minimal

/-- The preceding integer cap supplies one bound for all smaller caps. -/
theorem least_unbounded (h : ¬ BoundedDistance) :
    ∃ D A : ℕ, 2 ≤ D ∧ ¬ BoundedDistanceAt D ∧
      (∀ d : ℕ, 1 ≤ d → d < D → BoundedDistanceAt d) ∧
      (∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L < D → d₂ L ≤ A) := by
  classical
  have ex : ∃ D : ℕ, 1 ≤ D ∧ ¬ BoundedDistanceAt D := by
    by_contra hn
    exact h fun d hd ↦ by_contra fun hb ↦ hn ⟨d, hd, hb⟩
  let D := Nat.find ex
  have hspec : 1 ≤ D ∧ ¬ BoundedDistanceAt D := Nat.find_spec ex
  have hne : D ≠ 1 := fun he ↦ hspec.2 (he.symm ▸ boundedDistanceAt_one)
  have hD : 2 ≤ D := by omega
  have hprev (d : ℕ) (hd : 1 ≤ d) (hlt : d < D) : BoundedDistanceAt d := by
    by_contra hb
    exact Nat.find_min ex hlt ⟨hd, hb⟩
  obtain ⟨A, hA⟩ := hprev (D - 1) (by omega) (by omega)
  exact ⟨D, A, hD, hspec.2, hprev, fun L hL ↦ hA L (rho_le_iff.mp (by omega))⟩

end GroupOptimization.GeneralDeltaIP.Minimum
