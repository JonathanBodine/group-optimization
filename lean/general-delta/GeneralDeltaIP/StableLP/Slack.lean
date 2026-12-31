import GeneralDeltaIP.StableLP.Normalize

/-! # Optimality and complementary slackness -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

variable {Z : Solution V} (h : (model G A w).Cert Z)

include h

theorem optimal_point : Optimal G A w (point Z) := by
  refine ⟨feasible_point h, fun x hx ↦ ?_⟩
  rw [← dual_evaluation h, ← dual_value h]
  exact sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
    ((feasible_iff (w := w) _).mp hx r) (multiplier_nonneg h r)

theorem saturated (r : Row V) (hr : 0 < multiplier Z r) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ point Z) r =
      ((model G A w).b r : ℚ) := by
  let lhs := (model G A w).A.map (Int.castRingHom ℚ) *ᵥ point Z
  let rhs := fun i ↦ ((model G A w).b i : ℚ)
  have le : lhs ≤ rhs := (feasible_iff _).mp (feasible_point h)
  have zero : multiplier Z ⬝ᵥ (rhs - lhs) = 0 := by
    rw [dotProduct_sub, dual_value h, dual_evaluation h, sub_self]
  have t := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i ↦ multiplier Z i * ((rhs - lhs) i))
    (fun i _ ↦ mul_nonneg (multiplier_nonneg h i) (sub_nonneg.mpr (le i)))).mp
      zero r (mem_univ r)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hr.ne')).symm

theorem lower_zero (i : V) (hi : 0 < point Z i) :
    multiplier Z (.inl i) = 0 := by
  refine (multiplier_nonneg h _).eq_or_lt.resolve_right (fun pos ↦ ?_) |>.symm
  have eq := saturated h _ pos
  rw [lower_row] at eq
  exact hi.ne' (by simpa [model] using eq)

theorem upper_zero (i : V) (mem : i ∈ A) (hi : point Z i < 1) :
    multiplier Z (.inr (.inl i)) = 0 := by
  refine (multiplier_nonneg h _).eq_or_lt.resolve_right (fun pos ↦ ?_) |>.symm
  have eq := saturated h _ pos
  rw [upper_row] at eq
  exact hi.ne (by simpa [model, mem] using eq)

theorem prices_loads : Loads G A (prices G A Z) := by
  constructor
  · intro i j
    unfold prices
    split
    · exact multiplier_nonneg h _
    · exact le_rfl
  · intro i j nz
    by_contra bad
    exact nz (ite_eq_right (show ¬ active G A i j from bad))

theorem prices_tight (i j : V) (pos : 0 < prices G A Z i j) :
    point Z i + point Z j = 1 := by
  have act : active G A i j := (prices_loads h).supported i j pos.ne'
  rw [prices, ite_eq_left act] at pos
  have eq := saturated h (.inr (.inr (i,j))) pos
  rw [edge_row, ite_eq_left act] at eq
  simpa [model] using eq

end GroupOptimization.GeneralDeltaIP.Stable.Relax
