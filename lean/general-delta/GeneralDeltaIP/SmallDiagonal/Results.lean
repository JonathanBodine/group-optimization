import GeneralDeltaChallenges.SmallDiagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Module

private theorem diagBound (a : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r t : ℕ} (U : Submodule ℝ ((Fin r → ℝ) →ₗ[ℝ] ℝ))
      (f : Fin t → (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin t → Fin r → ℝ),
      finrank ℝ U ≤ a → (∀ i, f i ∈ U) → (∀ i, ∑ j, |f i (e j)| ≤ B) →
      ∑ i, |f i (e i)| ≤ K := by
  induction a generalizing B with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro r t U f e rank mem _
    have bot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero rank)
    have vanish (i) : f i = 0 := by simpa [bot] using mem i
    simp [vanish]
  | succ a ih =>
    obtain ⟨K, hk, bound⟩ := ih (B + B) (add_nonneg hb hb)
    refine ⟨K + B, add_nonneg hk hb, ?_⟩
    intro r t U f e rank mem row
    by_cases z : ∀ i, f i (e i) = 0
    · simpa [z] using add_nonneg hk hb
    obtain ⟨j, hj⟩ := not_forall.mp z
    obtain ⟨p, _, largest⟩ := exists_max_image univ (fun i ↦ |f i (e j)|) ⟨j, mem_univ j⟩
    have pos : 0 < |f p (e j)| := (abs_pos.mpr hj).trans_le (largest j (mem_univ _))
    let c := fun i ↦ f i (e j) / f p (e j)
    have unit (i) : |c i| ≤ 1 := by
      unfold c
      rw [abs_div, div_le_iff₀ pos, one_mul]
      exact largest i (mem_univ _)
    have scaled (i l) : |c i * f p (e l)| ≤ |f p (e l)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (unit i)
    let g := fun i ↦ f i - c i • f p
    let ev : ((Fin r → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x (e j)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let V := U ⊓ LinearMap.ker ev
    have low : finrank ℝ V ≤ a := by
      by_contra! high
      have eq : V = U := Submodule.eq_of_le_of_finrank_le inf_le_left (rank.trans high)
      have hit : f p ∈ V := eq.symm ▸ mem p
      exact (abs_pos.mp pos) hit.2
    have inside (i) : g i ∈ V := by
      refine ⟨U.sub_mem (mem i) (U.smul_mem _ (mem p)), ?_⟩
      change f i (e j) - c i * f p (e j) = 0
      unfold c
      rw [div_mul_cancel₀ _ (abs_pos.mp pos), sub_self]
    have cost (i) : ∑ l, |g i (e l)| ≤ B + B := by
      refine le_trans (b := ∑ l, (|f i (e l)| + |f p (e l)|)) (sum_le_sum fun l _ ↦ ?_) ?_
      · exact (abs_sub _ _).trans (add_le_add le_rfl (scaled i l))
      rw [sum_add_distrib]
      exact add_le_add (row i) (row p)
    refine le_trans (b := ∑ i, (|g i (e i)| + |f p (e i)|)) (sum_le_sum fun i _ ↦ ?_) ?_
    · have eq : g i (e i) + c i * f p (e i) = f i (e i) := sub_add_cancel _ _
      exact (congrArg abs eq.symm).le.trans ((abs_add_le _ _).trans (add_le_add le_rfl (scaled i i)))
    rw [sum_add_distrib]
    exact add_le_add (bound V g e low inside cost) (row p)

theorem smallDiagonal : SmallDiagonal := by
  intro a δ B hδ hb
  obtain ⟨K, _, bound⟩ := diagBound a B hb
  obtain ⟨t, ht⟩ := exists_nat_gt (K / δ)
  refine ⟨t, ?_⟩
  intro r hr f e row
  have rank : finrank ℝ (⊤ : Submodule ℝ ((Fin r → ℝ) →ₗ[ℝ] ℝ)) ≤ a := by
    rwa [finrank_top, finrank_linearMap_self, finrank_pi, Fintype.card_fin]
  by_contra! bad
  have lower : ∑ _i : Fin t, δ ≤ ∑ i, |f i (e i)| :=
    sum_le_sum fun i _ ↦ (bad i).le.trans (le_abs_self _)
  have le := lower.trans (bound ⊤ f e rank (fun _ ↦ Submodule.mem_top) row)
  exact ((div_lt_iff₀ hδ).mp ht).not_ge (by simpa using le)

end GroupOptimization.GeneralDeltaIP.Terrain
