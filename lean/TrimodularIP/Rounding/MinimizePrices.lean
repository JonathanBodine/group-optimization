import TrimodularIP.Rounding.Multiplier

/-! # Minimum-sum feasible multipliers in Lemma 8.4 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Marked

open scoped Classical

variable {ι κ : Type} [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {c : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- The constraints indexed by all points of the cone are closed half-spaces
in the multiplier box. The all-ones multiplier retains the initial price. -/
theorem minimizing_multiplier (hc : Price V c) (X : κ → ι) :
    ∃ a : κ → ℝ, a ∈ Set.Icc 0 1 ∧ Price V (adjusted X c a) ∧
      ∀ b : κ → ℝ, b ∈ Set.Icc 0 1 → Price V (adjusted X c b) →
        ∑ k, a k ≤ ∑ k, b k := by
  have closed : IsClosed {a | Price V (adjusted X c a)} := by
    simp only [Price, Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    have cont : Continuous (fun a ↦ adjusted X c a x) := by
      simp only [adjusted_apply]
      fun_prop
    exact isClosed_le continuous_const cont
  let K := Set.Icc (0 : κ → ℝ) 1 ∩ {a | Price V (adjusted X c a)}
  have compact : IsCompact K := isCompact_Icc.inter_right closed
  have feasible : (1 : κ → ℝ) ∈ K :=
    ⟨⟨zero_le_one, le_rfl⟩, by change Price V (adjusted X c 1); rwa [adjusted_one]⟩
  have obj : Continuous (fun a : κ → ℝ ↦ ∑ k, a k) := by fun_prop
  obtain ⟨a, ha, hm⟩ := compact.exists_isMinOn ⟨1, feasible⟩ obj.continuousOn
  exact ⟨a, ha.1, ha.2, fun b hb hp ↦ hm (show b ∈ K from ⟨hb, hp⟩)⟩

end GroupOptimization.TrimodularIP.Marked
