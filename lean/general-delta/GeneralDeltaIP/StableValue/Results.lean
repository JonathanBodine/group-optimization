import GeneralDeltaIP.StableValue.Core
import GeneralDeltaIP.StableBranch.Results

/-! # The shortlist recovers the optimum from the best enabled branch -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} {m : ℕ} {G : Graph V} {A : Finset V} {w : V → ℤ}
    {a : Fin m → Cut V}

private theorem credit_bound (list : Shortlist G A w a) (j : Fin m) :
    credit G A w (a j) ≤ alpha G A w := by
  unfold credit
  split
  · next en =>
    obtain ⟨sub, _, part⟩ := list.sound j en.1
    obtain ⟨S, hs, ind, eq⟩ := attained G (rest G A (a j)) w
    obtain ⟨inside, stable, dis⟩ := (branchFacts sub part en.2).extend S hs ind
    rw [← eq, ← sum_union dis]
    exact le_alpha inside stable
  exact alpha_nonneg G A w

theorem branchMaximum : BranchMaximum := by
  intro V m G A w a list
  obtain ⟨Y, sub, ind, eq⟩ := attained G A w
  have nonneg := list.upper Y ind
  unfold deficit at nonneg
  refine ⟨credit_bound list, ?_, ?_⟩
  · intro none
    obtain ⟨S, hs, stable, zero⟩ := list.empty none
    have bound := le_alpha (w := w) hs stable
    unfold deficit at zero
    omega
  intro ready
  have nearY : near G A w Y := by
    intro S hs stable
    have bound := le_alpha (w := w) hs stable
    unfold deficit
    omega
  obtain ⟨j, valid, pattern⟩ := list.covers ready Y ind nearY
  obtain ⟨inside, _, part⟩ := list.sound j valid
  have contained : (a j).chosen ⊆ Y := pattern ▸ inter_subset_left
  have chosen : Independent G (a j).chosen := fun _ hu _ hv ↦ ind (contained hu) (contained hv)
  have en : enabled G (a j) := ⟨valid, chosen⟩
  refine ⟨j, en, le_antisymm (credit_bound list j) ?_⟩
  obtain ⟨hs, stable⟩ := (branchFacts inside part chosen).restrict Y sub ind pattern.symm
  have bound : (∑ i ∈ Y \ (a j).chosen, w i) ≤ alpha G (rest G A (a j)) w :=
    le_alpha hs stable
  rw [credit, ite_eq_left en]
  rw [sum_sdiff_eq_sub contained] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Stable
