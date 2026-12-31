import GeneralDeltaIP.StableValue.Basic

/-! # Separating the fixed contribution from the optimum on the core -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A S : Finset V} {w : V → ℤ}

private theorem sum_mask (sub : S ⊆ A) :
    (∑ i ∈ S, Relax.mask w A i) = ∑ i ∈ S, w i :=
  sum_congr rfl fun _ hi ↦ ite_eq_left (sub hi)

theorem coreAlpha [Fintype V] {x : V → ℚ} (facts : Relax.CoreFacts G A w x) :
    alpha G A w = (∑ i ∈ Relax.ones x, w i) +
      alpha G (Relax.core x) (Relax.mask w (Relax.core x)) := by
  apply le_antisymm
  · obtain ⟨Y, sub, ind, eq⟩ := attained G A w
    rw [← eq]
    refine (facts.bound Y sub ind).trans (add_le_add le_rfl ?_)
    rw [← sum_mask (inter_subset_right (s₁ := Y) (s₂ := Relax.core x))]
    exact le_alpha inter_subset_right (fun _ hu _ hv ↦ ind (mem_inter.mp hu).1 (mem_inter.mp hv).1)
  · obtain ⟨S, sub, ind, eq⟩ := attained G (Relax.core x) (Relax.mask w (Relax.core x))
    have dis : Disjoint (Relax.ones x) S := facts.disjoint.mono_right sub
    rw [← eq, sum_mask sub, ← sum_union dis]
    exact le_alpha (union_subset facts.ones_sub (sub.trans facts.core_sub)) (facts.extend S sub ind)

end GroupOptimization.GeneralDeltaIP.Stable
