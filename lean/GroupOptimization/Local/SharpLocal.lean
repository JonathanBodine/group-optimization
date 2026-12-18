module

public import GroupOptimization.Local.PrimeIsolation

/-!
# Sharpness of both local bounds

Paper I, Proposition C.3. Even simultaneous uncrossing allows a dD-element
ground set on which the only feasible set is empty. The cardinality reward
forces every singleton into the transversal test. Its negative as an ordinary
cost forces every element to be excluded to isolate the optimum.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Prime

open Finset GroupOptimization.GroupSFM
open scoped Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]

/-- Reward used in both examples. -/
def gain (X : Finset V) : ℝ := X.card

theorem loss_submodular [Fintype V] : SubmodularOn (univ : Finset (Finset V)) (-gain) := by
  intro X Y hx hy
  simp only [Pi.neg_apply, gain]
  linarith [card_supermodular _ hx hy]

variable [Fintype V]

/-- Meeting every singleton requires the whole ground set. -/
theorem hits_all (P : Finset V)
    (hh : ∀ X ∈ univ, 0 < gain X → (X ∩ P).Nonempty) : Fintype.card V ≤ P.card :=
  meet_singletons fun v ↦ hh _ (mem_univ _) (by simp [gain])

/-- Even ordinary optimality of the empty set requires all exclusions. -/
theorem excludes_all (P Q : Finset V) (hl : AttainsMinimum (pin univ P Q) (-gain) ∅) :
    Fintype.card V ≤ Q.card := by
  have hP : P = ∅ := subset_empty.mp (mem_pin.mp hl.1).2.1
  apply meet_singletons
  intro v
  by_cases hv : v ∈ Q
  · exact ⟨v, mem_inter.mpr ⟨mem_singleton_self _, hv⟩⟩
  have hh := hl.2 {v} (mem_pin.mpr ⟨mem_univ _, by simp [hP], by simpa using hv⟩)
  norm_num [gain] at hh

end GroupOptimization.Positive.Local.Prime
