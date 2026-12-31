import GeneralDeltaIP.SwitchStrip.Basic
import GeneralDeltaIP.SwitchExchangeRows.Results
import GeneralDeltaIP.SwitchTransversal.Results

/-! # Bounding the number of independent pairs in a strip -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations
open scoped Classical

private theorem even_pairs {J V : Type} [Fintype V] {C : PairIndex J → Bits V}
    (even : Even C) : Even (pairRows C) := by
  rintro (i | j)
  · exact even i
  change ∑ v, (C (j,false) v + C (j,true) v) = 0
  rw [Finset.sum_add_distrib,even,even,zero_add]

theorem stripLimit : StripLimit := by
  intro m h k sparse E V J _ _ _ a z A S M bij even ind mob excluded
  obtain ⟨C,ev,indC,transform⟩ := exchangeRows A S M bij even ind
  have minor := stripMinor a z A C M bij.1 transform
  obtain ⟨U,rank,approx⟩ := sparse a z (pairRows C) S (even_pairs ev) mob
    (fun hit ↦ excluded (minor.trans hit))
  refine (triangleCount U (restrictions C S) indC ?_).trans (Nat.mul_le_mul_left 4 rank)
  intro j
  exact ⟨approx (.inl (j,false)),approx (.inl (j,true)),approx (.inr j)⟩

end GroupOptimization.GeneralDeltaIP.Switch
