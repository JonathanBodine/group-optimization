import GeneralDeltaIP.PotentialRegular.Core
import GeneralDeltaIP.PotentialRegular.Pulses

/-! # Combining the two row signings

The padded core and the pulses have disjoint column supports.
Each column therefore sees just one of the two signings, with no
need to adjust the relative signs.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular

open Matrix Finset Polyhedra Verifier Binary.Glue

variable {V : Type} [Fintype V] {N r : ℕ} {D : Wiring V N} {X : Finset V}
    {B : Finset (Fin N)} {A : Matrix (Fin r) (Fin B.card) ℤ}

theorem stack_tu (core : D.Core B) (coh : D.graph.Coherent X) (tu : A.IsTotallyUnimodular) :
    (fromRows (padded B A) (pulses D X)).IsTotallyUnimodular := by
  apply (tu_iff_rows _).mpr
  intro x
  obtain ⟨u, hu, left⟩ := (tu_iff_rows _).mp tu (x ∘ Sum.inl)
  obtain ⟨v, hv, right⟩ := (tu_iff_rows _).mp (pulses_tu coh) (x ∘ Sum.inr)
  refine ⟨Sum.elim u v, ?_, ?_⟩
  · rintro (i|i)
    · exact hu i
    exact hv i
  intro i
  have eq : activity (fromRows (padded B A) (pulses D X)) (Sum.elim u v) i =
      activity (padded B A) u i + activity (pulses D X) v i := by
    simp [activity, Fintype.sum_sum_type]
  rw [eq]
  by_cases hi : i ∈ B
  · have zero : activity (pulses D X) v i = 0 := by
      simp [activity, pulse_off core _ _ hi]
    rw [zero, add_zero]
    obtain ⟨j, rfl⟩ : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
    simpa [activity, padded_col] using left j
  have zero : activity (padded B A) u i = 0 := by
    simp [activity, padded_off _ hi]
  rw [zero, zero_add]
  exact right i

end GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular
