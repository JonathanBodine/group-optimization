import GeneralDeltaIP.CornerReduction.Readings
import GeneralDeltaIP.CornerReduction.Threshold

/-! # From corner packing to cographic table packing

Select one threshold cut for each marked tension. Each high reading
remains high, so every low load is bounded by its original load.
The table rule applies to all integral corner potentials with the
same correction budget as in the corner theorem.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Assembly OrderPort CornerReduction

theorem cornerReduction : CornerReduction := by
  intro pack q p _
  refine ⟨q, fun L ↦ ?_⟩
  obtain ⟨b, estimate⟩ := pack q L
  refine ⟨b, ?_⟩
  intro G _ _ card _ I _ a v P D shape hr H _ z τ w ker ok mark nn load
  have nz (h) : ∑ i, (τ h i).2 ≠ 0 := fun e ↦ mark h (by rw [e]; exact dvd_zero _)
  cases isEmpty_or_nonempty H with
  | inl empty => simp
  | inr inhabited =>
    obtain ⟨h⟩ := inhabited
    obtain ⟨base⟩ := vertex D (ok h) (nz h)
    let c := fun i ↦ corners D base (P.slot i)
    have potential (j) : ∃ x : Fin v → ℤ, ∀ i, P.read (z j) i = Corner.delta (x ∘ c i) := by
      obtain ⟨x, hx⟩ := ker j
      have eq : z j = tension D x := funext hx
      rw [eq]
      exact ⟨x, reading shape base x⟩
    choose x read using potential
    have allow (j i) : (P.entry i).allow (Corner.delta (x j ∘ c i)) (τ j i) := by
      rw [← read]
      exact ok j i
    choose S t good nonzero high using
      fun j ↦ threshold P.entry c (x j) (τ j) (allow j) (nz j)
    refine estimate card P.entry c (rule shape base hr) S t w good nonzero nn ?_
    intro i
    refine (sum_le_sum fun j _ ↦ ?_).trans (load i)
    rw [read]
    by_cases hi : Corner.delta (x j ∘ c i) ∈ (P.entry i).high
    · simp [hi, high j i hi]
    simp only [hi, ↓reduceIte]
    split <;> simp [nn j]

end GroupOptimization.GeneralDeltaIP.Packing
