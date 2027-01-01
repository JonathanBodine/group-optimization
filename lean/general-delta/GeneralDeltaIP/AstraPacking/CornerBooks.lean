import GeneralDeltaIP.AstraPacking.CornerLevel

/-! # Theorem 17.3. Reduction from cographic books to the corner estimate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Finset Matrix Packing Assembly Gain
open scoped Classical

open OrderPort BookCut

theorem cornerReduction : CornerBooks → CographicBooks := by
  intro pack q
  refine ⟨3*q, fun L ↦ ?_⟩
  obtain ⟨b, estimate⟩ := pack q L
  refine ⟨b, ?_⟩
  intro G _ _ card S H groups I _ a v P D shape hr R _ z τ w ker ok mark nn load
  cases isEmpty_or_nonempty R with
  | inl empty => simp
  | inr inhabited =>
    obtain ⟨h⟩ := inhabited
    obtain ⟨base⟩ := vertex D (ok h) (mark h)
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
    choose X t good nonzero high using
      fun j ↦ threshold P.entry c (x j) (τ j) (allow j) (mark j)
    refine estimate card S H groups P.entry c (rule shape base hr) X t w good nonzero nn ?_
    intro i
    refine (sum_le_sum fun j _ ↦ ?_).trans (load i)
    rw [read]
    by_cases hi : Corner.delta (x j ∘ c i) ∈ (P.entry i).high
    · simp [hi, high j i hi]
    simp only [hi, ↓reduceIte]
    split <;> simp [nn j]


end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
