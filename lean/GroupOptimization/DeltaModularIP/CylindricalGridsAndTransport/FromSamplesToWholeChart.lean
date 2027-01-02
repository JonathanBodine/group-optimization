import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CyclicTest.CyclicSample
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-- Lemma 9.5 (From samples to the whole chart). A common threshold and cost
work for sparse tests and for the alternative. Increasing embeddings select
m+1 out of n+1 columns, with the inherited cyclic order. -/
theorem fromSamplesToWholeChart (c : ℕ) :
    ∃ m₀ c' : ℕ, ∀ {m n : ℕ}, m₀ ≤ m+1 → m+1 ≤ n+1 →
      ∀ {J : Type} [Fintype J] (P : J → Bits (Fin (n+1))),
      ((∀ p : Fin (m+1) ↪o Fin (n+1), sparseDiff (fun j ↦ P j ∘ p) c) → sparseDiff P c') ∧
      ((∀ p : Fin (m+1) ↪o Fin (n+1), alternative (fun j ↦ P j ∘ p) c) → alternative P c') := by
  obtain ⟨w, sparse⟩ := Shared.CyclicTest.sampleSparse c
  obtain ⟨b, u, both⟩ := Shared.CyclicTest.sampleBoth c
  refine ⟨max w u, max c b, ?_⟩
  intro m n big le J _ P
  have mn := Nat.le_of_succ_le_succ le
  constructor
  · intro small
    obtain ⟨W, dim, fit⟩ := sparse ((le_max_left _ _).trans big) mn P small
    exact ⟨W, dim.trans (le_max_left _ _), fit⟩
  · intro small
    rcases both ((le_max_right _ _).trans big) mn P small with ⟨W, dim, fit⟩ | ⟨B, lam, dim⟩
    · exact Or.inl ⟨W, dim.trans (le_max_right _ _), fit⟩
    · exact Or.inr ⟨B, lam, dim.trans (le_max_right _ _)⟩

end GroupOptimization.DeltaModularIP.Disk
end
