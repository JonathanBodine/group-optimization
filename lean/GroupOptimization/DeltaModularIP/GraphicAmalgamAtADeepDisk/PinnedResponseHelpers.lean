import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundarySystems

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

/-! ## Responses in the proof of Theorem 9.10 -/

variable {𝓘 : Type}

/-- Potentials with identical input data differ by an allowed translation. -/
theorem pinnedResponse_aux_shift (Ssp : System E Θ) (hinv : TranslationInvariant Ssp)
    (ι : Bits Θ →ₗ[ZMod 2] Bits 𝓘) (hker : ∀ a, ι a = 0 ↔ ∃ c, ∀ i, a i = c) :
    ∀ a, ι a = 0 → Sum.elim (0 : Bits E) a ∈ Ssp := by
  intro a ha
  obtain ⟨c,hc⟩ := (hker a).mp ha
  have eq : Sum.elim (0 : Bits E) a = c • Sum.elim (0 : Bits E) (1 : Bits Θ) := by
    funext i
    cases i <;> simp [hc]
  rw [eq]
  exact Ssp.smul_mem _ hinv

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
