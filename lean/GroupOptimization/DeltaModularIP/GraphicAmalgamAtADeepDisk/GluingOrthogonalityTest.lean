import GroupOptimization.DeltaModularIP.GraphicReadouts
import GroupOptimization.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Shared.Exterior.Observe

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

/-- Equation (D.6), Orthogonality test under gluing. Under the standing hypotheses
of Lemma D.52(1), membership of (y,x,v') in the new vertex relation is exactly
vanishing of this pairing on every compatible physical vector and potential.
The nonnegative error parameter plays no role in the test. -/
theorem gluingOrthogonalityTest [Fintype E] [Fintype Θ] [Fintype F] [Fintype V] [Fintype Θ₁]
    (S : System E Θ) (_b : ℕ) (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V)
    (y : Bits E) (x : Bits F) (v' : Bits Θ₁) :
    Sum.elim (Sum.elim y x) v' ∈ Sᵥ (adjoin S Γ θ θ₁) ↔
      ∀ w a', Sum.elim w (a' ∘ θ) ∈ S →
        y ⬝ᵥ w + (inc Γ x + push θ₁ v') ⬝ᵥ a' = 0 := by
  have pairing (w : Bits E) (a : Bits V) :
      Sum.elim (Sum.elim w (Γ.gradient a)) (a ∘ θ₁) ⬝ᵥ Sum.elim (Sum.elim y x) v' =
        y ⬝ᵥ w + (inc Γ x + push θ₁ v') ⬝ᵥ a := by
    have ext : push θ₁ v' ⬝ᵥ a = v' ⬝ᵥ (a ∘ θ₁) :=
      Shared.Exterior.pushDot θ₁ v' a
    rw [dotProduct_comm, add_dotProduct, ext, inc, ← dotProduct_mulVec,
      LinearMap.toMatrix'_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rw [Sᵥ, dual_eq, Shared.Binary.mem_dual]
  constructor
  · intro h w a ha
    rw [← pairing]
    exact h _ ⟨(w, a), ha, rfl⟩
  rintro h _ ⟨⟨w, a⟩, ha, rfl⟩
  exact (pairing w a).trans (h w a ha)

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
