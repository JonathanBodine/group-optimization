import GeneralDeltaChallenges.AstraDiskFaces

/-! # Drawing the node graph of a rural division (D.21) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk
open Set Function

/-- I indexes the incidences. E can be any choice of unordered incidence
pairs at the same flap, in particular the full node graph. Different
flaps joining the same nodes still give different edges. -/
def NodeDrawing : Prop :=
  ∀ {I F V E : Type} [Finite I] [Finite F] [Finite V] [Finite E]
    (a : I → F) (b : I → V), Injective (fun i ↦ (a i,b i)) →
    (∀ f, {i | a i = f}.ncard ≤ 3) →
    ∀ (p : F ⊕ V → Plane) (γ : I → ℝ → Plane),
      PlaneDrawing (Sum.inl ∘ a) (Sum.inr ∘ b) p γ →
      ∀ (u v : E → I), (∀ e, a (u e) = a (v e) ∧ u e ≠ v e) →
        Injective (fun e ↦ ({u e,v e} : Set I)) →
        ∃ J : E → Set Plane,
          Drawing (fun e ↦ p (.inr (b (u e)))) (fun e ↦ p (.inr (b (v e)))) J (range (p ∘ Sum.inr))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
