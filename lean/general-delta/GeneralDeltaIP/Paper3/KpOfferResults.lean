import GeneralDeltaIP.Paper3.KpOfferLift

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical


/-- The release and scalar supply on the original boundary. The same
choices of physical vector readings work for every projected system. -/
theorem first_supply {E M : Type} [Fintype E] [Fintype M] [Nonempty E]
    {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    (disp : SplitDisplay U Q l tag A W f g)
    (proj : Space (Fin k) → Bits (Fin k) →ₗ[ZMod 2] Bits (Fin k))
    (ker : ∀ Γ, LinearMap.ker (proj Γ) = Γ)
    (σ : Space (Fin k) → Fin k → E → Bits M) (F : Space (Fin k) → Fin k → E → Set M)
    (sys : ∀ Γ β, ScalarSystem A tag f ((proj Γ).comp g) β (σ Γ β) (F Γ β)) :
    ∃ good, Kp.Gain.Supply (boundary A tag f) good proj (fun Γ β ↦ offer (σ Γ β) (F Γ β)) ∧
      Extract.Releases A tag f g (boundary A tag f) good := by
  refine ⟨Offer.Good A tag f g,⟨Offer.live disp,fun _ _ valid ↦ Offer.shift valid,ker,
    fun Γ β _ valid ↦ Offer.down disp (sys Γ β) valid,?_⟩,Offer.releases disp⟩
  intro Γ β w choice
  choose a z good eq using Offer.local_triple disp (sys Γ β) choice
  exact ⟨fun i ↦ a i 0,fun i ↦ a i 1,fun i ↦ a i 2,z,fun i ↦ good i 0,
    fun i ↦ good i 1,fun i ↦ good i 2,eq⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
