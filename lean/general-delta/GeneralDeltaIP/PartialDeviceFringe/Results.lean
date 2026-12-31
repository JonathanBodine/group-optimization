import GeneralDeltaChallenges.PartialDeviceFringe
import GeneralDeltaIP.PartialDeviceCompress.Results

/-! # Transporting the protected union through a choice of polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem switch : Switch := by
  intro E F _ _ V W Z U R i S h pol dist agree turn
  rcases turn with rfl|rfl
  · exact ⟨W,Z,pol,dist,agree⟩
  refine ⟨dual W,dual Z,?_,by rwa [distance_dual],agree.2,?_⟩
  · rcases pol with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl (dual_dual _)
  simpa only [dual_dual] using agree.1

theorem applyQuotient : Apply := by
  intro E M C F _ _ _ _ t s f U R V W Z h X i clean display turn pol dist inj agree
  obtain ⟨W',Z',pol',dist',agree'⟩ := switch V W Z U R i _ h pol dist agree turn
  obtain ⟨I,inst,_,T,_,_,step,shares⟩ := compress t s _ f R V W' Z' h X (i ∘ Subtype.val)
    (QuotientDevice.frameOn _ _ _ _ clean display) (quotient_realizes display)
    pol' dist' (inj.comp Subtype.val_injective) agree'
  exact ⟨I,inst,T,step,shares⟩

end GroupOptimization.GeneralDeltaIP.PartialDevice
