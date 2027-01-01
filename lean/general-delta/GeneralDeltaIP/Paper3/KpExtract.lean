import GeneralDeltaIP.Paper3.KpGainRegion
import GeneralDeltaIP.CliqueFoldList.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k n : ℕ} {U V R A : Space E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {T : E → Set M} {good : E → (M → Word k) → Prop} {Γ : Space (Fin k)}
  {h : E → M → Word k} {p : M ⊕ E → Word k} {r : E → M}
  {J : E → Set E} {slot : E → M → E}


def Releases (A : Space E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (T : E → Set M) (good : E → (M → Word k) → Prop) :=
  ∀ r h, RootChoice T r → Valid good h → ∃ (J : E → Set E) (slot : E → M → E),
    (∀ i, Slots (privateSpace A tag i) (tag ⁻¹' {i}) f g (T i) (r i)
      (fun v ↦ h i (r i) + h i v) (J i) (slot i)) ∧
    ∀ x ∈ A, support x ⊆ {e | e ∈ J (tag e)} → x = 0

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract
