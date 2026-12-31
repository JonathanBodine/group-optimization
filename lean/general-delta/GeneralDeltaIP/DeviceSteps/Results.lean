import GeneralDeltaIP.DeviceSteps.Reverse
import GeneralDeltaIP.DeviceLast.Results
import GeneralDeltaIP.DeviceWidth.Results

/-! # A width bound for joins after any two simultaneous compressions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

theorem twoSteps : TwoSteps := by
  intro k h g mono
  let g₁ := budget g h
  let g₂ := budget g₁ h
  have one := budget_mono mono h
  obtain ⟨b₂,last⟩ := largeJoin (k+2*h+2*h) h g₂ (budget_mono one h)
  obtain ⟨b₁,back₂⟩ := undoSecond (k+2*h) h b₂ g₁ one
  obtain ⟨b₀,back₁⟩ := undoFirst k h b₁ g mono
  let w := (g₂ (2+2*h)) + (moved g₁ h 2 + 3) + (moved g h 2 + 3 + h)
  refine ⟨b₀,w,?_⟩
  intro E M I _ _ _ U V W flags cuts step₁ step₂ join
  obtain ⟨flags₁,cuts₁⟩ := first k h g mono U V flags cuts step₁
  obtain ⟨flags₂,cuts₂⟩ := second _ h g₁ one V W flags₁ cuts₁ step₂
  apply back₁ U V flags cuts step₁
  · exact fun small ↦ (join.mono (a := moved g h 2 + 3 + h) (by unfold w; omega)).far
      (step₂.near small)
  exact back₂ V W flags₁ cuts₁ step₂
    (join.mono (by unfold w; omega)).far (last W flags₂ cuts₂ (join.mono (by unfold w; omega)))

theorem twoCompressions : TwoCompressions := by
  intro k h g mono
  obtain ⟨a,b,step⟩ := twoSteps k h g mono
  refine ⟨a,6*b+9,?_⟩
  rintro E M I _ _ _ U V W flags cuts step₁ step₂ ⟨R,J,S,p,d,join,left,right⟩
  apply step U V W flags cuts step₁ step₂
  exact ⟨R,J,S,p,d,join,fun near ↦ left.not_ge (productWidth _ b near),
    fun near ↦ right.not_ge (productWidth _ b near)⟩

end GroupOptimization.GeneralDeltaIP.Device
