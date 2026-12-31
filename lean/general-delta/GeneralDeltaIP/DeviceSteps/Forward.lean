import GeneralDeltaChallenges.DeviceWidth
import GeneralDeltaIP.DeviceEdits.Results
import GeneralDeltaIP.DeviceMove.Results
import GeneralDeltaIP.DeviceExtract.Results

/-! # Following the small side of each cut through two operations -/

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
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem budget_mono {g : ℕ → ℕ} (mono : Monotone g) (h : ℕ) : Monotone (budget g h) :=
  fun _ _ le ↦ Nat.add_le_add (moved_mono mono h le) le

theorem first : First := by
  rintro k h g mono E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,hu,rfl⟩
  exact ⟨(compressionFlags _ _ _ _ fr _ hu).trans (pol.flags dist flags),
    sizeToRank _ _ _ _ fr _ hu _ (moved_mono mono h) (sizeEdit U W Z g h mono cuts pol dist)⟩

theorem second : Second := by
  rintro k h g mono E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,hu,rfl⟩
  exact ⟨(compressionFlags _ _ _ _ fr _ hu).trans (pol.flags dist flags),
    rankToNear _ _ _ _ fr _ hu _ (moved_mono mono h) (rankEdit U W Z g h mono cuts pol dist)⟩

theorem WideJoin.mono [Fintype E] {a b h : ℕ} (join : WideJoin U h b) (le : a ≤ b) :
    WideJoin U h a := by
  obtain ⟨W,J,S,pol,edit,join,left,right⟩ := join
  exact ⟨W,J,S,pol,edit,join,fun ⟨R,p,cost⟩ ↦ left ⟨R,p,cost.trans le⟩,
    fun ⟨R,p,cost⟩ ↦ right ⟨R,p,cost.trans le⟩⟩

theorem WideJoin.far [Fintype E] {b h : ℕ} (join : WideJoin U h b) : ¬ Near U b := by
  obtain ⟨_,_,S,_,_,_,left,_⟩ := join
  exact fun near ↦ left (near.project S)

end GroupOptimization.GeneralDeltaIP.Device
