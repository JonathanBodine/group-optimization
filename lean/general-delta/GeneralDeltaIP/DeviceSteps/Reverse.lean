import GeneralDeltaIP.DeviceSteps.Forward
import GeneralDeltaIP.DeviceOutside.Results
import GeneralDeltaIP.DeviceRestore.Results

/-! # Restoring the two pre-compression distances -/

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

theorem undoFirst : UndoFirst := by
  intro k h a g mono
  obtain ⟨b,bound⟩ := restore (k+2*h) a (moved g h 2)
  refine ⟨h+b,?_⟩
  rintro E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ big low
  apply pol.restore dist
  apply bound _ _ _ _ fr _ real (pol.flags dist flags) low
  have size := sizeEdit U W Z g h mono cuts pol dist
  intro c
  have small := (size (t ⁻¹' {c})).trans (moved_mono mono h (deviceCut _ _ _ _ fr _ real c))
  have dim (A : Set E) (ha : Nat.card A ≤ moved g h 2) :
      finrank (ZMod 2) (project Z A) ≤ moved g h 2 := by
    rw [Nat.card_eq_fintype_card] at ha
    exact (project Z A).finrank_le.trans (by rwa [finrank_pi])
  rcases min_le_iff.mp small with left|right
  · exact (regularDistance_le_finrank _).trans (dim _ left)
  exact (big (.inl ((shortOutside _ _ _ _ fr _ real c _).1 (dim _ right)))).elim

theorem undoSecond : UndoSecond := by
  intro k h a g mono
  obtain ⟨b,bound⟩ := restore (k+2*h) a (moved g h 2)
  refine ⟨h+b,?_⟩
  rintro E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ big low
  apply pol.restore dist
  apply bound _ _ _ _ fr _ real (pol.flags dist flags) low
  have rank := rankEdit U W Z g h mono cuts pol dist
  intro c
  have small := moved_mono mono h (deviceCut _ _ _ _ fr _ real c)
  rcases rank (t ⁻¹' {c}) with left|right
  · exact (left.mono small).near.distance
  exact (big ((shortOutside _ _ _ _ fr _ real c _).2 (right.mono small))).elim

theorem Step.near [Fintype E] [Fintype M] {h a : ℕ} (step : Step U V' h)
    (small : Tight U a) : Near V' (a+h) := by
  obtain ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ := step
  apply fr.near real
  apply Tight.edit _ dist
  rcases pol with rfl | rfl
  · exact small
  exact small.dual

end GroupOptimization.GeneralDeltaIP.Device
