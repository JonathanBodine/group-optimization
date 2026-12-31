import GeneralDeltaChallenges.DeviceSplit
import GeneralDeltaIP.DeviceWords.Results
import GeneralDeltaIP.GroupLiteral.Basic

/-! # A minimal equation exposes its reading by physical pins -/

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

theorem exposeWord : ExposeWord := by
  intro E M _ _ Y f j x hx read
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hy
    refine Wing.mem_center_iff.mpr ⟨⟨y,mem,rfl⟩,?_⟩
    rintro _ rfl
    rw [← read y mem]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : x i = 0
    · rw [h,zero_mul]
    rw [off i h,mul_zero]
  intro z hz
  obtain ⟨⟨y,hy,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
  apply Words.lift hy
  intro w hw
  obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hw.1
  have same := bits_equal (Set.Subset.antisymm sub (hx.2.2 _ mem hw.2.1 sub))
  rw [same,read y hy]
  exact zero _ rfl

end GroupOptimization.GeneralDeltaIP.Device
