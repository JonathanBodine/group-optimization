import GeneralDeltaIP.DeviceCliqueLimit.Basic
import GeneralDeltaIP.DeviceCliqueChoose.Results
import GeneralDeltaIP.DeviceFeed.Results
import GeneralDeltaIP.DeviceExtract.Results

/-! # Clique transfer in both polarities through one simultaneous compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

theorem replacements : Replacements := by
  intro s large
  obtain ⟨n,h⟩ := chooseThin s
  obtain ⟨live,co⟩ := gradientActive s large
  refine ⟨n,?_⟩
  intro E C _ U r J apart even small
  constructor
  · intro big
    obtain ⟨q,P,spec,thin⟩ := h U r J apart big
    exact small.1 (recover _ _ _ _ r J apart even spec thin live)
  intro big
  obtain ⟨q,P,spec,thin⟩ := h (dual U) r J apart big
  have raw : Survivor (dual U) q P (gradient s) := spec
  have dualSpec := raw.opposite
  rw [dual_dual] at dualSpec
  have largeDual := (recover _ _ _ _ r J apart even dualSpec thin co).dual
  rw [dual_dual] at largeDual
  exact small.2 largeDual

theorem compress : Compress := by
  intro p large
  obtain ⟨n,h⟩ := replacements p large
  refine ⟨n,?_⟩
  intro E M _ _ U V lack device
  obtain ⟨C,_,t,s,Y,f,fr,real,rfl⟩ := Device.normalize U V device
  obtain ⟨I,_,r,P,l,ap,ev,inj,dis,eq⟩ := Device.extract t s Y f fr U real
  apply h _ r _ ap ev
  apply lack.minor
  exact (Survivor.minor (q := l) (P := P) ⟨inj,dis.symm,eq⟩)

theorem graphLimit : GraphLimit := by
  intro p b large
  have enough : 3 ≤ (2*b+1)*p := large.trans (Nat.le_mul_of_pos_left p (by omega))
  obtain ⟨n,h⟩ := compress _ enough
  refine ⟨n,?_⟩
  intro E F M _ _ _ U W R L Z lack dist sub pol device
  exact h L Z (((edit U W p b lack dist).minor sub).change pol) device

end GroupOptimization.GeneralDeltaIP.DeviceClique
