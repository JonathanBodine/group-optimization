import GeneralDeltaChallenges.WallSteps
import GeneralDeltaIP.DeviceFeed.Results
import GeneralDeltaIP.Flags.Bounds

/-! # Combining two wall arguments with a common edit budget -/

namespace GroupOptimization.GeneralDeltaIP.Wall

open Binary Cap Saturation Relations Device Finset
open GroupOptimization.GeneralDeltaIP.Flag

variable {E M : Type} [Fintype E] {U : Space E} {V : Space M} {h H w : ℕ}

private theorem raise_step (step : Step U V h) (le : h ≤ H) : Step U V H := by
  obtain ⟨C,inst,t,s,Y,W,Z,f,fr,pol,edit,real,eq⟩ := step
  exact ⟨C,inst,t,s,Y,W,Z,f,fr,pol,edit.trans le,real,eq⟩

private theorem raise_join (join : WidthJoin U h (w+1)) (le : h ≤ H) : WidthJoin U H w := by
  obtain ⟨W,J,S,pol,edit,pair,left,right⟩ := join
  exact ⟨W,J,S,pol,edit.trans le,pair,(Nat.lt_succ_self w).trans left,
    (Nat.lt_succ_self w).trans right⟩

theorem combine : Combine := by
  intro P start finish D p g settings need
  -- Choose the second budget before requesting its width from the first stage.
  choose b done using fun h : ℕ ↦ finish (2*D + 4*h)
  let total (h : ℕ) := h + b h
  choose r complete using fun h : ℕ ↦ done h (need (total h) + 1) (Nat.succ_pos _)
  obtain ⟨H,n,beginning⟩ := start D p g settings r
  refine ⟨(range (H+1)).sup total,n,?_⟩
  intro E _ L test patch
  obtain ⟨h,le,M,inst,V,W,step,edit,pattern⟩ := beginning L test patch
  obtain ⟨count,cap⟩ := cappedFlags D L (rho_le_iff.mp test.1)
  have base : nonregularity (modTwo L) ≤ 2*D := count.trans (cap.trans (Nat.sub_le _ _))
  have after := (Device.first (2*D) h g settings.2.2.1 _ V base test.2.1 step).1
  have pol : Polarity V V := .inl rfl
  have flags : nonregularity W ≤ 2*D + 4*h :=
    (pol.flags edit after).trans (by omega)
  obtain ⟨I,inst',Z,compression,join⟩ := complete h W flags pattern
  have left : h ≤ total h := Nat.le_add_right _ _
  have right : b h ≤ total h := Nat.le_add_left _ _
  exact ⟨total h,Finset.le_sup (f := total) (mem_range.mpr (Nat.lt_succ_of_le le)),
    M,I,inst,inst',V,Z,raise_step step left,
    singleStep V V W Z _ pol (edit.trans left) compression,raise_join join right⟩

end GroupOptimization.GeneralDeltaIP.Wall
