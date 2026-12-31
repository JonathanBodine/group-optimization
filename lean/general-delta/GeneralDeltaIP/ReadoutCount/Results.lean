import GeneralDeltaChallenges.ReadoutFlags
import GeneralDeltaIP.FlagChain.Results
import GeneralDeltaIP.DeviceGrade.Results

/-! # Counting obstructed readings along a reverse flag -/

namespace GroupOptimization.GeneralDeltaIP.Readout

open Relations Block Replication
open GroupOptimization.GeneralDeltaIP.Flag

theorem count : Count := by
  rintro X E M _ _ n k f p ⟨U,showU,bound⟩ badLayer
  let F (t : ℕ) : Set E := {e | ∃ j : Fin n, n ≤ j.val + t ∧ e ∈ Set.range (p j)}
  have mono : Monotone F := by
    rintro s t le e ⟨j,hj,mem⟩
    exact ⟨j,by omega,mem⟩
  refine le_trans (chain_le U F n mono ?_) bound
  intro t lt reg
  let i : Fin n := ⟨n - (t+1),by omega⟩
  have index (j : Fin n) : i < j ↔ n ≤ j.val + t := by
    simp only [Fin.lt_def,i]
    omega
  have keep (y : Bits E) :
      read (ZMod 2) (p i) (Device.keep (F (t+1)) y) = y ∘ p i := by
    funext a
    have mem : p i a ∈ F (t+1) := ⟨i,by dsimp [i]; omega,a,rfl⟩
    exact Set.indicator_of_mem mem y
  have regular := Replication.regular (p i) ((Device.paddedGrade U _ _).mpr reg)
  apply badLayer i
  refine ⟨_,?_,((vanishing _).mpr regular).le⟩
  intro z
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
    obtain ⟨x,rfl⟩ := (showU y).mp mem
    exact ⟨⟨x,fun j hj a ↦ zero _ ⟨j,(index j).mp hj,a,rfl⟩⟩,(keep _).symm⟩
  · rintro ⟨⟨x,zero⟩,rfl⟩
    have pin : f x ∈ center U (F t) := by
      refine Wing.mem_center_iff.mpr ⟨(showU _).mpr ⟨x,rfl⟩,?_⟩
      rintro _ ⟨j,hj,a,rfl⟩
      exact zero j ((index j).mpr hj) a
    exact ⟨_,⟨f x,pin,rfl⟩,keep _⟩

end GroupOptimization.GeneralDeltaIP.Readout
