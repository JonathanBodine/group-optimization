import GeneralDeltaChallenges.HeightScheme
import GeneralDeltaIP.MirrorCuts.Results
import GeneralDeltaIP.HeightErase.Results
import GeneralDeltaIP.HeightAnchor.Results
import GeneralDeltaIP.HeightOpposite.Results
import GeneralDeltaIP.HeightIndividual.Results
import GeneralDeltaIP.HeightBalanced.Results
import GeneralDeltaIP.GainInterior.Results

/-! # Taking one of many balanced cuts with bounded overlap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

theorem anchor : Anchor := anchorOf opposite
theorem shortDrop : ShortDrop := shortDropOf anchor
theorem localChange : LocalChange := localChangeOf reset

private theorem clear {H : ℕ} {D : Atlas n} {F : Finset (Fin n)}
    (ok : D.Valid) (clean : D.Clean F) (height : D.Bounded F H)
    (B : Finset D.V) (st : D.G.Stable B) :
    ∀ v ∈ B, D.Killed (F \ D.zone B (2*H)) v := by
  intro v hv x p onS hp
  obtain ⟨Z,sub,_,forced⟩ := anchor _ _ ok clean height B st v hv
  apply forced p hp.1
  intro j hj
  rw [← hp.2,Atlas.reads,dotProduct]
  apply sum_eq_zero
  intro i _
  by_cases h : D.z j i = 0
  · simp [realGain,h]
  rw [onS i ?_,mul_zero]
  intro hi
  have active : i ∈ D.live (F \ Z) j :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun mem ↦ (mem_sdiff.mp hi).2 (sub mem)⟩,h⟩
  simp [hj] at active

theorem longOptions : LongOptions := by
  intro q H d
  obtain ⟨b,cuts⟩ := mirrorCuts q (reach H (margin d) + 1)
  refine ⟨b,fun t ↦ ?_⟩
  obtain ⟨K,use⟩ := cuts t
  refine ⟨K,?_⟩
  intro n k D U F ok clean rep height pack long
  obtain ⟨B,good,overlap⟩ := use D.G pack long
  exact ⟨fun i ↦ F \ D.zone (B i) (2*H),fun i ↦ D.zone (B i) (reach H (margin d)),
    zoneOverlap _ _ _ ok.toLocal (fun i ↦ (good i).1) overlap,
    fun i ↦ localChange _ _ _ _ _ ok clean rep height (good i).1 (margin_pos d),
    fun i ↦ balanced _ _ _ _ _ ok rep sdiff_subset (good i).1 (good i).2
      (clear ok clean height _ (good i).1)⟩

end GroupOptimization.GeneralDeltaIP.Terrain
