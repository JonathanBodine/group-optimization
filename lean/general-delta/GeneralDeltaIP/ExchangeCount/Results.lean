import GeneralDeltaChallenges.ExchangeCount
import GeneralDeltaIP.ExchangeRun.Results
import GeneralDeltaIP.ExchangeTransfer.Results
import GeneralDeltaIP.ExchangeLabels.Results
import GeneralDeltaIP.DetourReduce.Results
import GeneralDeltaIP.DetourSub.Results

/-! # Counting tested vertices independently of the exchanged path length -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Binary Function Subdivision Detour Switch
open scoped Classical

theorem pathCount : PathCount := by
  intro d p b
  obtain ⟨h,c,count⟩ := Detour.onMinor d p
  refine ⟨h,3 * reserve b d + 1 + c,?_⟩
  intro F E V _ _ _ a z D f L T S cap proj ban bypass balanced near ha hz mobile test
  obtain ⟨H,rank,detect,large⟩ := transfer (source a D) (target z D) L T
    (nodes V D f '' S) (Set.range (internal V D f)) d b cap proj balanced near test
  have path : AtPath D f (readings (source a D) (target z D) (dual L) H) := by
    intro w hw zero
    apply detect w hw
    rintro _ ⟨j,rfl⟩
    exact zero j
  obtain ⟨J,inst,C,size,neutral,minor,odd⟩ := run a z D f L H proj bypass path
  let Y := {v ∈ S | oddAt (source a D) (target z D) (dual L) H (nodes V D f v)}
  have move : Mobile (source a (shorten D f)) (target z (shorten D f)) Y h := by
    intro R I _ _ budget x g inj sub
    exact mobile budget x g inj (fun _ hx ↦ (sub hx).1)
  have directBypass : Bypass (source a (shorten D f)) (target z (shorten D f))
      (direct D f) := subdivided a z (shorten D f) f (by simp [shorten]) bypass
  have bound := count _ _ _ C Y (.inl (a f)) L (fun hv ↦ ha hv.1) cap ban
    directBypass neutral minor move (fun v hv ↦ odd v
      (fun eq ↦ ha (eq ▸ hv.1)) (fun eq ↦ hz (eq ▸ hv.1)) hv.2)
  have inj : Injective (nodes V D f) := fun _ _ eq ↦
    Sum.inl.inj ((labels (V := V) D f).1.1 (a₁ := .inl _) (a₂ := .inl _) eq)
  have eq : {v ∈ nodes V D f '' S | oddAt (source a D) (target z D) (dual L) H v} =
      nodes V D f '' Y := by
    ext v
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,live⟩
      exact ⟨u,⟨hu,live⟩,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1,rfl⟩,hu.2⟩
  rw [eq] at large
  simp only [Set.ncard_image_of_injective _ inj] at rank large
  omega

end GroupOptimization.GeneralDeltaIP.PathExchange
