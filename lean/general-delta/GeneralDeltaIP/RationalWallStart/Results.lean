import GeneralDeltaChallenges.RationalWallStart
import GeneralDeltaIP.SignLiftExtract.Results
import GeneralDeltaIP.RationalWallLabelled.Results
import GeneralDeltaIP.WallStart.Results

/-! # A common localized display from a large binary grid minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall Device

theorem ready : Ready := by
  intro d p hd hp
  obtain ⟨a,b,c,r₀,ha,hb,hc,ht,loc⟩ := labelled d p hd hp
  refine ⟨a,b,c,r₀,ha,hb,hc,ht,?_⟩
  intro r tall
  obtain ⟨n,choose⟩ := SignLift.extract d p r
  refine ⟨n,?_⟩
  intro E _ L cap left right minor
  rcases choose L cap right minor with hit|hit
  · exact Or.inl (loc r tall L cap hit left)
  exact Or.inr (loc r tall (dual L) (by rwa [rho_dual]) hit (by rwa [modTwo_dual]))

theorem firstStep : FirstStep := by
  intro P build d p g cfg need
  obtain ⟨a,b,c,r₀,ha,hb,hc,_,loc⟩ := ready d p cfg.1 cfg.2.1
  obtain ⟨H,r₁,go⟩ := build d p g cfg a b c ha hb hc need
  obtain ⟨n,draw⟩ := loc (max r₀ r₁) (le_max_left _ _)
  refine ⟨H,n,?_⟩
  rintro E _ L test ⟨S,_,grid⟩
  have large := (Minor.refl.has.project S).trans grid
  rcases draw L test.1 test.2.2.1 test.2.2.2 large with hit|hit
  · exact go _ (le_max_right _ _) L test hit
  have dualStart := go _ (le_max_right _ _) (dual L) (dualTest _ _ _ L test) hit
  rw [modTwo_dual] at dualStart
  obtain ⟨h,le,M,inst,V,W,step,edit,pattern⟩ := dualStart
  exact ⟨h,le,M,inst,V,W,dualStep _ _ _ step,edit,pattern⟩

theorem fromDisplay : FromDisplay :=
  fun P build finish ↦ exclusion (combine P (firstStep P build) finish)

end GroupOptimization.GeneralDeltaIP.RationalWall
