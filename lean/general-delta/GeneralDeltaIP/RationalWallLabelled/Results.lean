import GeneralDeltaChallenges.RationalWallLabelled
import GeneralDeltaIP.RationalWallOrient.Results
import GeneralDeltaIP.Replication.Spectrum
import GeneralDeltaIP.TableLabels.Results

/-! # Localizing the full original label set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall PotentialTable

theorem labelled : Labelled := by
  intro d p hd hp
  obtain ⟨a,b,c,r₀,ha,hb,hc,ht,loc⟩ := oriented d p hd hp
  refine ⟨a,b,c,r₀,ha,hb,hc,ht,?_⟩
  intro r tall E _ L hL wall excl
  obtain ⟨D,s,f,inj,proj⟩ := wall
  obtain ⟨F,inst,e,back⟩ := completion f inj
  have hit : copies (copies L e) Sum.inr = signed D s := by
    rw [copies_comp,show e ∘ Sum.inr = f from funext back,proj]
  have minor : HasMinor (modTwo L) (copies (modTwo L) e) :=
    (Minor.refl : Minor (modTwo L) (modTwo L)).has.relabel e
  refine ⟨D,s,F,inst,e,hit,?_⟩
  rw [← modTwo_copies e.surjective]
  exact loc r tall D _ s (by rwa [rho_copies e.surjective]) hit (by
    rw [modTwo_copies e.surjective]
    exact fun meet ↦ excl (minor.trans meet))

end GroupOptimization.GeneralDeltaIP.RationalWall
