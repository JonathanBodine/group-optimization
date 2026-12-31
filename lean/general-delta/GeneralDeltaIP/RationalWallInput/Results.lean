import GeneralDeltaChallenges.RationalWallInput
import GeneralDeltaIP.RationalWallLoss.Results
import GeneralDeltaIP.RationalWallComplete.Results
import GeneralDeltaIP.RationalWallClique.Results
import GeneralDeltaIP.PerimeterLocal.Results
import GeneralDeltaIP.Flags.Bounds
import GeneralDeltaIP.FlagLipschitz.Results
import GeneralDeltaIP.Cost.Basic

/-! # Cost of completing the steps and of the first edit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

theorem fullSteps : FullSteps := by
  intro F _ r d p D L hyp
  let f := Sum.inr (α := F) (β := Steps D)
  have inj : Injective f := Sum.inr_injective
  obtain ⟨incl,cost⟩ := projectionLoss L f inj
  obtain ⟨U,sub,proj,change⟩ := complete (modTwo L) f _ inj incl
  have bound := change.le.trans (cost.trans (Nat.log_mono_right hyp.1))
  refine ⟨U,sub,bound,?_,fun clique ↦ hyp.2.2 (nearClique U (modTwo L) p _ ?_ clique)⟩
  · change copies U f = _
    rw [proj,show copies L f = _ from hyp.2.1,paths,tensionReduction]
    rfl
  rwa [distance_comm]

theorem initial : Initial := by
  intro d p
  obtain ⟨k,b,r₀,pos,pos',_,build⟩ := firstLocal ((2 * Nat.log 2 d + 1)*p)
  refine ⟨k,Nat.log 2 d + b,max r₀ 10,pos,by omega,by omega,?_⟩
  intro r tall D F _ L hyp
  obtain ⟨U,_,bound,proj,exclude⟩ := fullSteps r d p D L hyp
  obtain ⟨H,inst,T,q,B,faith,ev,few,edit,parts⟩ :=
    build r (by omega) D U proj exclude
  exact ⟨H,inst,T,q,B,faith,ev,few,(distance_triangle _ _ _).trans (Nat.add_le_add bound edit),parts⟩

theorem flags : Flags := by
  intro E _ L X d b cap cost
  obtain ⟨le,le'⟩ := cappedFlags d L (rho_le_iff.mp cap)
  have change := Flag.lipschitz X (modTwo L)
  have bound := codimSum_le_twice_distance X (modTwo L)
  rw [distance_comm] at bound
  omega

end GroupOptimization.GeneralDeltaIP.RationalWall
