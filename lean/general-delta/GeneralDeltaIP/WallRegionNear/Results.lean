import GeneralDeltaChallenges.WallRegionAttach
import GeneralDeltaIP.WallRegionAdmissible.Results

/-! # A second factor seeing ground in a sufficiently large window -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem nearLink : NearLink := by
  intro a m t P W c u large deep nodes h used v ne hit near
  refine ⟨⟨used,?_⟩,v,ne,hit,?_⟩
  · intro w nw hw
    apply nodes
    have dist := (locality a m t P h used v ne hit).2 w nw hw
    unfold far within close at dist near ⊢
    omega
  intro atGround
  have pos : m ≠ 0 := by
    intro eq
    have mode := P.mode
    rw [Mode,ite_eq_left eq] at mode
    obtain ⟨w,hw,act⟩ := used
    exact Set.disjoint_left.mp mode hw ⟨h,act,atGround⟩
  obtain ⟨g,hg,w,nw,hw,seen,clear⟩ := odd_in_gap large deep pos
  have tie := (locality a m t P g hg w nw hw).2
  refine ⟨g,⟨hg,?_⟩,seen,?_⟩
  · intro z nz active
    apply nodes
    have d := (clear _ (tie z nz active)).1
    unfold far within close at d ⊢
    omega
  intro hv
  apply (clear _ (tie v ne hv)).2
  unfold far within close at near ⊢
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
