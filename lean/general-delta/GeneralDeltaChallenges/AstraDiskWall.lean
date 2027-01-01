import GeneralDeltaChallenges.BrickWall

/-! # Connectivity after deleting one elementary wall edge (D.4) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Wall BoxGrid Tracks Relations Subdivision
open scoped Classical

variable {r : ℕ}


def Incident (v : Site r) (e : Link r) := lo r e = v ∨ hi r e = v

def WallConnectivity : Prop :=
  ∀ r, 2 ≤ r →
    (∀ v : Site r, ∃ e f, e ≠ f ∧ Incident v e ∧ Incident v f) ∧
    ∀ d : Link r, Tied (fun e : {e // e ≠ d} ↦ lo r e.val)
      (fun e ↦ hi r e.val) Set.univ

end GroupOptimization.GeneralDeltaIP.Astra.Disk
