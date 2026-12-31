import GeneralDeltaIP.ConeWidth.Restriction
import GeneralDeltaIP.NarrowPins.Results

/-!
# Pinning the TU block in the signed width argument

Perform an induction on gain rank. If the compressed direction is
nonzero, a detection threshold for the entire compressed rank bounds
the width. Two one-sided residuals give pins on which the gain rank
strictly decreases, after taking the collective support.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

namespace ConeWidth

theorem by_rank (k d M : ℕ) (hd : 0 < d) (hm : 0 < M) :
    ∃ c, KillAt k d M c := by
  induction k with
  | zero =>
    refine ⟨0,transfer hd ?_⟩
    intro N h r T W hr _ _ b _
    exact zero (funext fun i ↦ by have := i.isLt; omega)
  | succ k ih =>
    obtain ⟨c,step⟩ := ih
    obtain ⟨K,detect⟩ := detects (k+1) d M hd hm
    refine ⟨2*K+c,transfer hd ?_⟩
    intro N h r T W hr reg frame b kill
    by_cases le : r ≤ k
    · exact (step _ _ reg frame.joint_cap ((eq_rank_le T W).trans le) _ kill).mono
        (Nat.le_add_left ..)
    have eq : r = k+1 := by omega
    subst r
    by_cases hb : b = 0
    · exact zero hb
    have narrow : ¬ Wide (sites T W univ 1) (K : ℝ) := by
      intro wide
      obtain ⟨x,bx,tx,dv,nz⟩ := detect T W reg frame wide b hb
      exact nz (kill x bx tx dv)
    obtain ⟨a,S,ha,size,ann⟩ := narrowPins T W reg narrow
    have rank := collectiveLoss T W _ a ha ann
    exact (loss step reg frame kill S (Nat.le_of_lt_succ rank)).mono (Nat.add_le_add size le_rfl)

end ConeWidth

theorem tuAnnihilation : TUAnnihilation := by
  intro r d M hd hm
  obtain ⟨c,step⟩ := ConeWidth.by_rank r d M hd hm
  exact ⟨c, fun T W reg joint b kill ↦ step T W reg joint (eq_rank_le T W) b kill⟩

end GroupOptimization.GeneralDeltaIP.Gain
