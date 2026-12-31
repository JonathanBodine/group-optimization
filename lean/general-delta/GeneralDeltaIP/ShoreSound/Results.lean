import GeneralDeltaChallenges.ShoreAttempt
import GeneralDeltaIP.PortStack.Results
import GeneralDeltaIP.ShoreFit.Results
import GeneralDeltaIP.ShoreCompatible.Results

/-! # Correctness of every successful attempt and the rejection certificate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open private allowed_of_respects from GeneralDeltaIP.PortFinish.Results

set_option maxHeartbeats 800000 in
theorem sound : Sound := by
  intro n f r h k S p D e F H part good eq panel cap
  let L := Cap.rowSpace H
  have val (i) := (good i).1
  have fit := fittedSpace _ _ _ good e eq
  have rep := forward _ _ _ panel H
  have bound : Cap.rho (copies L e.symm) ≤ h := by
    rw [rho_copies e.symm.surjective]
    exact cap
  constructor
  · rw [rep,PortMap.code,rho_copies (ports n).surjective,(compress val _ fit).2]
    exact bound
  intro y ok
  rcases conclude val _ _ _ H panel fit y ok with fail|⟨t,A,exactY,ans,stack,dyad,wing⟩
  · subst y
    refine .inl ⟨?_,rfl⟩
    intro cov
    obtain ⟨W,dist,view⟩ := cov
    have compat := compatibleSpace _ _ _ _ good view
    rw [← eq] at compat
    have diff : distance (modTwo (copies L e.symm)) (copies W e.symm) ≤ k := by
      rw [modTwo_copies e.symm.surjective]
      exact (distance_map_le (modTwo L) W (Replication.read (ZMod 2) e.symm)).trans dist
    have hit := (start (h := h) (k := k) val (ports n) _ (copies W e.symm) fit bound diff compat).2.2
    rw [← rep] at hit
    rcases ok with no|⟨_,_,_,bad⟩
    · exact no.1 hit
    simp [noResult,withResult] at bad
  subst y
  have base : allowed ℚ D (copies (Cap.rowSpace (H * F.X)) (ports n).symm) := by
    rw [rep,show copies (PortMap.code ℚ D (ports n) (copies L e.symm)) (ports n).symm =
        coefficients ℚ D (copies L e.symm) from copies_leftInverse _ (ports n).apply_symm_apply]
    exact (roundTrip val _ fit).1
  have okA := allowed_of_respects (ports n) base ans.exactAdd
  refine .inr ⟨_,data S D F A,wing.2.2,?_,rfl⟩
  exact ⟨S,p,D,e,f,t,F,A,part,val,eq,panel,ans.simple,ans.root,ans.packing,okA,stack,
    rfl,wing.1,wing.2.1,dyad,rfl⟩

end GroupOptimization.GeneralDeltaIP.Shore
