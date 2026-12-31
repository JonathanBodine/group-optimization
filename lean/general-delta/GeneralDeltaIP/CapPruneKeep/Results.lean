import GeneralDeltaChallenges.CapPruneKeep
import GeneralDeltaIP.CapPruneProgress.Results
import GeneralDeltaIP.CapPrunePivot.Results
import GeneralDeltaIP.CapPruneStable.Results
import GeneralDeltaIP.PruneGrid.Results
import GeneralDeltaIP.Minors.Step

/-! # A binary matching argument for rational cap descent -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

set_option maxHeartbeats 350000 in
private theorem erase [Fintype E] (u : Bits E) (ud : u ∈ center (modTwo L) D)
    (live : restrictCoords (ZMod 2) W u ≠ 0) (wit : Witness L W D)
    (v : Bits E) (vw : v ∈ center (modTwo L) W) (same : Set.EqOn v u S) :
    ∃ x ∈ center (modTwo L) (D ∪ S), restrictCoords (ZMod 2) W x ≠ 0 := by
  obtain ⟨hu,hD⟩ := Wing.mem_center_iff.mp ud
  obtain ⟨hv,hW⟩ := Wing.mem_center_iff.mp vw
  refine ⟨u-v,Wing.mem_center_iff.mpr ⟨(modTwo L).sub_mem hu hv,?_⟩,?_⟩
  · rintro i (hi|hi)
    · rw [Pi.sub_apply,hD i hi,hW i (wit.1 hi),sub_self]
    rw [Pi.sub_apply,same hi,sub_self]
  rw [map_sub,show restrictCoords (ZMod 2) W v = 0 from
    funext fun i ↦ hW i i.property,sub_zero]
  exact live

set_option maxHeartbeats 350000 in
theorem step : Step := by
  rintro F _ B ⟨triple,thin,stable⟩ d m
  obtain ⟨i,projected⟩ := stable (Nat.log 2 d) m
  obtain ⟨j,pinned⟩ := stable (1 + Nat.log 2 d) i
  obtain ⟨l,matchable⟩ := thin j
  obtain ⟨n,many⟩ := triple l
  refine ⟨n,?_⟩
  intro E _ L cap large
  obtain ⟨W,S,_,dis,_,left,right,_⟩ := branches (modTwo L) _ (large.trans many)
  have restore (R : Set E) (minor : HasMinor (project (modTwo L) R) (B i)) :
      HasMinor (modTwo (project L R)) (B m) := by
    refine projected (project (modTwo L) R) (modTwo (project L R)) ?_ minor
    rw [distance_comm,distance_modTwo_project]
    exact (rank_loss_le_log_rho L R).trans (Nat.log_mono_right cap)
  by_cases early : rho (project L W) < rho L ∨ rho (project L W) ≤ 1
  · refine ⟨W,early,restore W ?_⟩
    exact pinned (project (modTwo L) W) (project (modTwo L) W) (by rw [distance_self]; exact Nat.zero_le _) (left.trans matchable.minor)
  push Not at early
  obtain ⟨D,x,wit,mem,live⟩ := pivot L W early.2 early.1
  obtain ⟨T,sub,⟨v,hv,same⟩,kept⟩ := thinInside _ _ _ S right matchable x
  refine ⟨D ∪ T,Or.inl (progress L W D (D ∪ T) wit Set.subset_union_left
    (erase x mem live wit v hv same)),restore (D ∪ T) ?_⟩
  refine returnPins (modTwo L) (B i) D T (dis.mono wit.1 sub) ?_
  refine pinned (project (center (modTwo L) W) T) (project (center (modTwo L) D) T) ?_ kept
  exact (distance_project_le _ _ T).trans
    ((cost L W D wit).trans (Nat.add_le_add_left (Nat.log_mono_right cap) _))

theorem stop : Stop := by
  intro F _ B good d m
  suffices aux : ∀ k : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ k + 1 → HasMinor (modTwo L) (B n) → Contains L (B m) by
    obtain ⟨n,go⟩ := aux d
    exact ⟨n,fun L cap large ↦ go L (cap.trans (Nat.le_succ _)) large⟩
  intro k
  induction k with
  | zero =>
    refine ⟨m,?_⟩
    intro E _ L low hit
    exact ⟨E,inferInstance,id,injective_id,by simpa using low,by simpa using hit⟩
  | succ d ih =>
    obtain ⟨j,prev⟩ := ih
    obtain ⟨n,go⟩ := step F B good (d+1+1) j
    refine ⟨n,?_⟩
    intro E _ L cap large
    obtain ⟨S,drop,hit⟩ := go L cap large
    obtain ⟨M,inst,f,inj,one,found⟩ := prev (project L S) (by omega) hit
    refine ⟨M,inst,Subtype.val ∘ f,Subtype.val_injective.comp inj,?_,?_⟩
    · rw [← copies_comp]; exact one
    rw [← copies_comp]; exact found

theorem gridCase : GridCase := stop _ _ ⟨threeGrids,thinGrids,stableGrid⟩

theorem coneCase : ConeCase := stop _ _ ⟨threeCones,thinCones,stableCone⟩

end GroupOptimization.GeneralDeltaIP.CapPrune
