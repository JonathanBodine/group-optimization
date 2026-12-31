import GeneralDeltaChallenges.WallRegionRoots
import GeneralDeltaIP.PerimeterBox.Results
import GeneralDeltaIP.PathSum.Results

/-! # Grounding the wall outside the paths hit by a shore -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Relations Subdivision Tracks Wall Perimeter
open scoped Classical

theorem vanish : Vanish := by
  intro r size D A o u pinned flat
  have ends (i : Link r) : u (.inl (lo r i)) = u (.inl (hi r i)) := by
    by_cases hit : i ∈ A
    · rw [pinned _ ⟨_,.inr (.inl ⟨i,hit,rfl⟩),rfl⟩,
        pinned _ ⟨_,.inr (.inr ⟨i,hit,rfl⟩),rfl⟩]
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← pathSum (lo r) (hi r) D u i]
    exact Finset.sum_eq_zero fun j _ ↦ flat ⟨i,j⟩ hit
  have inside (P : Site r) : P ∈ box col row 1 (2*r) 1 r := by
    obtain ⟨a,b,c,d,_⟩ := (wallPoints r).1 P
    exact ⟨a,b,c,d⟩
  have sites (P : Site r) : u (.inl P) = 0 := by
    have same := rectTied r 1 (2*r) 1 r le_rfl (by omega) le_rfl le_rfl (by omega)
      le_rfl (u ∘ Sum.inl) (fun i _ _ ↦ ends i) P (inside P) o (inside o)
    exact same.trans (pinned _ ⟨o,.inl rfl,rfl⟩)
  rintro (P|⟨i,j⟩) away
  · exact sites P
  have out : i ∉ A := fun hi ↦ away ⟨i,hi,rfl⟩
  -- Along a missed path the source of each next step stays at ground.
  have follow (k : Fin (D i + 1)) : u (source (lo r) D ⟨i,k⟩) = 0 := by
    induction k using Fin.induction with
    | zero => exact sites _
    | succ k ih =>
      have eq : u (target (hi r) D ⟨i,k.castSucc⟩) = u (source (lo r) D ⟨i,k.castSucc⟩) :=
        sub_eq_zero.mp (flat ⟨i,k.castSucc⟩ out)
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using eq.trans ih
  exact follow j.succ

theorem rootsBound : Roots := by
  intro r D A o
  refine ⟨?_,Set.ncard_image_le⟩
  unfold roots
  rw [two_mul]
  exact le_trans Set.ncard_image_le ((Set.ncard_insert_le ..).trans
    (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le)) _))

end GroupOptimization.GeneralDeltaIP.WallRegion
