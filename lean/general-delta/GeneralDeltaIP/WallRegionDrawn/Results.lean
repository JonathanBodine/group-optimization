import GeneralDeltaChallenges.WallRegionWindow
import GeneralDeltaIP.WallRegionLocated.Results
import GeneralDeltaIP.WallRegionRoots.Results
import GeneralDeltaIP.WallRegionPlace.Results
import GeneralDeltaIP.BrickPlace.Results

/-! # The steps and potentials of a window inside a panel -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Replication Subdivision Wall Perimeter
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t}

theorem linkLoc {e : P.Labels} {i : Steps P.D} (eq : e.val = Sum.inr i) :
    P.loc e = {lo P.r i.1,hi P.r i.1} := by
  rcases e.property with ⟨_,_,he⟩ | ⟨_,⟨k,rfl⟩,he⟩
  · exact (Sum.inl_ne_inr (he.trans eq)).elim
  have val : P.steps k = e := Subtype.ext he
  have stepEq : step P.D P.l k = i := Sum.inr.inj (he.trans eq)
  rw [← val,stepSites a m t P k,← stepEq]
  simp only [step,P.shift.left,P.shift.right]

private theorem link_exists (W : Window P) : Nonempty (Link W.h) := by
  obtain ⟨_,e,_⟩ := Brick.place W.h
  have high := W.high
  let i : Fin (W.h-1) := ⟨0,by omega⟩
  exact ⟨e (i,i) 0⟩

theorem drawn : Drawn := by
  intro a m t P W
  obtain ⟨inj,_,_,_,eq⟩ := restrict P.r W.h W.x W.y P.D W.p W.l W.placed
  refine ⟨fun _ _ h ↦ inj (Sum.inr.inj (congrArg Subtype.val h)),?_,?_,?_,?_⟩
  · have full : copies (wallSpace P.D P.T) Sum.inr =
        paths (ZMod 2) (lo P.r) (hi P.r) P.D := PotentialTable.projection _ _ P.T P.faithful
    rw [← eq,← full,copies_comp]
    exact copies_comp (wallSpace P.D P.T) Subtype.val W.edges
  · obtain ⟨i⟩ := link_exists W
    exact ⟨_,⟨i,0⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩
    change P.loc (W.edges i) ⊆ Set.range W.p
    rw [linkLoc (i := step P.D W.l i) rfl]
    simp only [step,W.placed.left,W.placed.right]
    exact Set.insert_subset (Set.mem_range_self _) (Set.singleton_subset_iff.mpr
      (Set.mem_range_self _))
  rintro e ⟨⟨i,j⟩,he⟩ sub
  rw [linkLoc he] at sub
  have inside : i ∈ Set.range W.l := (fill _ _ _ _ W.p W.l W.placed).2 i
    (sub (Set.mem_insert ..)) (sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨k,rfl⟩ := inside
  exact ⟨⟨k,j⟩,Subtype.ext he.symm⟩

theorem equalized : Equalized := by
  intro a m t P W x flat
  obtain ⟨i⟩ := link_exists W
  let o := lo W.h i
  let u := fun v ↦ x (.inr (node P.D W.p W.l v))
  let b := u (.inl o)
  let w := fun v ↦ u v - b
  obtain ⟨_,_,left,right,_⟩ := restrict P.r W.h W.x W.y P.D W.p W.l W.placed
  refine ⟨b,?_⟩
  rintro _ ⟨v,rfl⟩
  apply sub_eq_zero.mp
  refine vanish W.h W.high (P.D ∘ W.l) ∅ o w ?_ ?_ v (by simp [exceptions])
  · simp [roots,w,b]
  intro e _
  have h := flat (W.edges e) ⟨e,rfl⟩
  change x (.inr (target (hi P.r) P.D (step P.D W.l e))) -
    x (.inr (source (lo P.r) P.D (step P.D W.l e))) = 0 at h
  rw [left,right,sub_eq_zero] at h
  change w (target (hi W.h) (P.D ∘ W.l) e) - w (source (lo W.h) (P.D ∘ W.l) e) = 0
  unfold w u
  rw [h,sub_self]

end GroupOptimization.GeneralDeltaIP.WallRegion
