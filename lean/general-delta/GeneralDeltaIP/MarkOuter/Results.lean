import GeneralDeltaIP.MarkOuter.Count
import GeneralDeltaIP.MarkOuter.Routes
import GeneralDeltaIP.MarkAnchor.Results
import GeneralDeltaIP.MarkSpine.Results
import GeneralDeltaIP.MarkOuterTest.Results

/-! # Disjoint routes from the sample to a common exterior line -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset ExitSelection
open scoped Classical

theorem outerArms : OuterArms := by
  intro ι C V _ _ _ G cog e a s d Y F T A L hs plentiful net pool ex sub sel size
  obtain ⟨p,anc⟩ := assign G cog e a net
  have large : 2 * (allowance s + s) ≤ Fintype.card C := by unfold plenty at plentiful; omega
  have card := Outer.count pool large ex sub sel size
  let D := sample Y L A
  have enough : 8 * ((border G D).ncard + (side e univ D).card + 1) ≤ Fintype.card C := by
    have marks := sample_card pool (sel.trans sub)
    have bound := sample_upper (A := A) (L := L) (fun _ h ↦ ex.count _ (sel h))
    rw [size] at marks bound
    have degree : d * s ≤ 3 * s := Nat.mul_le_mul_right _ (by rcases pool.degree with h|h <;> omega)
    have := pool.width_le
    unfold plenty at plentiful
    unfold D
    unfold width at bound this
    omega
  have big := largeSet G cog e a p D (border G D) net anc
    (sample_votes pool (sel.trans sub)).1 Set.Subset.rfl enough
  obtain ⟨m,l,line⟩ := findSpine G e p D big
  have esc := outerTest G cog e a s d Y F T A L p m l hs plentiful net anc pool ex sub sel size line
  refine ⟨m,l,Outer.routes line.line line.avoid ?_ ?_⟩
  · rw [card]
    rcases pool.degree with rfl|rfl <;> omega
  rw [← card] at esc
  exact esc

end GroupOptimization.GeneralDeltaIP.Mark
