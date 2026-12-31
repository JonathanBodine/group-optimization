import GeneralDeltaChallenges.RailOrder
import GeneralDeltaIP.RailsOrder.Results

/-! # The orders of strips along a track and between tracks -/

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Records Rails SquareTest

variable {R : Type} {n p : ℕ}

theorem strip_sub (v : Fin (p*4) → R → Rim n) (i : Fin p) (a : R) :
    strip v i a ⊆ track v a := by
  have sub : positions v i a ⊆ roles v a := by
    rintro _ ⟨b,together,rfl⟩
    exact ⟨item i b.1,b.2,together,rfl⟩
  rintro _ ⟨x,hx,y,hy,lo,hi⟩
  exact ⟨x,sub hx,y,sub hy,lo,hi⟩

theorem lt_item {i j : Fin p} (e : i < j) (a b : Fin 4) : item i a < item j b := by
  simp [item,Fin.lt_def,finProdFinEquiv]
  omega

theorem inOrder : InOrder := by
  intro R n p v ord i j ij a
  obtain ⟨equiv,order⟩ := cohorts v (by omega) ord
  have cmp {x y} (hx : x ∈ positions v i a) (hy : y ∈ positions v j a) :
      before (forward v a) x y := by
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨c,hc,rfl⟩ := hy
    rw [← (order _ _ hb).1]
    exact (order _ _ (equiv.trans hb (equiv.symm hc))).2 _ _ (lt_item ij b.1 c.1)
  rintro x ⟨s,hs,t,ht,sx,xt⟩ y ⟨u,hu,w,hw,uy,yw⟩
  have up := cmp ht hu
  have down := cmp hs hw
  cases h : forward v a
  · rw [h] at down
    exact yw.trans_lt (lt_of_lt_of_le (show w < s from down) sx)
  · rw [h] at up
    exact xt.trans_lt (lt_of_lt_of_le (show t < u from up) uy)

theorem stripOrderOf (trackOrder : TrackOrder) : StripOrder := by
  intro R n p v ord i j a b diff
  have size : 3 ≤ p*4 := by have := i.isLt; omega
  apply Set.disjoint_left.mpr
  intro x xi xj
  by_cases ab : together v a b
  · have ij := diff.resolve_right (not_not.mpr ab)
    have equiv := (cohorts v size ord).1
    have change : positions v j b ⊆ positions v j a := by
      rintro _ ⟨c,hc,rfl⟩
      exact ⟨c,equiv.trans hc (equiv.symm ab),rfl⟩
    obtain ⟨s,hs,t,ht,sx,xt⟩ := xj
    have xj' : x ∈ strip v j a := ⟨s,change hs,t,change ht,sx,xt⟩
    have bad : before (forward v a) x x := by
      rcases lt_or_gt_of_ne ij with lt | gt
      · exact inOrder v ord i j lt a x xi x xj'
      · exact inOrder v ord j i gt a x xj' x xi
    cases h : forward v a <;> simp [before,h] at bad
  have xa := strip_sub v i a xi
  have xb := strip_sub v j b xj
  rcases trackOrder v size ord a b ab with lt | gt
  · exact lt_irrefl x (lt x xa x xb)
  · exact lt_irrefl x (gt x xb x xa)

end GroupOptimization.GeneralDeltaIP.RailOrder
