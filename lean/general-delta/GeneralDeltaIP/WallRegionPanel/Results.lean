import GeneralDeltaChallenges.WallRegionPanel
import GeneralDeltaIP.WallRegionCoverage.Results
import GeneralDeltaIP.WallRegionParts.Results
import GeneralDeltaIP.WallRegionMode.Results

/-! # Obtaining a regular panel with a controlled fringe -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Saturation PortCut Tracks

theorem exactSteps : Exact := by
  intro a m t P
  exact projection P.r P.x P.y t P.D P.p P.l P.T P.q P.shift P.faithful

theorem build : Build := by
  intro I _ L r a b c s hc high large given
  obtain ⟨D,_,F,inst,e,_,located⟩ := given
  obtain ⟨H,_,T,q,_,o,k,i,j,n,hk,_,dist,long,good,both⟩ := located
  obtain ⟨faith,even,locality,remote,_,room,window,_,patch⟩ := good
  have outside : o ∉ square r i j n := fun h ↦ remote.2.2 (window h)
  obtain ⟨t,parts,connected,patch',reg⟩ := refineSquare r D T q _ o k
    faith locality.1 patch both.1
  have enough : required s ≤ n := Nat.le_of_mul_le_mul_left (large.trans long) hc
  obtain ⟨m,small,x,y,p,l,fit,mode⟩ := chooseScale r i j n s (oddSites D T t o) room enough
  have widened : Patch D T t (square r i j n) o a := by
    intro u active P Q hp hq
    have near := patch' u active P Q hp hq
    unfold far within close at near ⊢
    omega
  obtain ⟨cover,regular,_⟩ := useFit r x y (s m) a b D p l T t o _ (modTwo L) e
    (high m) fit faith even parts outside widened dist reg
  let P : Panel a m (s m) := {
    F := F
    finite := inst
    r := r
    x := x
    y := y
    D := D
    T := T
    q := t
    o := o
    p := p
    l := l
    high := high m
    shift := fit.1
    remote := fun h ↦ outside (fit.2.2 h)
    outside := fun h ↦ outside (fit.2.1 h)
    faithful := faith
    even := even
    parts := parts
    connected := connected
    patch := by
      rintro u ⟨P,hP,active⟩
      exact widened u ⟨P,fit.2.1 hP,active⟩
    mode := mode
    regular := regular }
  exact ⟨m,small,P,e ∘ Subtype.val,cover⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
