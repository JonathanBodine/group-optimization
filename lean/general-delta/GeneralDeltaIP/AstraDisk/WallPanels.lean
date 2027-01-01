import GeneralDeltaIP.AstraDisk.WallTrim
import GeneralDeltaIP.Paper3.WallPanel

/-! # Applying the marked panel argument after arbitrary exterior edge deletions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Replication DeviceClique
open Paper.S3 Subdivision Tracks GroupOptimization.GeneralDeltaIP.Wall PortCut Perimeter Patchwork PotentialTable TableRegion
open scoped Classical

namespace Extraction



open WallRegion

/- This is the panel construction from Paper3.WallPanel using the
surviving labels. From the Brick.Covered stage on, its graph extraction
works verbatim. -/
theorem panel {I : Type} [Fintype I] (U : Space I) (n a b : ℕ) (s : ℕ → ℕ)
    (high : ∀ m, a+20 ≤ s m) (enough : 2 * required s + 40 ≤ n)
    (given : Input U a b n) :
    ∃ m ≤ Level s, ∃ (P : WallRegion.Panel a m (s m)) (i : P.Labels → I), Brick.Covered U P.R i P.B (b+1) := by
  obtain ⟨F,H,inst,_,r,x,y,D,e,T,q,o,wide,high',surv,faith,even,support,old,dist,reg'⟩ := given
  obtain ⟨i,j,room,outside,sub⟩ := trim enough wide high' o
  have patch : PortCut.Patch D T q (square r i j (required s)) o a := by
    rintro u ⟨P,hP,active⟩
    exact old u ⟨P,sub hP,active⟩
  have keep : Survives D e (square r i j (required s)) := by
    refine ⟨surv.1,surv.2.1,?_⟩
    rintro _ ⟨k,m,rfl⟩
    exact surv.2.2 ⟨k,sub m,rfl⟩
  have reg0 := regularSub sub reg'
  obtain ⟨t,parts,connected,patch',reg⟩ := refineSquare r D T q _ o a
    faith support patch reg0
  obtain ⟨m,small,x,y,p,l,fit,mode⟩ := chooseScale r i j _ s (oddSites D T t o) room le_rfl
  obtain ⟨⟨index,cover⟩,regular⟩ := Extraction.fit
    (high m) fit faith even parts outside patch' keep dist reg
  let P : WallRegion.Panel a m (s m) := {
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
      exact patch' u ⟨P,fit.2.1 hP,active⟩
    mode := mode
    regular := regular }
  exact ⟨m,small,P,index,cover⟩


open WallGraph Compass Clique DeviceClique

theorem find (p a b : ℕ) (large : 3 ≤ p) :
    ∃ h : ℕ, ∀ r, ∃ n₀, ∀ n ≥ n₀, ∀ {I : Type} [Fintype I] (U : Space I),
      Lacks p U → Input U a b n → Found (@Spokes) U h r := by
  obtain ⟨q,bound⟩ := graphLimit p (b+1) large
  obtain ⟨h,assign⟩ := flatSelection q
  refine ⟨max (b+1) h,?_⟩
  intro r
  obtain ⟨w,candidates⟩ := assign r
  choose minimum arrange using fun m ↦ WallArrange.surround a m 10 (h*h+1) w
  let scale := fun m ↦ minimum m + a + 20 + Brick.height 10
  refine ⟨2 * required scale + 40,?_⟩
  intro n largeN I _ U lack given
  obtain ⟨m,_,P,i,covered⟩ := panel U n a b scale (fun m ↦ by unfold scale; omega) largeN given
  obtain ⟨inj,words⟩ := exactSteps a m (scale m) P
  have high : Brick.height 10 ≤ 12*scale m := by unfold scale; omega
  obtain ⟨M,mi,L,z,s,f,model⟩ :=
    Brick.quotientModel P.R _ P.lengths P.steps high P.regular inj words
  obtain ⟨W,dist,minor⟩ := covered.minor
  have exclude := bound U W P.R L _ lack dist minor model.polarity model.shows.realized
  have witness := arrange m (scale m) (by unfold scale; omega) P L z s f model le_rfl
  obtain ⟨G,gi,u,v,eq⟩ := model.graphic
  change L.map f = graph u v at eq
  refine Brick.takeRegion (@Spokes) U P.R L i P.B _ h r _ _ _ z s f covered model
    (Brick.free z P.B) Set.Subset.rfl ?_
  rw [eq] at witness exclude ⊢
  obtain ⟨R⟩ := witness
  obtain ⟨D,A,W,small,dis,config⟩ := candidates u v R.disk R.live exclude R.wide
  obtain ⟨i,clear⟩ := bypass u v _ _ _ R D A W
    (Nat.lt_succ_of_le (Nat.mul_le_mul small small)) (fun i ↦ (config i).1) dis
  exact WallGraph.select (@Spokes) u v _ _ _ _ _ h r (config i).1 (config i).2 small clear

end Extraction

end GroupOptimization.GeneralDeltaIP.Astra.Disk
