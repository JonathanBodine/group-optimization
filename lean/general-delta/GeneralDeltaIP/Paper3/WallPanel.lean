import GeneralDeltaChallenges.Paper3WallPatch
import GeneralDeltaIP.Paper3.WallArrange
import GeneralDeltaIP.WallGraphFirst.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallArrange

open Binary Relations WallRegion PortCut Tracks
open scoped Classical

theorem panel {I : Type} [Fintype I] (U : Space I) (n a b : ℕ) (s : ℕ → ℕ)
    (high : ∀ m, a+20 ≤ s m) (enough : required s ≤ n)
    (given : LocalizedPatch U a b n) :
    ∃ m ≤ Level s, ∃ (P : WallRegion.Panel a m (s m)) (i : P.Labels → I), Brick.Covered U P.R i P.B (b+1) := by
  obtain ⟨F,H,inst,_,r,i,j,D,e,T,q,o,room,outside,faith,even,support,patch,dist,reg0⟩ := given
  obtain ⟨t,parts,connected,patch',reg⟩ := refineSquare r D T q _ o a
    faith support patch reg0
  obtain ⟨m,small,x,y,p,l,fit,mode⟩ := chooseScale r i j n s (oddSites D T t o) room enough
  obtain ⟨cover,regular,_⟩ := useFit r x y (s m) a b D p l T t o _ (U) e
    (high m) fit faith even parts outside patch' dist reg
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
  exact ⟨m,small,P,e ∘ Subtype.val,cover⟩


open WallGraph Compass Clique DeviceClique

theorem find (p a b : ℕ) (large : 3 ≤ p) :
    ∃ h : ℕ, ∀ r, ∃ n₀, ∀ n ≥ n₀, ∀ {I : Type} [Fintype I] (U : Space I),
      Lacks p U → LocalizedPatch U a b n → Found (@Spokes) U h r := by
  obtain ⟨q,bound⟩ := graphLimit p (b+1) large
  obtain ⟨h,assign⟩ := flatSelection q
  refine ⟨max (b+1) h,?_⟩
  intro r
  obtain ⟨w,candidates⟩ := assign r
  choose minimum arrange using fun m ↦ WallArrange.surround a m 10 (h*h+1) w
  let scale := fun m ↦ minimum m + a + 20 + Brick.height 10
  refine ⟨required scale,?_⟩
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


end GroupOptimization.GeneralDeltaIP.Paper.S3.WallArrange
