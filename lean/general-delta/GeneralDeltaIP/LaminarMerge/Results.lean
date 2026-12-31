import GeneralDeltaIP.LaminarPrivate.Results
import GeneralDeltaIP.LaminarTests.Results
import GeneralDeltaIP.LaminarColors.Results
import GeneralDeltaIP.LaminarArray.Results
import GeneralDeltaIP.LaminarIncident.Results
import GeneralDeltaIP.LaminarPaint.Results

/-! # One region per row and the rank cost of merging the parts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem oneZone : OneZone := by
  intro I J _ _ f R U P K spl fit sr sc i hi A ha x vx B hb y vy
  by_cases eq : A = B
  · subst B
    ext C
    by_cases ne : C = A
    · subst C
      simp [tag]
    exact ⟨fun m ↦ tag_of_pair spl fit hi ha vx m ne vy,
      fun m ↦ tag_of_pair spl fit hi ha vy m ne vx⟩
  have link := sr A ha B hb i hi vx.large vy.large
  have b := vx.own hi hb vy.large.1 link
  have a := vy.own hi ha vx.large.1 link.symm
  rw [tagShape f R P K sc A ha x vx.1 B b (Ne.symm eq),tagShape f R P K sc B hb y vy.1 A a eq]
  exact Set.pair_comm _ _

theorem pickCols : PickCols := pickCols_of_incident incident

theorem paint : Paint := paint_of_zones oneZone zoneArray

theorem mergeParts : MergeParts := by
  intro I J _ _ f R P spl good two fit
  obtain ⟨U,ru,sr⟩ := pickRows f R P
  obtain ⟨K,ck,sc⟩ := pickCols f R P two fit
  obtain ⟨g,lam,sub,same⟩ := paint f R U P K spl good fit sr sc
  exact ⟨g,lam,sub,byColors f g R U P K ru ck sub same⟩

end GroupOptimization.GeneralDeltaIP.Laminar
