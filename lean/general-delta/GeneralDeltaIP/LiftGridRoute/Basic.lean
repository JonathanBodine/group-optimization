import GeneralDeltaChallenges.LiftGridStart
import GeneralDeltaIP.RectangleClean.Results
import GeneralDeltaIP.LiftGridAnchors.Results
import GeneralDeltaIP.LiftGridStop.Results
import GeneralDeltaIP.LiftGridMark.Results

/-! # Passing from a wall to the marked array when no clean disk suffices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

theorem safe : Safe := safe_of touching

theorem stop : Stop := stop_of anchors

theorem mark : Mark := mark_of anchors safe

theorem marked : Marked := by
  intro E V F _ _ _ G o L Z p c d q P n N k sh no
  refine ⟨sh.pair.old,sh.rim.low,sh.rim.rim,sh.pair.inside,sh.rim.off,?_,?_⟩
  · intro x y u v fit
    obtain ⟨R,A,w⟩ := Rectangle.find sh.tab fit
    exact stop sh w
  intro x y u v fit hx hy
  obtain ⟨R,A,outer⟩ := Rectangle.find sh.tab fit
  unfold pitch at hx hy
  have good : Fits n (x+1) (y+1) (u-1) (v-1) := by
    obtain ⟨_,_,_,_,_,_⟩ := fit
    unfold Fits
    omega
  obtain ⟨T,B,inner⟩ := Rectangle.find sh.tab good
  apply mark sh outer inner
  intro clear
  exact no (Or.inr ⟨B,inner.sub,clear,Rectangle.clean sh.tab inner Set.Subset.rfl
    (by omega) (by omega)⟩)

theorem finish_of (beginAt : Start) : Finish := by
  intro dense N k
  obtain ⟨n,run⟩ := dense N k (pitch N k)
  refine ⟨4*n+8,?_⟩
  intro E V _ _ _ G o h W p high data Z core
  obtain ⟨F,fin,live,L,c,d,q,P,sh⟩ := beginAt data core n high.le
  by_contra no
  exact no (Or.inl (run (marked sh no)))

end GroupOptimization.GeneralDeltaIP.LiftGrid
