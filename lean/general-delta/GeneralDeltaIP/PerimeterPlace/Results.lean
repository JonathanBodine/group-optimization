import GeneralDeltaIP.PerimeterCanvas.Results
import GeneralDeltaIP.PerimeterIsolate.Results
import GeneralDeltaIP.PerimeterEnds.Results
import GeneralDeltaIP.TrackLiftPaint.Results
import GeneralDeltaIP.TrackBorder.Results
import GeneralDeltaIP.TrackMobile.Results

/-! # Applying the interval construction to one side of the wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

theorem shift (y : Mark D) (c : (j : Link r) → Fin (D j+1)) :
    far 1 (pull (lo r) (hi r) D c y) (owner D y) := by
  rcases y with P|⟨j,k⟩
  · change far 1 P P
    unfold far within close
    omega
  have edge := (wallSteps r _ _).mp ⟨j,rfl,rfl⟩
  simp only [pull,owner,Sum.elim_inr]
  split <;> unfold far within close <;> omega

theorem place : Place := by
  intro J r A e D x large fit sched reach
  have sheet := wallCanvas r A e large fit
  have paint := atEnds _ _ D _ _ _ _ _ _ x sheet (coordinates e) sched
    (fun i ↦ atWall r A e D (x i) large fit (reach i))
  obtain ⟨c,works⟩ := liftPaint _ _ D _ x (isolate r e D x sched) paint
  refine ⟨_,?_,works⟩
  intro v hv
  change depth e (pull (lo r) (hi r) D c v) ≤ A+4 at hv
  intro deep
  have near := shift v c
  unfold depth insideOf size at hv
  unfold inside at deep
  unfold far within close at near
  split_ifs at hv <;> omega

theorem shrink_guard {B T S : Set V} (guard : Tracks.Guard a z B T h) (sub : S ⊆ T) :
    Tracks.Guard a z B S h := by
  intro R J _ _ small x g inj within
  obtain ⟨q,choices⟩ := guard small x g inj within
  refine ⟨q,fun b ↦ ?_⟩
  obtain ⟨q',star,off,fixed,hit⟩ := choices b
  exact ⟨q',star,fun y hy ↦ off _ (sub hy),fixed,hit⟩

theorem accommodate : Accommodate := by
  intro J r A h e D X x large fit tall deep apart sched reach
  obtain ⟨S,sub,paint⟩ := place r A e D x large fit sched reach
  have ground : Tracks.Guard (source (lo r) D) (target (hi r) D) X (fringe D (A+6)) h :=
    wallGuard r h (A+6) D X tall deep apart
  refine paintedBorder _ _ _ _ x h (Set.disjoint_left.mpr ?_) (shrink_guard ground sub) paint
  intro v hv hs
  apply (show ¬ inside (owner D v) (A+6) from sub hs)
  have pos := deep v hv
  unfold inside guarding margin at *
  omega

end GroupOptimization.GeneralDeltaIP.Perimeter
