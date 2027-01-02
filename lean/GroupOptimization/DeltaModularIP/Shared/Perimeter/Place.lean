import GroupOptimization.DeltaModularIP.Shared.Perimeter.Ends
import GroupOptimization.DeltaModularIP.Shared.Tracks.TrackMobile

/-! # Applying the interval construction to one side of the wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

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

theorem place :
    ∀ {J : Type} (r A : ℕ) (e : Side) (D : Link r → ℕ) (x : PairIndex J → Mark D),
      4 ≤ A → A+10 ≤ r → Schedule (length r e) (along e ∘ owner D ∘ x) →
      (∀ i, depth e (owner D (x i)) + 2 ≤ A) →
        ∃ S ⊆ fringe D (A+6), Painted (source (lo r) D) (target (hi r) D) S x := by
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

theorem accommodate :
    ∀ {J : Type} (r A h : ℕ) (e : Side) (D : Link r → ℕ) (X : Set (Mark D))
      (x : PairIndex J → Mark D), 4 ≤ A → A+10 ≤ r → 2*guarding h (A+6) ≤ r →
      (∀ v ∈ X, inside (owner D v) (guarding h (A+6))) →
      Apart (owner D) (far (guarding h (A+6))) X →
      Schedule (length r e) (along e ∘ owner D ∘ x) →
      (∀ i, depth e (owner D (x i)) + 2 ≤ A) →
        Border (source (lo r) D) (target (hi r) D) X x h := by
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

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Every sufficiently large separated list has one of the two required partitions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

theorem restrict_apart {s t : ℕ} {Y Z : Set (Mark D)} (small : s ≤ t)
    (apart : Apart (owner D) (far t) Y) (sub : Z ⊆ Y) : Apart (owner D) (far s) Z := by
  intro v hv w hw close
  apply apart v (sub hv) w (sub hw)
  unfold far within Tracks.close at *
  omega

theorem wallReady :
    ∀ (r h n k : ℕ) (D : Link r → ℕ), 2*spacing h ≤ r →
      Ready (source (lo r) D) (target (hi r) D) (owner D) (usable r h) (deep r h)
        (far (spacing h)) h n k (ratio n k) := by
  intro r h n k D tall X Y left right _ apart _ large
  obtain ⟨room,wide,fit,extra,small⟩ := thresholds h r tall
  have insideX (v) (hv : v ∈ X) : inside (owner D v) (spacing h) :=
    (region r h tall _).1 (left hv).2
  let Z := {v ∈ Y | inside (owner D v) (margin h)}
  by_cases few : Z.ncard ≤ n
  · obtain ⟨e,many⟩ := sideChoice r h n k D Y tall large few
    let S := {v ∈ Y | depth e (owner D v) + 2 ≤ stripWidth h}
    have dist (v) (hv : v ∈ S) (w) (hw : w ∈ S) (ne : v ≠ w) :
        Gap (along e (owner D v)) (along e (owner D w)) 12 :=
      long r h tall e _ _ hv.2 hw.2
        (fun bound ↦ ne (apart v (Or.inr hv.1) w (Or.inr hw.1) bound))
    obtain ⟨x,inj,sub,sched⟩ := ordered (along e ∘ owner D) (length r e) k S many
      (fun v hv ↦ right hv.1 e hv.2) dist
    exact Or.inr ⟨x,inj,fun _ hy ↦ (sub hy).1,
      accommodate r (stripWidth h) h e D X x wide fit tall insideX
        (restrict_apart le_rfl apart Set.subset_union_left) sched (fun i ↦ (sub ⟨i,rfl⟩).2)⟩
  refine Or.inl ⟨Z,fun _ h ↦ h.1,lt_of_not_ge few,?_⟩
  refine wallMobile r h D (X ∪ Z) room ?_ (restrict_apart small apart ?_)
  · rintro v (hv | hv)
    · have pos := insideX v hv
      unfold inside at pos ⊢
      omega
    exact hv.2
  exact Set.union_subset_union (Set.Subset.refl _) (fun _ h ↦ h.1)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end
