import GeneralDeltaIP.PerimeterPlace.Results
import GeneralDeltaIP.PerimeterChoice.Results

/-! # Every sufficiently large separated list has one of the two required partitions -/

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

theorem restrict_apart {s t : ℕ} {Y Z : Set (Mark D)} (small : s ≤ t)
    (apart : Apart (owner D) (far t) Y) (sub : Z ⊆ Y) : Apart (owner D) (far s) Z := by
  intro v hv w hw close
  apply apart v (sub hv) w (sub hw)
  unfold far within Tracks.close at *
  omega

theorem wallReady : WallReady := by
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

end GroupOptimization.GeneralDeltaIP.Perimeter
