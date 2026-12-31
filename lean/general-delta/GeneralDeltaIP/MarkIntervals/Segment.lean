import GeneralDeltaIP.Center.Results
import GeneralDeltaChallenges.RobustMarks

/-! # A mark between two subtrails

The first site of the second interval lies between every meeting in
the first interval and every meeting in the second. When the intervals
avoid deletion, two surviving centers force this mark into the center
of the remaining region.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MarkIntervals

open Finset
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R X : Finset V}
  {B : Finset (Finset (State V))} {S : Finset (State V)} {d : ℕ}
  {L U W : List (State V)}

theorem used_mem {x : State V} (hx : x ∈ L) : x.1 ∈ used L :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem through {m : State V} (C : Center f R S)
    (walk : Trail f R (U ++ m :: W)) (left : Meets U S) (right : Meets (m :: W) S) :
    m ∈ S := by
  obtain ⟨u, hu, start⟩ := left
  obtain ⟨w, hw, stop⟩ := right
  rcases List.mem_cons.mp hw with rfl | hw
  · exact stop
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  obtain ⟨c, e, rfl⟩ := List.append_of_mem hw
  let K := (u :: b ++ m :: c) ++ [w]
  have sub : K <:+: ((a ++ u :: b) ++ m :: (c ++ w :: e)) :=
    ⟨a, e, by simp [K]⟩
  exact C.between K (walk.1.infix sub) (by simp [K])
    (fun x hx ↦ walk.2.2 x (sub.subset hx)) (by simpa [K] using start)
    (by simpa [K] using stop) m (by simp [K])

private theorem meeting (family : ∀ T ∈ B, ∃ H ⊆ R, Center f H T)
    (rich : Eludes (touched B L) d) (size : X.card ≤ d) (C : Center f (R \ X) S) :
    Meets L S := by
  obtain ⟨T, mem, avoid⟩ := rich X size
  obtain ⟨ht, x, hx, xt⟩ := mem_filter.mp mem
  obtain ⟨H, sub, center⟩ := family T ht
  have inside := subset_sdiff.mpr ⟨center.sub.trans sub, avoid⟩
  exact ⟨x, hx, C.contains center inside xt⟩

theorem choose_mark (family : ∀ T ∈ B, ∃ H ⊆ R, Center f H T)
    (walk : Trail f R (U ++ W)) (left : Eludes (touched B U) d)
    (right : Eludes (touched B W) d) :
    ∃ m ∈ used (U ++ W), ∀ X : Finset V, X.card ≤ d → ∀ S, Center f (R \ X) S →
      Disjoint (used (U ++ W)) X → m ∈ sites S := by
  cases W with
  | nil =>
    obtain ⟨T, mem, _⟩ := right ∅ (by simp)
    obtain ⟨x, hx, _⟩ := (mem_filter.mp mem).2
    simp at hx
  | cons m W =>
    refine ⟨m.1, used_mem (by simp), ?_⟩
    intro X size S C avoid
    have clean : Trail f (R \ X) (U ++ m :: W) := by
      refine ⟨walk.1, walk.2.1, fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, ?_⟩⟩
      exact disjoint_left.mp avoid (used_mem hx)
    have inside := through C clean (meeting family left size C) (meeting family right size C)
    exact mem_image_of_mem _ inside

end GroupOptimization.GeneralDeltaIP.Flow.MarkIntervals
