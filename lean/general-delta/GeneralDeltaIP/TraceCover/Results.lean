import GeneralDeltaChallenges.TraceCover
import GeneralDeltaIP.Mirror.Basic

/-!
# Covering a walk by consecutive short segments

A walk of length at most b stays in the ball of radius b at its
starting vertex. Split longer walks after b edges, adding that ball
and its center to the cover of the remaining walk.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Mirror.Walk

variable {V : Type} {G : Mirror V} {S : Finset V} {u v c : V} {n b j : ℕ}

theorem in_ball (p : G.Walk S n u v) (start : G.Near S j c u) (size : j + n ≤ b) :
    G.Walk (G.ball S b c) n u v := by
  induction p generalizing j with
  | here _ => exact .here (mem_ball.mpr (start.mono Subset.rfl (by omega)))
  | step hu edge tail ih =>
    have next := start.trans ⟨1, le_rfl, .step hu edge (.here tail.left)⟩
    exact .step (mem_ball.mpr (start.mono Subset.rfl (by omega))) edge (ih next (by omega))

theorem split_at (p : G.Walk S n u v) (size : b ≤ n) :
    ∃ w, G.Walk S b u w ∧ G.Walk S (n-b) w v := by
  induction b generalizing n u with
  | zero => exact ⟨u, .here p.left, p⟩
  | succ b ih =>
    cases p with
    | here _ => omega
    | step hu edge tail =>
      obtain ⟨w, first, last⟩ := ih tail (Nat.le_of_succ_le_succ size)
      exact ⟨w, .step hu edge first, by simpa using last⟩

end Mirror.Walk

theorem traceCover : TraceCover := by
  intro V G S u v n walk m b size
  induction m generalizing n u with
  | zero =>
    have eq : n = 0 := by simpa using size
    subst n
    cases walk with
    | here hv =>
      exact ⟨{v}, {v}, singleton_subset_iff.mpr hv, singleton_subset_iff.mpr hv,
        .here (mem_singleton_self _), by simp, fun w hw ↦
          ⟨w, hw, 0, Nat.zero_le _, .here ((singleton_subset_iff.mpr hv) hw)⟩⟩
  | succ m ih =>
    have sub : G.ball S b u ⊆ S := filter_subset _ _
    have start : G.Near S 0 u u := ⟨0, le_rfl, .here walk.left⟩
    by_cases short : n ≤ b
    · exact ⟨G.ball S b u, {u}, sub, singleton_subset_iff.mpr walk.left,
        walk.in_ball start (by omega), by simp,
        fun _ hw ↦ ⟨u, mem_singleton_self _, Mirror.mem_ball.mp hw⟩⟩
    rw [Nat.succ_mul] at size
    obtain ⟨w, first, last⟩ := walk.split_at (show b ≤ n by omega)
    obtain ⟨X, C, xs, cs, path, card, cover⟩ := ih last (by omega)
    refine ⟨G.ball S b u ∪ X, insert u C, union_subset sub xs,
      insert_subset walk.left cs, ?_, (card_insert_le _ _).trans (Nat.succ_le_succ card), ?_⟩
    · have left := (first.in_ball start (by omega : 0 + b ≤ b)).mono
        (subset_union_left (s₂ := X))
      have both := left.trans (path.mono subset_union_right)
      rwa [Nat.add_sub_of_le (by omega : b ≤ n)] at both
    intro x hx
    rcases mem_union.mp hx with near | inside
    · exact ⟨u, mem_insert_self _ _, Mirror.mem_ball.mp near⟩
    obtain ⟨c, hc, close⟩ := cover x inside
    exact ⟨c, mem_insert_of_mem hc, close⟩

end GroupOptimization.GeneralDeltaIP.Gain
