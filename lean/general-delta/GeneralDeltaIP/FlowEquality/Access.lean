import GeneralDeltaChallenges.FlowEqualityGuard
import GroupOptimization.Digraph.Menger

/-! # Access from a source set and minimum cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {U : Type} {D : Digraph U} {S T X Y : Finset U} {v : U}

theorem Access.out (a : Access D S X v) : v ∉ X := by
  cases a <;> assumption

theorem Access.shrink (a : Access D S X v) (le : Y ⊆ X) : Access D S Y v := by
  induction a with
  | start s h => exact .start s (mt (@le _) h)
  | step _ e h ih => exact .step ih e (mt (@le _) h)

theorem Access.avoid [DecidableEq U] (a : Access D S X v) (safe : ∀ u ∈ Y, ¬Access D S X u) :
    Access D S (X ∪ Y) v := by
  induction a with
  | start s h => exact .start s (fun bad ↦ safe _ ((mem_union.mp bad).resolve_left h) (.start s h))
  | step p e h ih => exact .step ih e (fun bad ↦
      safe _ ((mem_union.mp bad).resolve_left h) (.step p e h))

private theorem walk_of (a : Access D S X v) :
    ∃ s ∈ S, WalkAvoiding D s v X := by
  induction a with
  | @start w mem out =>
    exact ⟨w,mem,⟨[w],by simp,by simp⟩,rfl,rfl,by simpa [DirWalk.Avoids]⟩
  | @step u w _ e out ih =>
    obtain ⟨s,h,p,rfl,rfl,avoid⟩ := ih
    let q : DirWalk D := ⟨p.verts ++ [w],by simp,by
      rw [List.isChain_append]
      refine ⟨p.chain,by simp,?_⟩
      simp [List.getLast?_eq_getLast_of_ne_nil p.nonempty]
      exact e⟩
    refine ⟨_,h,q,?_,?_,?_⟩
    · simp [DirWalk.start,q,List.head_append_of_ne_nil p.nonempty]
    · simp [DirWalk.finish,q]
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact avoid x m
    exact (List.mem_singleton.mp m).symm ▸ out

theorem Access.of_walk {s} (m : s ∈ S) (w : WalkAvoiding D s v X) :
    Access D S X v := by
  obtain ⟨p,rfl,rfl,avoid⟩ := w
  obtain ⟨L,ne,chain⟩ := p
  change L.head ne ∈ S at m
  change ∀ i ∈ L, i ∉ X at avoid
  change Access D S X (L.getLast ne)
  suffices h : Access D S X (L.head ne) → Access D S X (L.getLast ne) from
    h (.start m (avoid _ (List.head_mem _)))
  clear m
  induction L with
  | nil => contradiction
  | cons x L ih =>
    cases L with
    | nil => exact id
    | cons y L =>
      obtain ⟨e,c⟩ := List.isChain_cons_cons.mp chain
      have safe (z) (hz : z ∈ y :: L) := avoid z (List.mem_cons_of_mem _ hz)
      exact fun a ↦ ih (by simp) c safe (.step a e (safe _ (by simp)))

theorem accessMenger [Fintype U] {k : ℕ} :
    Joins D S T k ↔ ∀ X, Cuts D S T X → k ≤ X.card := by
  rw [Joins,setMenger]
  constructor
  · intro h x cut
    by_contra! lt
    obtain ⟨s,hs,t,ht,w⟩ := h x lt
    exact cut t ht (.of_walk hs w)
  intro lower x lt
  by_contra fail
  apply lt.not_ge
  exact lower x fun t ht a ↦ by
    obtain ⟨s,hs,w⟩ := walk_of a
    exact fail ⟨s,hs,t,ht,w⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
