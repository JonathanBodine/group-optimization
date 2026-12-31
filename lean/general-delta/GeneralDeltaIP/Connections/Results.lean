import GeneralDeltaChallenges.Mesh
import GeneralDeltaIP.CriticalLift.Sites

/-! # Directed connections in a physical region

Transit restricts only the sites entered by a step. A connection
also contains its starting site, so reversing all steps and taking
mates stays in the same region. Such connections are precisely
directed walks supported in that region.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Relation

variable {I V : Type} {f : I → Dart V} {A B : Set V} {x y z : State V}

theorem move_mono (h : Transit f A x y) (le : A ⊆ B) : Transit f B x y := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail ⟨edge.1, le edge.2⟩

theorem Connect.mono (h : Connect f A x y) (le : A ⊆ B) : Connect f B x y :=
  ⟨le h.1, move_mono h.2 le⟩

theorem Connect.refl (f : I → Dart V) (h : x.1 ∈ A) : Connect f A x x :=
  ⟨h, .refl⟩

theorem Connect.trans (h : Connect f A x y) (k : Connect f A y z) : Connect f A x z :=
  ⟨h.1, h.2.trans k.2⟩

theorem Connect.last (h : Connect f A x y) : y.1 ∈ A := by
  obtain ⟨hx, path⟩ := h
  cases path with
  | refl => exact hx
  | tail _ edge => exact edge.2

private theorem flip_arc (edge : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i, step⟩ := edge
  refine ⟨i, ?_⟩
  rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl (by simp only [mate_twice, and_self])

theorem Connect.flip (h : Connect f A x y) : Connect f A (mate y) (mate x) := by
  obtain ⟨hx, path⟩ := h
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | tail _ edge ih => exact ⟨edge.2, ih.2.head ⟨flip_arc edge.1, ih.1⟩⟩

theorem Connect.toWalk (h : Connect f A x y) :
    ∃ p : DirWalk (directed f), p.start = x ∧ p.finish = y ∧ ∀ v ∈ p.verts, v.1 ∈ A := by
  obtain ⟨hx, path⟩ := h
  induction path with
  | refl => exact ⟨⟨[x], by simp, by simp⟩, rfl, rfl, by simpa⟩
  | @tail u v _ edge ih =>
    obtain ⟨p, start, rfl, ok⟩ := ih
    have chain : (p.verts ++ [v]).IsChain (directed f).Adj := by
      apply p.chain.append (by simp)
      simpa [List.getLast?_eq_some_getLast p.nonempty, DirWalk.finish] using edge.1
    let q : DirWalk (directed f) := ⟨_, by simp, chain⟩
    refine ⟨q, (List.head_append_of_ne_nil p.nonempty).trans start,
      List.getLast_append_singleton _, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ok w hw
    rw [List.mem_singleton.mp hw]
    exact edge.2

private theorem connect_list (L : List (State V)) (ne : L ≠ [])
    (chain : L.IsChain (directed f).Adj) (ok : ∀ v ∈ L, v.1 ∈ A) :
    Connect f A (L.head ne) (L.getLast ne) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    cases L with
    | nil => exact Connect.refl f (ok a (by simp))
    | cons b L =>
      obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp chain
      have rest := ih (by simp) tail (fun v hv ↦ ok v (List.mem_cons_of_mem _ hv))
      exact ⟨ok a (by simp), rest.2.head ⟨edge, rest.1⟩⟩

theorem connect_of_walk (p : DirWalk (directed f)) (ok : ∀ v ∈ p.verts, v.1 ∈ A) :
    Connect f A p.start p.finish :=
  connect_list p.verts p.nonempty p.chain ok

end GroupOptimization.GeneralDeltaIP.Flow
