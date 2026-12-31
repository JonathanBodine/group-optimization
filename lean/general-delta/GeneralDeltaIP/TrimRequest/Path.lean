import GeneralDeltaChallenges.Segments
import GeneralDeltaIP.CriticalLift.Sites

/-! # Trimming a path to its first crossing

Scan until the first arrival in the reverse reading of the sheet.
When unwinding, prepend earlier vertices only up to the last visit
to the forward reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Trim

open DirectedPaths Finset

variable {V : Type} {D : Digraph (State V)} {W : Finset (State V)}

private theorem scan (sheet : Sheet W) (x : State V) (L : List (State V))
    (chain : (x :: L).IsChain D.Adj) (nd : (x :: L).Nodup)
    (before : mate x ∉ W) (last : mate ((x :: L).getLast (by simp)) ∈ W) :
    ∃ p : DirPath (exterior D W), p.verts ⊆ x :: L ∧
      (p.start ∈ W ∨ p.start = x) ∧ mate p.finish ∈ W := by
  induction L generalizing x with
  | nil => exact (before last).elim
  | cons y L ih =>
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nd
    by_cases arrive : mate y ∈ W
    · have outside : y ∉ W := fun h ↦ sheet _ h arrive
      have edge : (exterior D W).Adj x y := ⟨step, before, outside⟩
      have ne : x ≠ y := fun e ↦ fresh (List.mem_cons.mpr (Or.inl e))
      refine ⟨⟨⟨[x, y], by simp, by simpa using edge⟩, by simp [ne]⟩,
        ?_, Or.inr rfl, arrive⟩
      intro v hv
      simp at hv
      rcases hv with rfl | rfl <;> simp
    obtain ⟨p, sub, first, finish⟩ := ih y tail nodup arrive last
    by_cases stop : p.start ∈ W
    · exact ⟨p, fun _ h ↦ List.mem_cons_of_mem _ (sub h), Or.inl stop, finish⟩
    have same := first.resolve_left stop
    have edge : (exterior D W).Adj x p.start :=
      ⟨by rwa [same], before, stop⟩
    have next : ([x] ++ p.verts).IsChain (exterior D W).Adj := by
      refine List.IsChain.append (by simp) p.chain ?_
      simpa [List.head?_eq_some_head p.nonempty, DirPath.start, DirWalk.start] using edge
    have unique : (x :: p.verts).Nodup :=
      List.nodup_cons.mpr ⟨fun h ↦ fresh (sub h), p.nodup⟩
    refine ⟨⟨⟨x :: p.verts, by simp, next⟩, unique⟩, ?_, Or.inr rfl, ?_⟩
    · intro v hv
      exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp_right (fun h ↦ sub h))
    change mate (([x] ++ p.verts).getLast _) ∈ W
    rw [List.getLast_append_of_ne_nil _ p.nonempty]
    exact finish

theorem clip (sheet : Sheet W) (p : DirPath D)
    (start : p.start ∈ W) (finish : mate p.finish ∈ W) :
    ∃ q : DirPath (exterior D W), q.verts ⊆ p.verts ∧ q.start ∈ W ∧ mate q.finish ∈ W := by
  obtain ⟨⟨L, ne, chain⟩, nd⟩ := p
  cases L with
  | nil => contradiction
  | cons x L =>
    obtain ⟨q, sub, first, last⟩ := scan sheet x L chain nd (sheet _ start) finish
    exact ⟨q, sub, first.elim id (fun e ↦ by rw [e]; exact start), last⟩

end GroupOptimization.GeneralDeltaIP.Flow.Trim
