import GeneralDeltaChallenges.TimeSheets
import GeneralDeltaIP.ClipMinimal.Reverse

/-! # Cutting tracks while retaining all internal arcs

On a forward-closed side only the initial vertices outside the side
are dropped. Arcs starting on the side therefore survive intact.
Reversing the linkage gives the corresponding backward-closed case.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Clip

variable {U : Type} {D : Digraph U} {r : ℕ}

theorem trackLabel (Q : Linkage D r) (j : Fin r) {v w : U} (h : Q.arcGraph.Adj v w) :
    v ∈ (Q.paths j).verts ↔ w ∈ (Q.paths j).verts := by
  obtain ⟨i, arc⟩ := h
  obtain ⟨left, right⟩ := List.of_mem_zip arc
  have tail := List.mem_of_mem_tail right
  by_cases eq : i = j
  · subst j
    exact iff_of_true left tail
  exact iff_of_false (Q.disjoint eq left) (Q.disjoint eq tail)

private theorem retain {F L : List U} {x y : U} (outside : x ∉ F)
    (arc : (x, y) ∈ (F ++ L).zip (F ++ L).tail) :
    (x, y) ∈ L.zip L.tail := by
  induction F with
  | nil => exact arc
  | cons v F ih =>
    rw [List.mem_cons, not_or] at outside
    apply ih outside.2
    rw [List.cons_append, List.tail_cons] at arc
    cases eq : F ++ L with
    | nil => simp [eq] at arc
    | cons w R =>
      rw [eq, List.zip_cons_cons, List.mem_cons] at arc
      exact arc.resolve_left (fun h ↦ outside.1 (Prod.mk.inj h).1)

private theorem clipForward (Q : Linkage D r) (A : Set U)
    (closed : ∀ ⦃x y⦄, Q.arcGraph.Adj x y → x ∈ A → y ∈ A) :
    ∃ k, ∃ C : Linkage D k, OnSide Q A C ∧ C.arcGraph = spanIn Q.arcGraph A := by
  obtain ⟨k, C, e, cut, cover⟩ := extract Q A closed
  refine ⟨k, C, ⟨e, fun i ↦ (cut i).mem, cover⟩, ?_⟩
  ext x y
  constructor
  · rintro ⟨i, arc⟩
    obtain ⟨left, right⟩ := List.of_mem_zip arc
    exact ⟨chain_iff.mp ((self_chain Q _).suffix (cut i).sub) x y arc,
      (cut i).inside _ left, (cut i).inside _ (List.mem_of_mem_tail right)⟩
  rintro ⟨⟨i, arc⟩, hx, _⟩
  obtain ⟨j, rfl⟩ := cover i ⟨x, (List.of_mem_zip arc).1, hx⟩
  obtain ⟨F, split, out⟩ := (cut j).split
  unfold DirWalk.HasArc at arc
  rw [split] at arc
  exact ⟨j, retain (fun m ↦ out _ m hx) arc⟩

theorem clipTracks (Q : Linkage D r) (A : Set U)
    (closed : (∀ ⦃x y⦄, Q.arcGraph.Adj x y → x ∈ A → y ∈ A) ∨
      (∀ ⦃x y⦄, Q.arcGraph.Adj x y → y ∈ A → x ∈ A)) :
    ∃ k, ∃ C : Linkage D k, OnSide Q A C ∧ C.arcGraph = spanIn Q.arcGraph A := by
  rcases closed with forward | backward
  · exact clipForward Q A forward
  obtain ⟨k, C, ⟨e, mem, cover⟩, eq⟩ := clipForward (rev Q) A
    (fun _ _ h ↦ backward ((rev_arcs Q).mp h))
  refine ⟨k, rev C, ⟨e, ?_, ?_⟩, ?_⟩
  · simpa [rev] using mem
  · simpa [rev] using cover
  ext x y
  change (rev C).arcGraph.Adj x y ↔ Q.arcGraph.Adj x y ∧ x ∈ A ∧ y ∈ A
  rw [rev_arcs, eq]
  exact and_congr (rev_arcs Q) and_comm

end GroupOptimization.GeneralDeltaIP.Flow
