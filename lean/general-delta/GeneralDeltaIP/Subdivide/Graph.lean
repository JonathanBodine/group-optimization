import GeneralDeltaChallenges.Subdivide

/-!
# The graph of a divided measurement

Both new literals have only old neighbors. For the positive literal
they are the two original endpoints, and for the negative literal
they are their reverses. When both endpoints are nonfixed, the old
measurement therefore supplies the required projected edge.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Wiring.Division

variable {V : Type} {N : ℕ} {D : Wiring V N} {i : Fin N} {u v : V}

private theorem free (h : (D.divide i).rev (.inl u) ≠ .inl u) : D.rev u ≠ u :=
  fun e ↦ h (congrArg Sum.inl e)

theorem old_arc (h : (D.divide i).Arc (.inl u) (.inl v)) : D.Arc u v := by
  obtain ⟨hu, hv, j, goes⟩ := h
  refine ⟨free hu, free hv, ?_⟩
  cases j using Fin.cases with
  | zero => simp [Goes, divide] at goes
  | succ j =>
    by_cases eq : j = i
    · simp [Goes, divide, eq] at goes
    exact ⟨j, by simpa [Goes, divide, eq] using goes⟩

def src (D : Wiring V N) (i : Fin N) (b : Bool) :=
  if b then D.src i else D.rev (D.dst i)

def dst (D : Wiring V N) (i : Fin N) (b : Bool) :=
  if b then D.dst i else D.rev (D.src i)

theorem original (D : Wiring V N) (i : Fin N) (b : Bool) :
    D.Goes i (src D i b) (dst D i b) := by
  cases b
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl ⟨rfl, rfl⟩

private theorem outgoing {b : Bool} {y : V ⊕ Bool} {j : Fin (N+1)}
    (h : (D.divide i).Goes j (.inr b) y) : y = .inl (dst D i b) := by
  cases j using Fin.cases with
  | zero => cases b <;> simp [Goes, divide, dst] at h ⊢; exact h.symm
  | succ j =>
    by_cases eq : j = i
    · cases b <;> simp [Goes, divide, dst, eq] at h ⊢; exact h.symm
    simp [Goes, divide, eq] at h

private theorem incoming {b : Bool} {y : V ⊕ Bool} {j : Fin (N+1)}
    (h : (D.divide i).Goes j y (.inr b)) : y = .inl (src D i b) := by
  cases j using Fin.cases with
  | zero => cases b <;> simp [Goes, divide, src] at h ⊢; exact h.symm
  | succ j =>
    by_cases eq : j = i
    · cases b <;> simp [Goes, divide, src, eq] at h ⊢; exact h.symm
    simp [Goes, divide, eq] at h

theorem neighbor {b : Bool} {y : V ⊕ Bool} (h : (D.divide i).graph.adj (.inr b) y) :
    y = .inl (src D i b) ∨ y = .inl (dst D i b) := by
  rcases h with ⟨_, _, _, edge⟩ | ⟨_, _, _, edge⟩
  · exact Or.inr (outgoing edge)
  exact Or.inl (incoming edge)

theorem collapse {b : Bool} (h : (D.divide i).graph.adj (.inr b) (.inl u))
    (k : (D.divide i).graph.adj (.inr b) (.inl v)) :
    u = v ∨ D.graph.adj u v := by
  have hu := free (D := D) (i := i) ((D.divide i).graph.free ((D.divide i).graph.symm h))
  have hv := free (D := D) (i := i) ((D.divide i).graph.free ((D.divide i).graph.symm k))
  rcases (neighbor h).imp Sum.inl.inj Sum.inl.inj with rfl | rfl <;>
    rcases (neighbor k).imp Sum.inl.inj Sum.inl.inj with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hu, hv, i, original D i b⟩)
  · exact Or.inr (Or.inr ⟨hv, hu, i, original D i b⟩)
  exact Or.inl rfl

end Wiring.Division

open Wiring.Division

theorem divideGraph : DivideGraph := by
  intro V N D i
  refine ⟨Sum.inl_injective, fun _ ↦ rfl, fun _ _ h ↦ h.imp old_arc old_arc, ?_, ?_⟩
  · rintro (x | b) y fresh edge
    · exact (fresh ⟨x, rfl⟩).elim
    rcases neighbor edge with rfl | rfl <;> exact ⟨_, rfl⟩
  rintro (x | b) fresh u v h k
  · exact (fresh ⟨x, rfl⟩).elim
  exact collapse h k

end GroupOptimization.GeneralDeltaIP.Gain
