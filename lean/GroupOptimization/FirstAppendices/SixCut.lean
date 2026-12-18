module

public import GroupOptimization.FirstAppendices.CutValue

/-!
# Failure of depth five for an undirected s–t cut

Paper I, Proposition A.2. The congruence counts the source and all
other vertices on its side. The proof permits even exclusions of
terminal vertices.
-/

@[expose] public section

namespace GroupOptimization.Witt.Cut

open Finset Undirected GroupSFM

/-- Proposition A.2. Add the complement of B and its six auxiliary vertices to {s}. -/
def alternative (i : Index) := side (forced i) {i}

theorem valid_alt (i : Index) : Valid (alternative i) :=
  side_valid (by simp)

/-- Proposition A.2. This alternative has weight 17 − |Bᶜ| ≥ 1. -/
theorem alternativeWeight (i : Index) :
    score (alternative i) = 17 - ((forced i).card : ℤ) ∧ 1 ≤ score (alternative i) := by
  have := (forced_card i).2
  simp [score, alternative, weight]; omega

theorem terminals (i : Index) : s ∈ alternative i ∧ t ∉ alternative i := by
  simp [alternative,side,s,t]

/-- This choice is only used to prove the obstruction. It is never
an operation of enumeration. -/
noncomputable def mark : Node → Point
  | .inl _ => 0
  | .inr (.inl x) => x
  | .inr (.inr (i,_)) => Classical.choose (forced_nonempty i)

theorem mark_forced {i : Index} {v : Node} (hv : v ∈ alternative i) (hn : v ≠ s) :
    mark v ∈ forced i := by
  rcases v with b|x|⟨j,k⟩
  · cases b
    · exact (hn rfl).elim
    · exact ((terminals i).2 hv).elim
  · exact orig_side.mp hv
  · have h : j = i := mem_singleton.mp (aux_side.mp hv)
    subst j
    exact Classical.choose_spec (forced_nonempty i)

theorem avoids {Q : Finset Node} (hq : Q.card ≤ 5) (hs : Disjoint {s} Q) :
    ∃ i, Disjoint (alternative i) Q := by
  obtain ⟨i,hi⟩ := avoid (show (Q.image mark).card ≤ 5 from card_image_le.trans hq)
  refine ⟨i,disjoint_left.mpr fun v hv hq ↦ ?_⟩
  have hn : v ≠ s := fun h ↦ disjoint_left.mp hs (mem_singleton.mpr h) hq
  exact disjoint_left.mp hi (mark_forced hv hn) (mem_image_of_mem mark hq)

variable {edges : List (Edge Node)} {k : ℤ}

theorem Realization.optimum (h : Realization edges k) :
    UniqueCongruent (sides s t) (value edges) {s} 1 6 := by
  have aux (A : Finset Node) (hs : s ∈ A ∧ t ∉ A) (hc : A.card % 6 = 1)
      (hn : A ≠ {s}) : value edges {s} < value edges A := by
    rw [h.base]
    exact lt_of_not_ge fun hl ↦ hn (h.exact hs.1 hs.2 hc hl)
  refine ⟨by simp [s,t],by simp,?_⟩
  simp only [mem_sides]
  exact aux

theorem Realization.failure (h : Realization edges k) :
    Misses (sides s t) (value edges) {s} 5 := by
  refine misses_of_better (Undirected.ring s t) (submodular edges) fun Q hq hs ↦ ?_
  obtain ⟨i,hi⟩ := avoids hq hs
  obtain ⟨hs,ht⟩ := terminals i
  refine ⟨alternative i,by rw [mem_sides]; exact ⟨hs,ht⟩,singleton_subset_iff.mpr hs,hi,?_⟩
  rw [h.base,(h _ hs ht).1 (valid_alt i)]
  have := (alternativeWeight i).2
  omega

/-- Paper I, Proposition A.2. Natural capacities are part of Edge.
The exact minimum is unique and missed by every candidate list. -/
theorem sixcut : Fintype.card Node = 4579 ∧ s ≠ t ∧
    ∃ edges : List (Edge Node),
      UniqueCongruent (sides s t) (value edges) {s} 1 6 ∧
      Misses (sides s t) (value edges) {s} 5 := by
  obtain ⟨edges,_,h⟩ := realized
  exact ⟨count,by simp [s,t],edges,h.optimum,h.failure⟩

end GroupOptimization.Witt.Cut
