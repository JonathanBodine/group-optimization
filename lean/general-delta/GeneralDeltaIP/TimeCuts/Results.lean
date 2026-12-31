import GeneralDeltaChallenges.PathTimes
import GeneralDeltaIP.ClipMinimal.Lists

/-! # Time intervals along a linkage

The times on consecutive vertices do not overlap in their interiors.
Equality across several steps forces each step to be free, so any
property invariant along free arcs agrees at both ends.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

variable {V : Type} {D H : Digraph (State V)} {u : State V → ℤ} {n : ℕ} {L : Linkage D n}

private theorem Timed.compare (h : Timed H u L) {i : Fin n} {x y : State V}
    (mx : x ∈ (L.paths i).verts) (my : y ∈ (L.paths i).verts) (ne : x ≠ y)
    (P : State V → Prop) (cl : ∀ ⦃v w⦄, H.Adj v w → (P v ↔ P w)) :
    (tout u x ≤ tin u y ∧ (tout u x = tin u y → (P x ↔ P y))) ∨
    (tout u y ≤ tin u x ∧ (tout u y = tin u x → (P y ↔ P x))) := by
  let R := fun v w ↦ tout u v ≤ tin u w ∧ (tout u v = tin u w → (P v ↔ P w))
  have trans : Trans R R R := by
    constructor
    intro v w z a b
    have mid := h.node w
    refine ⟨a.1.trans (mid.trans b.1), fun eq ↦ ?_⟩
    have left := a.1
    have right := b.1
    exact (a.2 (by omega)).trans (b.2 (by omega))
  have chain : (L.paths i).verts.IsChain R := by
    apply (Clip.self_chain L i).imp
    intro v w e
    exact ⟨h.step e, fun eq ↦ cl (by_contra fun bad ↦ (h.paid e bad).ne eq)⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp my
  rcases lt_trichotomy j k with lt | eq | gt
  · exact Or.inl (chain.pairwise.rel_getElem_of_lt hj hk lt)
  · subst k
    exact (ne rfl).elim
  exact Or.inr (chain.pairwise.rel_getElem_of_lt hk hj gt)

theorem Timed.level (h : Timed H u L) {i : Fin n} {x y : State V} {a : ℤ}
    (mx : x ∈ (L.paths i).verts) (my : y ∈ (L.paths i).verts)
    (ix : tin u x = a) (ox : tout u x = a) (iy : tin u y = a) (oy : tout u y = a)
    (P : State V → Prop) (cl : ∀ ⦃v w⦄, H.Adj v w → (P v ↔ P w)) : P x ↔ P y := by
  by_cases eq : x = y
  · rw [eq]
  rcases h.compare mx my eq P cl with left | right
  · exact left.2 (ox.trans iy.symm)
  exact (right.2 (oy.trans ix.symm)).symm

private theorem Timed.cut (h : Timed H u L) (S : Finset (State V))
    (cross : ∀ x ∈ S, ∀ y ∈ S, tin u x < tout u y) : S.card ≤ n := by
  have path (x : S) : ∃ i, x.val ∈ (L.paths i).verts :=
    h.used _ (cross _ x.property _ x.property)
  choose f mem using path
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have mx := mem x
    rw [eq] at mx
    rcases h.compare mx (mem y) ne (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl) with a | b
    · exact (cross _ y.property _ x.property).not_ge a.1
    exact (cross _ x.property _ y.property).not_ge b.1
  simpa using Fintype.card_le_of_injective f inj

theorem timeCuts {V : Type} [Fintype V] {D H : Digraph (State V)} {u : State V → ℤ}
    {n : ℕ} {L : Linkage D n} (h : Timed H u L) (a : ℤ) :
    (univ.filter (fun x ↦ tin u x ≤ a ∧ a < tout u x)).card ≤ n ∧
    (univ.filter (fun x ↦ tin u x < a ∧ a ≤ tout u x)).card ≤ n := by
  constructor
  · exact h.cut _ fun _ hx _ hy ↦ (mem_filter.mp hx).2.1.trans_lt (mem_filter.mp hy).2.2
  exact h.cut _ fun _ hx _ hy ↦ (mem_filter.mp hx).2.1.trans_le (mem_filter.mp hy).2.2

end GroupOptimization.GeneralDeltaIP.Flow
