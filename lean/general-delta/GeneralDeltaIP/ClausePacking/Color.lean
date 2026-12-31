import GeneralDeltaChallenges.BinaryClauses

/-! # Extending a balanced coloring to the separate complement vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (B : Finset (Point V))

def originals : Finset V := univ.filter fun i ↦ Sum.inl i ∈ B

/-- If neither original is present, the two detached complements are
ordered by their distinct original indices. -/
private def earlier (i j : V) : Bool :=
  decide (Fintype.equivFin V i < Fintype.equivFin V j)

private theorem distinct {i j : V} (ne : i ≠ j) : earlier i j ≠ earlier j i := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne ne) with h | h
  · simp [earlier, h, h.asymm]
  simp [earlier, h, h.asymm]

private def extend (c : V → Bool) : Point V → Bool
  | .inl i => c i
  | .inr (i,y) =>
    if i ∈ originals B then !(c i)
    else if y.1 ∈ originals B then !(c y.1 == y.2)
    else earlier i y.1

private theorem ref_color (c : V → Bool) (x y : Literal V) (mem : ref x y ∈ B) :
    extend B c (ref x y) =
      if x.1 ∈ originals B then (c x.1 == x.2)
      else if y.1 ∈ originals B then !(c y.1 == y.2)
      else earlier x.1 y.1 := by
  rcases x with ⟨i, b⟩
  cases b with
  | false => simp [ref, extend]
  | true =>
    have h : i ∈ originals B := mem_filter.mpr ⟨mem_univ _, mem⟩
    simp [ref, extend, h]

theorem extend_proper (C : System V) (bal : Balanced C (originals B)) :
    ∃ d, Proper (graph C) B d := by
  obtain ⟨c, proper⟩ := bal
  refine ⟨extend B c, ?_⟩
  intro u hu v hv edge
  rcases edge with link | ⟨x, y, ban, rfl, rfl⟩
  · have opposite (i : V) (hi : Sum.inl i ∈ B) (y : Literal V) :
        extend B c (.inl i) ≠ extend B c (.inr (i,y)) := by
      have h : i ∈ originals B := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [extend, h]
    rcases u with i | ⟨i, x⟩ <;> rcases v with j | ⟨j, y⟩
    · exact link.elim
    · change i = j at link
      subst j
      exact opposite i hu y
    · change j = i at link
      subst i
      exact (opposite j hv x).symm
    exact link.elim
  rw [ref_color B c x y hu, ref_color B c y x hv]
  by_cases hx : x.1 ∈ originals B
  · by_cases hy : y.1 ∈ originals B
    · simpa only [ite_eq_left hx, ite_eq_left hy] using proper x y hx hy ban
    simp [hx, hy]
  by_cases hy : y.1 ∈ originals B
  · simp [hx, hy]
  simpa [hx, hy] using distinct (C.diff ban)

end GroupOptimization.GeneralDeltaIP.Stable.Clause
