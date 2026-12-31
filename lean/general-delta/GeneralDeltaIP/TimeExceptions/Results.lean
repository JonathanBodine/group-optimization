import GeneralDeltaChallenges.TrackContacts
import GeneralDeltaIP.TimeCuts.Results
import GeneralDeltaIP.ClipTracks.Results

/-! # Reference tracks at time zero

A track with a strict jump contributes a distinct state to one of
the two half-open cuts. At a zero-duration contact, the label of the
reference track is constant along the level part of each linkage path.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {m r : ℕ}
  {P : Linkage D m} {Q : Linkage D r} {u : State V → ℤ}

private theorem levelTracks (h : Timed Q.arcGraph u P) :
    (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts,
      tin u x = 0 ∧ tout u x = 0 ∧ P.UsesVertex x)).card ≤ m := by
  let J := univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x = 0 ∧ tout u x = 0 ∧ P.UsesVertex x
  have contact (j : J) : ∃ i, ∃ x ∈ (Q.paths j).verts,
      x ∈ (P.paths i).verts ∧ tin u x = 0 ∧ tout u x = 0 := by
    obtain ⟨x, hx, a, b, i, hi⟩ := (mem_filter.mp j.property).2
    exact ⟨i, x, hx, hi, a, b⟩
  choose f hit using contact
  have inj : Function.Injective f := by
    intro j k eq
    obtain ⟨x, xq, xp, ix, ox⟩ := hit j
    obtain ⟨y, yq, yp, iy, oy⟩ := hit k
    rw [eq] at xp
    have same := h.level xp yp ix ox iy oy (fun v ↦ v ∈ (Q.paths j).verts)
      (fun _ _ e ↦ trackLabel Q j e)
    exact Subtype.ext (by_contra fun ne ↦ Q.disjoint ne (same.mp xq) yq)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem jumpTracks {V : Type} [Fintype V] {D : Digraph (State V)} {m r : ℕ}
    {P : Linkage D m} {Q : Linkage D r} {u : State V → ℤ} (h : Timed Q.arcGraph u P) :
    (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts,
      tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ tin u x < tout u x)).card ≤ 2*m := by
  let J := univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ tin u x < tout u x
  let X := univ.filter fun x ↦ tin u x ≤ 0 ∧ 0 < tout u x
  let Y := univ.filter fun x ↦ tin u x < 0 ∧ 0 ≤ tout u x
  have contact (j : J) : ∃ x : ↥(X ∪ Y), x.val ∈ (Q.paths j).verts := by
    obtain ⟨x, hx, a, b, lt⟩ := (mem_filter.mp j.property).2
    have mem : x ∈ X ∪ Y := by
      simp only [X, Y, mem_union, mem_filter, mem_univ, true_and]
      omega
    exact ⟨⟨x, mem⟩, hx⟩
  choose f hit using contact
  have inj : Function.Injective f := by
    intro j k eq
    have hx := hit j
    rw [eq] at hx
    exact Subtype.ext (by_contra fun ne ↦ Q.disjoint ne hx (hit k))
  have le : J.card ≤ (X ∪ Y).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  obtain ⟨hx, hy⟩ := timeCuts h 0
  rw [two_mul]
  exact le.trans ((card_union_le _ _).trans (add_le_add hx hy))

theorem timeExceptions {V : Type} [Fintype V] {D : Digraph (State V)} {m r : ℕ}
    {P : Linkage D m} {Q : Linkage D r} {u : State V → ℤ} (h : Timed Q.arcGraph u P) :
    (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts, tin u x ≤ 0 ∧ 0 ≤ tout u x ∧
      (tin u x < tout u x ∨ P.UsesVertex x))).card ≤ 3*m := by
  rw [show 3*m = 2*m + m by omega]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (add_le_add (jumpTracks h) (levelTracks h)))
  intro j hj
  obtain ⟨x, hx, a, b, used⟩ := (mem_filter.mp hj).2
  by_cases lt : tin u x < tout u x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, x, hx, a, b, lt⟩)
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, x, hx, by omega, by omega, used.resolve_left lt⟩)

end GroupOptimization.GeneralDeltaIP.Flow
