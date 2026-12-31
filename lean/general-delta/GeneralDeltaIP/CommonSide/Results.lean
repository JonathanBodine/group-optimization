import GeneralDeltaChallenges.TimeSheets
import GroupOptimization.Statements.LinkageWall
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Powerset

/-! # Transferring a rectangle of contacts to the restricted linkages -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths LinkageWall Finset
open scoped Classical

private theorem pull_indices {m k : ℕ} (e : Fin k ↪ Fin m) (I : Finset (Fin m))
    (survives : ∀ i ∈ I, ∃ j, e j = i) :
    ∃ T : Finset (Fin k), T.card = I.card ∧ ∀ j ∈ T, e j ∈ I := by
  refine ⟨I.preimage e e.injective.injOn, ?_, fun j hj ↦ mem_preimage.mp hj⟩
  have all : ∀ i ∈ I, i ∈ Set.range e := survives
  rw [card_preimage, filter_true_of_mem all]

theorem commonSide {U : Type} {D : Digraph U} {m r k l z K : ℕ}
    {P : Linkage D m} {Q : Linkage D r} {C : Linkage D k} {E : Linkage D l} {A : Set U}
    (p : OnSide P A C) (q : OnSide Q A E) (pos : 0 < z)
    (large : 2^m * (K*m) < (univ.filter (fun j ↦ z ≤ (univ.filter fun i ↦
      ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A).card)).card) :
    1 ≤ k ∧ CommonContacts C E z (K*k) := by
  let F := fun j ↦ univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A
  let R := univ.filter fun j ↦ z ≤ (F j).card
  have size : (univ : Finset (Finset (Fin m))).card * (K*m) < R.card := by
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    exact large
  obtain ⟨B, _, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := F) (fun _ _ ↦ mem_univ _) size
  let J := R.filter fun j ↦ F j = B
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt many)
  have enough : z ≤ B.card := by
    obtain ⟨mR, eq⟩ := mem_filter.mp hj₀
    rw [← eq]
    exact (mem_filter.mp mR).2
  obtain ⟨I, sub, card⟩ := exists_subset_card_eq enough
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := card_pos.mp (card.symm ▸ pos)
  have meet (i) (hi : i ∈ I) (j) (hj : j ∈ J) :
      ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A := by
    have m : i ∈ F j := by rw [(mem_filter.mp hj).2]; exact sub hi
    exact (mem_filter.mp m).2
  obtain ⟨e, left, pe⟩ := p
  obtain ⟨f, right, qf⟩ := q
  obtain ⟨T, ht, ti⟩ := pull_indices e I (by
    intro i hi
    obtain ⟨x, hx, _, ax⟩ := meet i hi j₀ hj₀
    exact pe i ⟨x, hx, ax⟩)
  obtain ⟨W, hw, wj⟩ := pull_indices f J (by
    intro j hj
    obtain ⟨x, _, hx, ax⟩ := meet i₀ hi₀ j hj
    exact qf j ⟨x, hx, ax⟩)
  have km : k ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  have tk : T.card ≤ k := by simpa using card_le_univ T
  refine ⟨by omega, T, W, ht.trans card, ?_, ?_⟩
  · rw [hw]
    exact (Nat.mul_le_mul_left K km).trans many.le
  intro i hi j hj
  obtain ⟨x, hx, hy, ax⟩ := meet _ (ti i hi) _ (wj j hj)
  exact ⟨x, (left i x).mpr ⟨hx, ax⟩, (right j x).mpr ⟨hy, ax⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow
