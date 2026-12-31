import GeneralDeltaIP.OddRemnants.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Pairing successive vertices of a cycle

A cycle is a minimal nonempty invariant set. Its whole vertex set
or the remainder after deleting one vertex has at most one entrance
from its complement. Taking the first two vertices preserves this
property and pairs every even remainder.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Remnants

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {σ : U → U} {S R : Finset U}

private theorem next_pair (closed : ∀ z ∈ S, σ z ∈ S)
    (minimal : ∀ T ⊆ S, T.Nonempty → (∀ z ∈ T, σ z ∈ T) → S ⊆ T)
    (sub : R ⊆ S) (large : 1 < R.card) {x : U} (hx : x ∈ R)
    (entry : ∀ z ∈ S, z ∉ R → σ z ∈ R → σ z = x) :
    σ x ∈ R ∧ σ x ≠ x := by
  by_contra fail
  have trap : ∀ z ∈ insert x (S \ R), σ z ∈ insert x (S \ R) := by
    intro z hz
    have h : z ∈ S := (insert_subset (sub hx) sdiff_subset) hz
    by_cases inside : σ z ∈ R
    · apply mem_insert.mpr
      left
      rcases mem_insert.mp hz with rfl | out
      · exact by_contra fun ne ↦ fail ⟨inside, ne⟩
      exact entry z h (mem_sdiff.mp out).2 inside
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨closed z h, inside⟩)
  have all := minimal _ (insert_subset (sub hx) sdiff_subset) (insert_nonempty ..) trap
  have le : R ⊆ {x} := by
    intro y hy
    exact mem_singleton.mpr ((mem_insert.mp (all (sub hy))).resolve_right
      fun m ↦ (mem_sdiff.mp m).2 hy)
  exact large.not_ge ((card_le_card le).trans_eq (card_singleton _))

private theorem even_pairs (sym : ∀ ⦃x y⦄, E x y → E y x)
    (closed : ∀ z ∈ S, σ z ∈ S) (edges : ∀ z ∈ S, E z (σ z))
    (minimal : ∀ T ⊆ S, T.Nonempty → (∀ z ∈ T, σ z ∈ T) → S ⊆ T)
    (sub : R ⊆ S) (even : Even R.card)
    (entry : ∃ c, ∀ z ∈ S, z ∉ R → σ z ∈ R → σ z = c) : Pairs E R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | nonempty
    · exact Pairs.empty
    obtain ⟨c, hc⟩ := entry
    obtain ⟨x, hx, first⟩ : ∃ x ∈ R, ∀ z ∈ S, z ∉ R → σ z ∈ R → σ z = x := by
      by_cases h : c ∈ R
      · exact ⟨c, h, hc⟩
      obtain ⟨x, hx⟩ := nonempty
      exact ⟨x, hx, fun z hz out m ↦ (h (hc z hz out m ▸ m)).elim⟩
    have large : 1 < R.card := by
      obtain ⟨n, hn⟩ := even
      have := card_pos.mpr nonempty
      omega
    obtain ⟨hy, ne⟩ := next_pair closed minimal sub large hx first
    let P : Finset U := {x, σ x}
    have incl : P ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
    have size : P.card = 2 := card_pair ne.symm
    have parity : Even (R \ P).card := by
      rw [card_sdiff_of_subset incl, size]
      obtain ⟨n, hn⟩ := even
      exact ⟨n-1, by omega⟩
    have rest := ih (R \ P) (sdiff_ssubset incl (insert_nonempty ..))
      (sdiff_subset.trans sub) parity (by
        refine ⟨σ (σ x), ?_⟩
        intro z hz out m
        obtain ⟨inR, notP⟩ := mem_sdiff.mp m
        by_cases rz : z ∈ R
        · have zp : z ∈ P := by_contra fun h ↦ out (mem_sdiff.mpr ⟨rz, h⟩)
          simp only [P, mem_insert, mem_singleton] at zp
          rcases zp with rfl | eq
          · exact (notP (by simp [P])).elim
          rw [eq]
        exact (notP (by rw [first z hz rz inR]; simp [P])).elim)
    have pair : Pairs E P := Pairs.edge (edges x (sub hx)) (sym (edges x (sub hx)))
    simpa only [union_sdiff_of_subset incl] using pair.join rest disjoint_sdiff

theorem cycle_cases (sym : ∀ ⦃x y⦄, E x y → E y x)
    (ne : S.Nonempty) (perm : Set.BijOn σ S S) (edges : ∀ z ∈ S, E z (σ z))
    (minimal : ∀ T ⊆ S, T.Nonempty → (∀ z ∈ T, σ z ∈ T) → S ⊆ T) :
    Pairs E S ∨ Flexible E S := by
  have closed : ∀ z ∈ S, σ z ∈ S := fun _ hz ↦ perm.mapsTo hz
  rcases Nat.even_or_odd S.card with even | odd
  · obtain ⟨c, _⟩ := ne
    exact Or.inl (even_pairs sym closed edges minimal le_rfl even
      ⟨c, fun _ hz out ↦ (out hz).elim⟩)
  refine Or.inr ⟨ne, odd, ⟨σ, perm, edges⟩, fun x hx ↦ ?_⟩
  apply even_pairs sym closed edges minimal (erase_subset _ _)
  · rw [card_erase_of_mem hx]
    obtain ⟨n, hn⟩ := odd
    exact ⟨n, by omega⟩
  refine ⟨σ x, fun z hz out _ ↦ ?_⟩
  by_cases h : z = x
  · rw [h]
  exact (out (mem_erase.mpr ⟨h, hz⟩)).elim

end GroupOptimization.GeneralDeltaIP.Flow.Remnants
