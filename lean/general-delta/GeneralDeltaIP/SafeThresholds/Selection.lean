import GeneralDeltaIP.SparseCuts.Results

/-! # Selecting many ineffective cuts of a common label

Among separated cuts at most twice the group bound are effective.
Group the remaining indices by the label of one admissible choice at
each index, then enumerate a large class in increasing order.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.SafeThresholds

open Finset
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ} {D : CutSystem I V G}

omit [AddCommGroup G] in
private theorem pigeonhole (card : Fintype.card G ≤ q) (S : Finset ℕ)
    (many : q * (2*q) < S.card) (g : ℕ → G) :
    ∃ l : G, 2*q + 1 ≤ (S.filter (fun j ↦ g j = l)).card := by
  by_contra! small
  apply many.not_ge
  calc
    S.card = ∑ l, ∑ _j ∈ S.filter (fun j ↦ g j = l), 1 := by
      rw [sum_fiberwise S g (fun _ ↦ (1 : ℕ))]
      simp
    _ ≤ ∑ _l : G, 2*q := by
      refine sum_le_sum fun l _ ↦ ?_
      simpa using Nat.le_of_lt_succ (small l)
    _ ≤ q * (2*q) := by simpa using Nat.mul_le_mul_right (2*q) card

def count (q : ℕ) := 2*q + q*(2*q) + 1

theorem select (card : Fintype.card G ≤ q) (test : D.Test q)
    (X : ℕ → Finset V) (mem : ∀ j, X j ∈ D.L) (sep : Pairwise (fun j k ↦ D.Apart (X j) (X k))) :
    ∃ (f : Fin (2*q+1) ↪o ℕ) (a : Fin (2*q+1) → I → Tag G) (l : G),
      (∀ j, f j < count q) ∧ (∀ j, ¬ D.Effective (X (f j))) ∧
      (∀ j, D.Admits (X (f j)) (a j)) ∧ ∀ j, ∑ i, (a j i).1 = l := by
  let R := range (count q)
  let E := R.filter (fun j ↦ D.Effective (X j))
  have small : E.card ≤ 2*q := by
    rw [← Fintype.card_coe]
    exact sparseCuts card D test (fun j : E ↦ X j) (fun _ ↦ mem _)
      (fun j ↦ (mem_filter.mp j.property).2) (fun _ _ ne ↦ sep (ne ∘ Subtype.ext))
  let S := R.filter (fun j ↦ ¬ D.Effective (X j))
  have many : q*(2*q) < S.card := by
    have h : E.card + S.card = 2*q + q*(2*q) + 1 :=
      (card_filter_add_card_filter_not _).trans (card_range _)
    omega
  choose a ha using fun (j : ℕ) (i : I) ↦ D.offers i _ (mem j)
  let g := fun j ↦ ∑ i, (a j i).1
  obtain ⟨l, large⟩ := pigeonhole card S many g
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq large
  let f := U.orderEmbOfFin size
  have spec (j) : (f j ∈ R ∧ ¬ D.Effective (X (f j))) ∧ g (f j) = l := by
    have h := mem_filter.mp (sub (U.orderEmbOfFin_mem size j))
    exact ⟨mem_filter.mp h.1, h.2⟩
  exact ⟨f, a ∘ f, l, fun j ↦ mem_range.mp (spec j).1.1, fun j ↦ (spec j).1.2,
    fun j ↦ ha _, fun j ↦ (spec j).2⟩

end GroupOptimization.GeneralDeltaIP.Packing.SafeThresholds
