import GeneralDeltaIP.Paper6.ArityPartition
import GeneralDeltaIP.BlockOne.Results

/-! # The order-one pass produces a three-connected simplification -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {K D I R : Set E} {q : E → E}

/-- These are the anchor facts used in the simplification. -/
structure Anchors (U : Rows E) (K : Set E) : Prop where
  large : 6 ≤ Nat.card K
  orient : ∀ D, cutOrder U D ≤ 1 → One K D ∨ One K Dᶜ

theorem One.size [Fintype E] (h : One K D) : (K ∩ D).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr h

theorem One.union {B : Set E} [Fintype E] (a : Anchors U K)
    (d : One K D) (b : One K B) (small : cutOrder U (D ∪ B) ≤ 1) : One K (D ∪ B) := by
  refine (a.orient _ small).resolve_right fun neg ↦ ?_
  have cover : K ⊆ ((K ∩ D) ∪ (K ∩ B)) ∪ K ∩ (D ∪ B)ᶜ := by
    intro i hi
    by_cases mem : i ∈ D ∪ B
    · rcases mem with hd|hb
      · exact .inl (.inl ⟨hi,hd⟩)
      exact .inl (.inr ⟨hi,hb⟩)
    exact .inr ⟨hi,mem⟩
  have all := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have sub := Set.ncard_union_le (K ∩ D) (K ∩ B)
  have many : 6 ≤ K.ncard := a.large
  have := neg.size
  have := d.size
  have := b.size
  omega

theorem Uniform.cell (d : Uniform q D) (w : Whole q D) {i : E} (hi : i ∈ D) :
    D = fiber q (q i) :=
  Set.Subset.antisymm (fun _ hj ↦ d hj hi) (fun _ hj ↦ w (Eq.symm hj) hi)

variable [Fintype E]

theorem Uniform.no_gain (d : Uniform q D) (w : Whole q D) (hp : Pivots U q I) :
    ¬ PrivateGain U I D := by
  intro gain
  unfold PrivateGain at gain
  by_cases h : D.Nonempty
  · obtain ⟨i,hi⟩ := h
    rw [d.cell w hi,(hp _).card] at gain
    exact (lt_irrefl _ gain)
  rw [Set.not_nonempty_iff_eq_empty.mp h] at gain
  have le := Submodule.finrank_le (sectionSpace U (∅ : Set E))
  apply (not_lt_of_ge (show finrank F (sectionSpace U (∅ : Set E)) ≤ Nat.card ↥(∅ ∩ I) from le.trans ?_)) gain
  simp

private theorem small_power {n m : ℕ} (small : n < 2) (lt : n < m) : 2 ^ n ≤ m := by
  interval_cases n <;> norm_num <;> omega

theorem Lower.three (l : Lower U K q) (a : Anchors U K)
    (hp : Pivots U q I) (hr : Simplifies (center U I) R) (large : 4 ≤ Nat.card R) :
    ThreeConnected (project (center U I) R) := by
  rw [Nat.card_eq_fintype_card] at large
  refine ⟨large,?_⟩
  intro A
  let V := project (center U I) R
  by_contra! bad
  obtain ⟨low,left,right⟩ := (show cutOrder V A < 2 ∧ cutOrder V A < Nat.card A ∧
      cutOrder V A < Nat.card ↥(Aᶜ : Set R) from by simpa only [lt_min_iff] using bad)
  have gap := hr.simple.rank_gap (X := A) (small_power low left)
  have opp := hr.simple.rank_gap (X := Aᶜ) (by rw [cutOrder_compl]; exact small_power low right)
  rw [cutOrder_compl] at opp
  have assign := assigns_one (P := One K) hp hr (fun j ↦ ⟨l.thin j,l.anchor j⟩) A
  obtain ⟨X,hx,hc,hg,hg',_⟩ := lift_eq _ _ _ _ _ hp hr assign gap opp
  have small : cutOrder U X ≤ 1 := hc.trans (show cutOrder V A ≤ 1 by omega)
  rcases a.orient X small with left|right
  · exact (l.done X hx small left).no_gain hx hp hg
  exact (l.done Xᶜ hx.compl (by rwa [cutOrder_compl]) right).no_gain hx.compl hp hg'

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
