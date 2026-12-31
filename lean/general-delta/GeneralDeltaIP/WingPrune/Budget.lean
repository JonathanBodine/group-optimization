import GeneralDeltaIP.WingPrune.Order
import GeneralDeltaIP.WingPin.Results

/-! # Bounding the order of all pinned groups together -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {P : Set ι → Prop} {p : ι → C} {M Y : Finset C} {F : Finset (Finset C)} {n : ℕ}

theorem budget_le {s n : ℕ} (hs : s < 2 * n) :
    s + (s + 1) * (2 * s + 1) ≤ smallBudget n := by
  have h : s + (s + 1) * (2 * s + 1) ≤ 2 * (s + 1) ^ 2 := by nlinarith
  exact h.trans (by unfold smallBudget; gcongr <;> omega)

theorem packed_iff {A : Finset (Finset C)} {c : C} :
    c ∈ packed A ↔ ∃ S ∈ A, c ∈ S := Finset.mem_biUnion

theorem order_union (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (S T : Finset C) :
    order B p (S ∪ T) ≤ order B p S + order B p T := by
  rw [order, region_union]
  exact cutOrder_union_le _ _ _

variable (t : Flag.Tangle B (smallBudget n) P) (hy : order B p Y < 2 * n)
    (g : Groups (order B p) (fun S ↦ P (region p S)) M Y F)

include t hy g

theorem small_group {A : Finset C} (ha : A ∈ F) :
    order B p A ≤ 2 * order B p Y + 1 ∧ P (region p A) := by
  obtain ⟨hP,he⟩ := g.tight A ha
  have hl := budget_le hy
  rw [add_mul,one_mul] at hl
  have ord : order B p A ≤ 2 * order B p Y + 1 := by
    have e : (Y ∪ A) \ Y = A := by
      ext i
      have h : i ∈ Y → i ∉ A := fun hi ↦ Finset.disjoint_left.mp (g.separate _ ha) hi
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    have r := cutOrder_diff_le B (region p (Y ∪ A)) (region p Y)
    rw [← region_diff, e] at r
    unfold order at he ⊢
    omega
  exact ⟨ord,t.subset (show order B p (Y ∪ A) ≤ smallBudget n by omega) hP
    (region_mono p Finset.subset_union_right) (ord.trans (by omega))⟩

theorem small_packed (N : Finset (Finset C)) (sub : N ⊆ F) (card : N.card ≤ order B p Y) :
    order B p (packed N) ≤ N.card * (2 * order B p Y + 1) ∧ P (region p (packed N)) := by
  induction N using Finset.induction_on with
  | empty =>
    simp [packed,order,region_empty,t.empty]
  | @insert A N ha ih =>
    obtain ⟨s,u⟩ := Finset.insert_subset_iff.mp sub
    rw [Finset.card_insert_of_notMem ha] at card
    obtain ⟨oA,pA⟩ := small_group t hy g s
    obtain ⟨oN,pN⟩ := ih u (by omega)
    have e : packed (insert A N) = A ∪ packed N := by simp [packed]
    rw [e,Finset.card_insert_of_notMem ha]
    have ord : order B p (A ∪ packed N) ≤ (N.card + 1) * (2 * order B p Y + 1) := by
      rw [add_mul,one_mul]
      exact (order_union B p _ _).trans (by omega)
    have hl := budget_le hy
    have h₁ := Nat.mul_le_mul_right (2 * order B p Y + 1)
      (show N.card + 1 ≤ order B p Y + 1 by omega)
    rw [add_mul,one_mul] at h₁
    rw [add_mul,one_mul] at ord
    refine ⟨by rw [add_mul,one_mul]; exact ord,?_⟩
    rw [region_union]
    exact t.union (oA.trans (by omega))
      (oN.trans (by omega)) pA pN (by rw [← region_union]; exact ord.trans (by omega))

end GroupOptimization.GeneralDeltaIP.Wing
