import GeneralDeltaIP.AstraRegular.Adapt

/-! # The explicit Ramsey selection in Theorem 5.11 -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack

open Finset Relations
open scoped Classical

abbrev Color (B : Set Point) := B → ↥(Bᶜ : Set Point) → ZMod 2

theorem colorBound (B : Set Point) : Fintype.card (Color B) ≤ 2^12 := by
  have eq := Fintype.card_congr (Equiv.Set.sumCompl B)
  rw [Fintype.card_sum,card_point] at eq
  unfold Color
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have high : Fintype.card B ≤ 7 := by omega
  interval_cases h : Fintype.card B <;> simp_all <;> omega

/-- Adapt the first-color induction of Paper II and Appendix D to
natural-number indices and an arbitrary palette of at most q colors. -/
theorem firstColor {C : Type} [Fintype C] [Nonempty C] (q : ℕ) (cost : Fintype.card C ≤ q)
    (color : ℕ → ℕ → C) (m : ℕ) (A : Finset ℕ) (big : (q+1)^m ≤ A.card) :
    ∃ T ⊆ A, T.card = m ∧ ∃ label : ℕ → C,
      ∀ i ∈ T, ∀ j ∈ T, i < j → color i j = label i := by
  let zero := Classical.arbitrary C
  induction m generalizing A with
  | zero => exact ⟨∅, empty_subset _, rfl, fun _ ↦ zero, by simp⟩
  | succ m ih =>
    rw [pow_succ',add_mul,one_mul] at big
    have pos : 1 ≤ (q+1)^m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have ne : A.Nonempty := card_pos.mp (by omega)
    let a := A.min' ne
    have mem : a ∈ A := min'_mem A ne
    have size : (univ : Finset C).card * (q+1)^m ≤ (A.erase a).card := by
      rw [card_univ,card_erase_of_mem mem]
      exact (Nat.mul_le_mul_right _ cost).trans (by omega)
    obtain ⟨c,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun j (_ : j ∈ A.erase a) ↦ mem_univ (color a j)) ⟨zero,mem_univ _⟩ size
    obtain ⟨T,sub,card,label,h⟩ := ih _ large
    have inside {i} (hi : i ∈ T) : i ∈ A.erase a ∧ color a i = c := mem_filter.mp (sub hi)
    have out : a ∉ T := fun hit ↦ (mem_erase.mp (inside hit).1).1 rfl
    refine ⟨insert a T,insert_subset mem (fun _ hi ↦ (mem_erase.mp (inside hi).1).2),
      by rw [card_insert_of_notMem out,card],fun i ↦ if i = a then c else label i,?_⟩
    intro i hi j hj lt
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · omega
      simpa using (inside hj).2
    have off := (mem_erase.mp (inside hi).1).1
    rcases mem_insert.mp hj with rfl|hj
    · exact (not_lt_of_ge (min'_le A _ (mem_erase.mp (inside hi).1).2) lt).elim
    simpa [off] using h i hi j hj lt

theorem ramsey {C : Type} [Fintype C] [Nonempty C] {q m : ℕ} (cost : Fintype.card C ≤ q)
    (color : ℕ → ℕ → C) (A : Finset ℕ) (big : (q+1)^(q*m+1) ≤ A.card) :
    ∃ p : Fin (m+1) ↪o ℕ, (∀ i, p i ∈ A) ∧
      ∃ c, ∀ i j, i < j → color (p i) (p j) = c := by
  obtain ⟨T,sub,card,label,h⟩ := firstColor q cost color _ A big
  have large : (univ : Finset C).card * m < T.card := by
    rw [card_univ,card]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ cost)
  obtain ⟨c,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ T) ↦ mem_univ (label i)) large
  obtain ⟨S,hs,eq⟩ := exists_subset_card_eq (show m+1 ≤ _ from many)
  let p := S.orderEmbOfFin eq
  have good (i) : p i ∈ T ∧ label (p i) = c := mem_filter.mp (hs (S.orderEmbOfFin_mem eq i))
  exact ⟨p,fun i ↦ sub (good i).1,c,fun i j lt ↦
    (h _ (good i).1 _ (good j).1 (p.strictMono lt)).trans (good i).2⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack
