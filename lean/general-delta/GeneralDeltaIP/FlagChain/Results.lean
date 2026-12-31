import GeneralDeltaIP.FlagLaws.Results

/-! # Chains and single-word extensions

A chain with arbitrary endpoints embeds into a complete flag by adding
two endpoints. Adjoining one word costs at most one nonregular layer
by the codimension estimate.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary Finset Module
open scoped Classical

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

theorem chain_le (F : ℕ → Set ι) (n : ℕ) (h : Monotone F)
    (hb : ∀ i, i < n → ¬ Regular (grade U (F i) (F (i+1)))) :
    n ≤ nonregularity U := by
  let G := fun i : ℕ ↦ if i = 0 then (∅ : Set ι) else
    if i ≤ n+1 then F (i-1) else Set.univ
  have mono : Monotone G := by
    intro i j hij
    dsimp only [G]
    split_ifs <;> first | exact Set.empty_subset _ | exact Set.subset_univ _ |
      exact h (Nat.sub_le_sub_right hij 1) | omega
  have step (i : ℕ) (hi : i ≤ n) : G (i+1) = F i := by simp [G,hi]
  have top : G (n+2) = Set.univ := by simp [G]
  refine le_trans ?_ (bad_le U (by omega : 1 ≤ n+2) mono (by simp [G]) top)
  rw [← card_range n]
  refine card_le_card_of_injOn Nat.succ ?_ Nat.succ_injective.injOn
  intro i hi
  have lt := mem_range.mp hi
  refine mem_filter.mpr ⟨mem_range.mpr (by simp; omega),?_⟩
  rw [step i lt.le,step (i+1) lt]
  exact hb i lt

theorem adjoin_le (w : ι → ZMod 2) :
    nonregularity (U ⊔ Submodule.span (ZMod 2) {w}) ≤ nonregularity U + 1 := by
  refine (lipschitz _ U).trans (Nat.add_le_add_left ?_ _)
  rw [codimSum_comm,codimSum_of_le le_sup_left]
  have dim : finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) ≤ 1 := by
    by_cases hw : w = 0
    · rw [hw,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]
      exact Nat.zero_le _
    exact (finrank_span_singleton hw).le
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {w})
  omega

end GroupOptimization.GeneralDeltaIP.Flag
