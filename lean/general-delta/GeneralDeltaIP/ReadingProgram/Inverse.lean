import GeneralDeltaIP.ReadingPropagation.Results

/-! # At most one round of propagation per variable -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

variable {m N : ℕ} {A : Matrix (Fin N) (Fin m) ℤ}

theorem build_sound (h : ∀ e, Simple (A e)) (r : ℕ) : Sound A (build A r) := by
  induction r with
  | zero =>
    constructor <;> simp [build]
  | succ r ih => exact extendSound _ h _ ih

theorem covered (h : grounded A) (r : ℕ) :
    (build A r).S = univ ∨ r ≤ (build A r).S.card := by
  induction r with
  | zero => exact .inr (Nat.zero_le _)
  | succ r ih =>
    let S := (build A r).S
    change reached A S = univ ∨ r + 1 ≤ (reached A S).card
    have sub : S ⊆ reached A S := subset_union_left
    by_cases eq : S = univ
    · exact .inl (Subset.antisymm (subset_univ _) (eq ▸ sub))
    obtain ⟨i,e,good⟩ := h S eq
    have hi : i ∈ reached A S := mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e,good⟩))
    have card := card_lt_card (show S ⊂ reached A S from ⟨sub,fun t ↦ good.1 (t hi)⟩)
    exact .inr (Nat.lt_of_le_of_lt (ih.resolve_left eq) card)

theorem inverse : Inverse := by
  intro m N A simple root
  have ok := build_sound simple m
  have all : (build A m).S = univ := by
    rcases covered root m with eq|h
    · exact eq
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa using h
  refine ⟨?_,ok.small⟩
  exact Matrix.ext fun i j ↦ ok.left i (by rw [all]; exact mem_univ _) j

end GroupOptimization.GeneralDeltaIP.Gain.Reading
