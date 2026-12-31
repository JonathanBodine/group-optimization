import GeneralDeltaChallenges.PeelFlow

/-! # Bottleneck of a path carrying positive flow -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {k : ℤ} {f g : Node V → Node V → ℤ}
  {D : Finset (Node V × Node V)}

@[simp] theorem mem_live {e : Node V × Node V} : e ∈ live f ↔ 0 < f e.1 e.2 := by
  simp [live]

theorem live_mono (h : g ≤ f) : live g ⊆ live f :=
  fun _ e ↦ mem_live.mpr ((mem_live.mp e).trans_le (h _ _))

section
omit [Fintype V]

theorem amount_le (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V)) :
    amount k f D ≤ k :=
  min'_le _ _ (mem_insert_self _ _)

theorem amount_le_arc (k : ℤ) (f : Node V → Node V → ℤ) {u v} (e : (u,v) ∈ D) :
    amount k f D ≤ f u v :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem (fun p : Node V × Node V ↦ f p.1 p.2) e))

theorem amount_eq (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V)) :
    amount k f D = k ∨ ∃ e ∈ D, f e.1 e.2 = amount k f D := by
  have h : amount k f D ∈ insert k (D.image fun e ↦ f e.1 e.2) := min'_mem _ _
  exact (mem_insert.mp h).imp_right mem_image.mp

end

theorem amount_pos (hk : 0 < k) (sub : D ⊆ live f) : 0 < amount k f D := by
  rcases amount_eq k f D with eq | ⟨e,he,eq⟩
  · exact hk.trans_eq eq.symm
  exact (mem_live.mp (sub he)).trans_eq eq

theorem next_zero (L : Numbering V) (z : V) (nn : ∀ u v, 0 ≤ f u v) :
    next L z 0 f = (0,f) := by
  have zero : amount 0 f (path L z f) = 0 := by
    rcases amount_eq 0 f (path L z f) with eq | ⟨e,_,eq⟩
    · exact eq
    exact le_antisymm (amount_le ..) ((nn _ _).trans_eq eq)
  simp [next, zero]

end GroupOptimization.GeneralDeltaIP.Stable.Peel
