import GeneralDeltaIP.Width.Basic
import GeneralDeltaIP.Three.Cut

/-! # Finding a balanced cut in a rooted binary layout -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι : Type} [Field K] [Fintype ι] {U : Submodule K (ι → K)}
  {w : ℕ} {S : Set ι}

private theorem card_union_le (S T : Set ι) :
    Nat.card ↥(S ∪ T : Set ι) ≤ Nat.card S + Nat.card T := by
  rw [← Nat.card_sum]
  let f : S ⊕ T → ↥(S ∪ T : Set ι) :=
    Sum.elim (fun i ↦ ⟨i, Or.inl i.property⟩) (fun i ↦ ⟨i, Or.inr i.property⟩)
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x, hx | hx⟩
  · exact ⟨.inl ⟨x, hx⟩, rfl⟩
  · exact ⟨.inr ⟨x, hx⟩, rfl⟩

/-- If this subtree is too large to be balanced, one of its two children
still has at least a third of all labels. A leaf cannot be too large. -/
theorem Layout.balanced (h : Layout U w S) (hn : 2 ≤ Nat.card ι)
    (hs : Nat.card ι ≤ 3 * Nat.card S) :
    ∃ X : Set ι, cutOrder U X ≤ w ∧
      Nat.card ι ≤ 3 * min (Nat.card X) (Nat.card ↥(Xᶜ : Set ι)) := by
  induction h with
  | @leaf S hl hc =>
    have := Three.labels S
    exact ⟨S, hc, by omega⟩
  | @fork S T _ _ _ hc ih it =>
    have := Three.labels (S ∪ T)
    have := card_union_le S T
    by_cases hS : Nat.card ι ≤ 3 * Nat.card S
    · exact ih hS
    by_cases hT : Nat.card ι ≤ 3 * Nat.card T
    · exact it hT
    exact ⟨S ∪ T, hc, by omega⟩

theorem balanced_cut (U : Submodule K (ι → K)) (hn : 2 ≤ Nat.card ι) :
    ∃ S : Set ι, cutOrder U S ≤ branchWidth U ∧
      Nat.card ι ≤ 3 * min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι)) := by
  apply Layout.balanced (branchAtMost_width U) hn
  rw [Nat.card_congr (Equiv.Set.univ ι)]
  omega

theorem card_le_three_mul_of_controlled (U : Submodule (ZMod 2) (ι → ZMod 2))
    (g : ℕ → ℕ) (hg : Monotone g) (hp : ∀ w, 0 < g w) (hc : Minimum.Controlled U g) :
    Nat.card ι ≤ 3 * g (branchWidth U) := by
  by_cases hn : 2 ≤ Nat.card ι
  · obtain ⟨S, hs, hb⟩ := balanced_cut U hn
    exact hb.trans (Nat.mul_le_mul_left _ ((hc S).trans (hg hs)))
  · have := hp (branchWidth U)
    omega

end GroupOptimization.GeneralDeltaIP.Binary
