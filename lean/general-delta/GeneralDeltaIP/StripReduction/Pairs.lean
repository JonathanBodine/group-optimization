import GeneralDeltaChallenges.ShortGaps

/-! # Useful pairs in the gaps of a chain

An anchor is safe at the corresponding endpoint of every adjacent
interval. Pins chosen for such an interval lie in its variable part,
so a pair witnessing a change on a restriction witnesses the same
change on the original cut.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.StripReduction

open Finset CutSystem

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
    {D : CutSystem I V G} {X Y : Finset V} {F : Finset (Finset V)} {k n : ℕ}

theorem safe (hx : D.Anchor X) (hy : D.Anchor Y) : D.Safe X Y X ∧ D.Safe X Y Y := by
  obtain ⟨_, nx, a, ha, left⟩ := hx
  obtain ⟨_, ny, b, hb, right⟩ := hy
  exact ⟨⟨nx, a, ha, fun Z hz lo _ ↦ left Z hz (.inl lo)⟩,
    ⟨ny, b, hb, fun Z hz _ hi ↦ right Z hz (.inr hi)⟩⟩

theorem pairs (restrict : GapRestriction) (bar : D.Barriers F) (size : F.card ≤ k)
    (pins : ∀ X Y, Gap F X Y → ∃ P : Finset V, P.card ≤ n ∧ (∀ v ∈ P, D.Useful X Y v) ∧
      ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → D.Effective Z → Changes P Z) :
    ∃ C : Finset (V × V), C.card ≤ k*k*(n*n) ∧
      (∀ p ∈ C, ∃ X Y, Gap F X Y ∧ D.Useful X Y p.1 ∧ D.Useful X Y p.2) ∧
      ∀ Z ∈ D.L, D.Effective Z → ∃ p ∈ C, ¬ (p.1 ∈ Z ↔ p.2 ∈ Z) := by
  classical
  choose! P small useful hit using pins
  let gaps := (F ×ˢ F).filter (fun p ↦ Gap F p.1 p.2)
  let localPairs := fun p : Finset V × Finset V ↦ P p.1 p.2 ×ˢ P p.1 p.2
  refine ⟨gaps.biUnion localPairs, ?_, ?_, ?_⟩
  · have count : gaps.card ≤ k*k := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul size size
    refine (card_biUnion_le_card_mul gaps localPairs (n*n) ?_).trans (Nat.mul_le_mul_right _ count)
    intro p hp
    have h := small _ _ (mem_filter.mp hp).2
    unfold localPairs
    rw [card_product]
    exact Nat.mul_le_mul h h
  · intro p hp
    obtain ⟨⟨X, Y⟩, hg, hm⟩ := mem_biUnion.mp hp
    have gap : Gap F X Y := (mem_filter.mp hg).2
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    exact ⟨X, Y, gap, useful _ _ gap _ hx, useful _ _ gap _ hy⟩
  intro Z hz eff
  obtain ⟨X, Y, gap, U, hu, lo, hi, active, agree⟩ := restrict D F bar Z hz eff
  obtain ⟨x, hx, y, hy, inside, outside⟩ := hit X Y gap U hu lo hi active
  have hg : (X, Y) ∈ gaps := mem_filter.mpr ⟨mem_product.mpr ⟨gap.1, gap.2.1⟩, gap⟩
  refine ⟨(x, y), mem_biUnion.mpr ⟨(X, Y), hg, mem_product.mpr ⟨hx, hy⟩⟩, ?_⟩
  intro same
  exact outside ((agree y (useful _ _ gap y hy).1).mpr
    (same.mp ((agree x (useful _ _ gap x hx).1).mp inside)))

end GroupOptimization.GeneralDeltaIP.Packing.StripReduction
