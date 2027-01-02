import GroupOptimization.DeltaModularIP.Shared.Border.Cycle
import GroupOptimization.DeltaModularIP.Shared.Cross.Line

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Border Timed

theorem outerAdmissible :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), consistent P → admissible (outer P) := by
  intro R C S T P good I J _ _ p q x y I' J' _ _ p' q'
  exact readBand (sample P p q x y) (good p q x y) id id x y p' q'

theorem order :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), consistent P → ordered P := by
  intro R C S T P good I J _ _ p q x y
  obtain ⟨t, large, valid⟩ := good p q x y (2 * min (Fintype.card I) (Fintype.card J))
  obtain ⟨f, _, up, down⟩ := acyclic (sample P p q x y) t large valid
  have bit : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
  refine ⟨fun i ↦ -(f (.inl i) : ℤ), fun j ↦ -(f (.inr j) : ℤ), ?_⟩
  intro i j
  constructor
  · intro ne
    exact neg_lt_neg (Int.ofNat_lt.mpr (up i j (bit _ _ ne)))
  · intro ne
    exact neg_lt_neg (Int.ofNat_lt.mpr (down i j (bit _ _ ne)))

end GroupOptimization.DeltaModularIP.Shared.Cross
