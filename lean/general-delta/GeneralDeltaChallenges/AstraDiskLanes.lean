import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

/-! # D.48. Lanes of roles -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

/-- The comparisons at equal items are also homogeneous. We do not
need to delete either endpoint. -/
def Lanes : Prop :=
  ∀ {R : Type} [Fintype R] {n : ℕ} (f : R → Fin n → ℤ),
    3 ≤ n → Function.Injective (Function.uncurry f) →
    (∀ a b i j k l, i < j → k < l → (f a i < f b j ↔ f a k < f b l)) →
    (∀ a b i j, f a i < f b i ↔ f a j < f b j) →
    ∃ L : R → R → Prop, Equivalence L ∧
      (∀ a b, ¬ L a b →
        (∀ c d, L a c → L b d → ∀ i j, f c i < f d j) ∨
        (∀ c d, L a c → L b d → ∀ i j, f d i < f c j)) ∧
      ∀ a,
        (∀ b c, L a b → L a c → ∀ i j, i < j → f b i < f c j) ∨
        (∀ b c, L a b → L a c → ∀ i j, i < j → f b j < f c i)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
