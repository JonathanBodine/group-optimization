import GeneralDeltaChallenges.FlowEqualityTest

/-! # Character filtering of an alternating pairing expansion -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {K V J G : Type} [Field K] [AddCommGroup G]

inductive Paired (r : V → V → G → Prop) : List V → G → Prop
  | nil : Paired r [] 0
  | pair {x y L M a b} : r x y a → Paired r (L ++ M) b →
      Paired r (x :: (L ++ y :: M)) (a+b)

structure Evaluation [Fintype J] (χ : J → G → K) (B : J → V → V → K)
    (r : V → V → G → Prop) : Prop where
  entry : ∀ x y (w : J → K), ∑ j, w j * B j x y ≠ 0 →
    ∃ g : G, r x y g ∧ ∑ j, w j * χ j g ≠ 0
  mul : ∀ j x y, χ j (x+y) = χ j x * χ j y
  one : ∀ j, χ j 0 = 1

def FilterGain : Prop :=
  ∀ {K V J G : Type} [Field K] [Fintype J] [AddCommGroup G]
    (χ : J → G → K) (B : J → V → V → K) (r : V → V → G → Prop),
    Evaluation χ B r → (∀ g, g ≠ 0 → ∑ j, χ j g = 0) →
    ∀ (L : List V) (a : G), ¬Paired r L a → ∑ j, χ j (-a) * pf (B j) L = 0

end GroupOptimization.GeneralDeltaIP.Flow.Wick
