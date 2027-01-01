module

public import GroupOptimization.Statements.RootedWall
public import Challenges.GroupConstrainedIP.Lemmas.PackingData

/-! # The directed wall and packing statements, Section 5.1 -/

@[expose] public section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open DirectedPaths LinkageWall BrambleWall RootedWall FenceClosure

/-- The threshold hypothesis used in the quotient argument. -/
def Threshold (q t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : SimpleDigraph V) (B : Finset (Finset V)),
    SimpleIsIntersectingBramble D.val B → SimpleHittingNumberGe B t →
      Nonempty (WallSubdivision D.val q)

/-- Theorem 5.1 includes both the wall subdivision and the grid minor of the same order. -/
def Cylindrical : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ t : ℕ, 1 ≤ t ∧ Threshold q t ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : SimpleDigraph V) (B : Finset (Finset V)),
      SimpleIsIntersectingBramble D.val B → SimpleHittingNumberGe B t →
        HasButterflyMinor D.val (CylindricalGrid q)

/-- Lemma 5.2. One wall for all deletions, at the sharpened threshold.
In fact at most |X| rings can fail to lie in the distinguished component. -/
def Rooted : Prop :=
  ∀ (q s b t : ℕ), 1 ≤ s → s < q → s ≤ b → 1 ≤ t → Threshold q t →
    max 1 (s-1) * (t-1) + 1 ≤ b →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) (B : Finset (Finset V)),
      SimpleIsIntersectingBramble D B → SimpleHittingNumberGe B b →
        ∃ Q : Finset V → Finset V, (∀ X, X.card < s →
          IsSCCAfter D X (Q X) ∧ ∀ A ∈ B, Disjoint A X → A ⊆ Q X) ∧
          ∃ W : WallSubdivision D q, SurvivingRing W Q s

/-- Theorem 5.3 in the stronger form where all surviving packing gains
are exactly the subgroup. The same bound works for every order from 2 to m. -/
def DirectedGains : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ GroupOptimization.Wall.PackingGainsAfterDeletion.{0,0,0} m C

end GroupOptimization.GeneralDeltaIP.Paper.S5
