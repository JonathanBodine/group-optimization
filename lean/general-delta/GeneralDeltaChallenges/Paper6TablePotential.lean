import GeneralDeltaChallenges.Paper6Tables
import Challenges.GroupConstrainedIP.Lemmas.TableData

/-! # Lemma 6.4(3). Pairwise range of potential displacement

Convert step-exchange tables to the splitting hypothesis used by the
rooted graph problem of Paper II. Both minima use the same anchored
graph, bounds and tables. The second one also meets the target label.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Polyhedra FlowPrivate GroupConstrainedIP
open scoped Classical

def PotentialProximity : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G],
    (∀ (T : Menu G) (h : 0 < T.size), T.Exchange → (T.table h).Splitting) ∧
    ∀ {n e k : ℕ} (P : TableGraph G n e k) (o : Fin n)
      (x : Vec ℤ n) (X : TableAssignment G e k),
      GraphProblem P (.inr o) → Ordinary P (.inr o) x X →
      (∀ z Z, Ordinary P (.inr o) z Z → P.cost X ≤ P.cost Z) →
      (∃ y Y, Labelled P (.inr o) y Y) →
      ∃ y Y, Labelled P (.inr o) y Y ∧
        (∀ z Z, Labelled P (.inr o) z Z → P.cost Y ≤ P.cost Z) ∧
        ∀ i j, |(y i - x i) - (y j - x j)| ≤ (Fintype.card G : ℤ) - 1

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
