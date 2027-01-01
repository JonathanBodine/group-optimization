import GeneralDeltaChallenges.AstraDiskUnique
import GeneralDeltaChallenges.ExchangeLine

/-! # Claim D.40 and Lemma D.41. Exchanges and simultaneous indexing. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Timed Console

/-- On every interval there is an enclosing finite segment where no
choice of two input and two output sites in the interval permits the
required exchange. Thus there is no exchange working on all segments.
We allow any finite set of extra rows, even if unused. -/
def NoExchange : Prop :=
  ∀ {R C S T E : Type} [Fintype S] [Fintype T] [Fintype E] (A : Data R C S T),
    admissible A → ∀ p q, Cross.line A p q → ∀ (e : E → R) (x y : ℤ), x ≤ y →
      ∃ (d : ℤ) (n : ℕ) (l r : Fin (n+1)), Exchange.positions d l = x ∧
        Exchange.positions d r = y ∧
        ∀ i j u v, occupied l r i j → occupied l r u v →
          let W := Exchange.portion A p e d n
          ¬ moves W (start W (Exchange.columns q d n)) (exchanged l r i j u v)

/-- Rows labelled a have index 2a. Columns labelled b have index 2b+1.
The incidence rule includes pairs on the same path, so the new
indexing is consecutive there as well. -/
def LineClasses : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T), admissible A →
    ∀ (k : ℕ) (p : Fin k → ℤ → R) (q : Fin k → ℤ → C),
      (∀ i, Cross.line A (p i) (q i)) →
      Pairwise (fun i j ↦ Disjoint (Set.range (p i)) (Set.range (p j))) →
      Pairwise (fun i j ↦ Disjoint (Set.range (q i)) (Set.range (q j))) →
      ∃ (cls : Fin k → Fin k) (u v : Fin k → Equiv.Perm ℤ),
        ∀ i j a b, A.jump (p i (u i a)) (q j (v j b)) = 1 ↔
          cls i = cls j ∧ (a = b ∨ a = b + 1)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
