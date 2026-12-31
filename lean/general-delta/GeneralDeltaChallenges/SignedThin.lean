import GeneralDeltaChallenges.SignedBranches

/-! # Separating the two edges on each matched pair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V : Type} {n : ℕ}

structure SimpleExtra (G : Net V) (B : Fin n × Bool → Set V) : Prop extends Model G B where
  unique : ∀ ⦃x y a b⦄, G.adj x y a → G.adj x y b → a = b
  room : ∀ i, (B i).Nontrivial
  extra : ∀ i, Joins G (B (i,false)) (B (i,true)) 1

def ThinExtra : Prop :=
  ∀ {V : Type} (G : Net V) (n : ℕ), Extra G (n+n) →
    ∃ (p : V → ZMod 2) (H : Net V) (B : Fin n × Bool → Set V),
      H.Sub (G.shift p) ∧ SimpleExtra H B

end GroupOptimization.GeneralDeltaIP.Signed
