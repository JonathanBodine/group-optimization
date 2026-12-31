import GeneralDeltaChallenges.DisplayOrder
import GroupOptimization.Minimization.Programs
import GeneralDeltaChallenges.DisplayScore
import GeneralDeltaChallenges.ReachCode

/-! # Recovering the two shores of each tree edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def arcs (T : Rooted b k) (j : Fin k) : Finset (Fin b × Fin b) :=
  univ.filter fun e ↦ ∃ l, l ≠ j ∧
    ((T.parent l = e.1 ∧ T.child l = e.2) ∨ (T.child l = e.1 ∧ T.parent l = e.2))

def ReachBranch : Prop :=
  ∀ {b k : ℕ} (T : Rooted b k) (j : Fin k) (u : Fin b),
    u ∈ T.branch j ↔ CanReach (arcs T j) (T.child j) u

def BranchCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ} {S : ∀ i, SignedTree (n i) (b i) (k i)}
    {home : ∀ i, Fin (n i) → Fin (b i)} {j : ∀ i, Fin (k i)},
    (∀ i, Owns (S i) (home i)) →
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ (S i).encode) →
    SP E (fun i ↦ .idx (j i).val) →
    SP E (fun i ↦ .mask (branch (S i) (home i) (j i)))

end GroupOptimization.GeneralDeltaIP.DisplayTree
