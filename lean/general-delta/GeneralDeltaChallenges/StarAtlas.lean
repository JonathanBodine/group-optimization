import GeneralDeltaChallenges.StarLists

/-! # Local signed matrices on common vertex and edge labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F : Type} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {D k c h r : ℕ} {S : Set E} {Y : V → Set E} {T B : Finset V}

structure Atlas [Fintype E] (L : Submodule ℚ (E → ℚ)) (a z : E → V)
    (A : Fin h → Finset V) (M : Fin h → V → E → ℚ) (r : ℕ) : Prop where
  apart : Pairwise fun i j ↦ Disjoint (A i) (A j)
  small : ∀ i, (A i).card ≤ r
  total : (removed A).card ≤ h*r
  signs : ∀ i, Marked a z (removed A) (M i)
  inside : ∀ i, let Y := domain (star a z) (A i)
                project (generated (M i)) Y ≤ project L Y

def Local : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
    (a z : E → V) (L : Submodule ℚ (E → ℚ)),
    rho L ≤ D → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∀ h : ℕ, ∃ (A : Fin h → Finset V) (M : Fin h → V → E → ℚ),
      Atlas L a z A M (D * budget D k)

def Near : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
    (a z : E → V) (L : Submodule ℚ (E → ℚ)),
    rho L ≤ D → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∀ (S : Finset V) (M : V → E → ℚ), Marked a z S M →
    ∀ Y : Set E, project (generated M) Y ≤ project L Y →
      distance (project L Y) (project (generated M) Y) ≤ k + Nat.log 2 D + S.card

end GroupOptimization.GeneralDeltaIP.StarRepair
