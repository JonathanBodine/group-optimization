import GeneralDeltaChallenges.DifferenceBlocks
import GeneralDeltaChallenges.RowProfiles

/-! # Bounded-degree tests on a lattice with many positive sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]

/-- The primary test has a fixed, different value on positives passing the secondary test. -/
structure FixedOn (L : Finset (Finset V)) (F : Finset V → ℚ)
    (f : Finset V → K) (g : Finset V → G) (a : K) : Prop where
  diff : f ∅ ≠ a
  rule : ∀ X ∈ L, 0 < F X → g X = g ∅ → f X = a

def Escape (K G : Type) [AddCommGroup K] [AddCommGroup G] (d e : ℕ) : Prop :=
  ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ}
    {f : Finset V → K} {g : Finset V → G} {a : K},
    Reward L F → Degree d f → Degree e g → FixedOn L F f g a → ¬ Large L F n

def Supply (K G : Type) [AddCommGroup K] [AddCommGroup G] (d e m : ℕ) : Prop :=
  ∃ n C : ℕ, 0 < n ∧ ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
    {f : Finset V → K} {g : Finset V → G} {a : K},
    Reward L F → 0 < M → (∀ S ∈ L, F S ≤ M) →
    Degree d f → Degree e g → FixedOn L F f g a → Large L F n →
    ∃ (B : Finset V) (t : Fin m → Tile V (Fin d)), Stock L F f g B t (-(C:ℚ)*M)

def FirstBlock : Prop :=
  ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
    {d e : ℕ}, Escape K G d e → Supply K G (d+1) e 1

def MoreBlocks : Prop :=
  ∀ {K G : Type} [AddCommGroup K] [AddCommGroup G]
    {d e m : ℕ}, Supply K G d e 1 → Supply K G d e m → Supply K G d e (m+1)

def PositiveReturn (G : Type) [AddCommGroup G] (e : ℕ) : Prop :=
  ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {g : Finset V → G},
    Reward L F → Degree e g → Large L F n →
    ∃ X ∈ L, 0 < F X ∧ g X = g ∅

end GroupOptimization.GeneralDeltaIP.PolyHit
