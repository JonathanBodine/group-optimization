import GeneralDeltaChallenges.SignedExtension
import GeneralDeltaChallenges.Displays
import GroupOptimization.Assembly.Branch

/-!
# Packing at one node of the signed decomposition

For each incident edge the wing consists of the nodes on the other
side from the current node. A support is visible at a node when it
is not contained in any one of those wings.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix GroupConstrainedIP Gain Assembly

variable {N h b k n e : ℕ} (S : SignedTree N b k)

def Owns (home : Fin N → Fin b) : Prop :=
  ∀ i u, (S.pos u i).isSome ↔ home i = u

def wing (u : Fin b) (j : Fin k) : Finset (Fin b) :=
  if S.tree.child j = u then (S.tree.branch j)ᶜ else S.tree.branch j

def below (home : Fin N → Fin b) (u : Fin b) : Finset (Fin N) :=
  univ.filter fun i ↦ home i ∈ S.tree.down u

def regions (home : Fin N → Fin b) : Finset (Finset (Fin N)) :=
  univ.image (below S home)

def Visible (home : Fin N → Fin b) (u : Fin b) (A : Finset (Fin N)) : Prop :=
  A.Nonempty ∧ ∀ j, S.incident u j → ∃ i ∈ A, home i ∉ wing S u j

def AtBag (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (ρ : Coordinates N k ≃ Fin n) (home : Fin N → Fin b)
    (F : Finset (Fin N)) (u : Fin b) (y : Fin n → ℝ) : Prop :=
  realMatrix E *ᵥ y = 0 ∧ Visible S home u (active (ρ ∘ Sum.inl) y) ∧
    ∃ x, PositiveCircuit T F x ∧ y ∘ (ρ ∘ Sum.inl) = realGain x

def BagDisplays : Prop :=
  ∀ {N h b k n e K : ℕ} (S : SignedTree N b k) (T : Matrix (Fin h) (Fin N) ℤ)
    (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
    (J : Finset (Coordinates N k)) (home : Fin N → Fin b) (F : Finset (Fin N)),
    T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row → PackLimit T F K →
    SignedModel T S → TreeExtension T S E ρ J → Owns S home →
    ∀ u : Fin b, LocalDisplay K (AtBag S T E ρ home F u)

def BagReduction : Prop := BagDisplays → RegionDisplays

end GroupOptimization.GeneralDeltaIP.Packing
