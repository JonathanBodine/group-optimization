import GeneralDeltaChallenges.StableValue

/-! # Diminishing marginal drops for the profit remaining after pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V : Type}

structure Market (V : Type) where
  C : Finset V → Prop
  F : Finset V → Prop
  g : V → ℤ

namespace Market

variable [DecidableEq V] (M : Market V)

def gain (D : Finset V) := ∑ i ∈ D, M.g i

def net (p : V → ℤ) (D : Finset V) := M.gain D - ∑ i ∈ D, p i

structure Rules (b : ℕ) (W : ℤ) : Prop where
  empty : M.C ∅
  cup : ∀ {U V}, M.C U → M.C V → M.C (U ∪ V)
  cap : ∀ {U V}, M.C U → M.C V → M.C (U ∩ V)
  real : ∀ {D}, M.F D → M.C D
  bound : ∀ {U}, M.C U → M.gain U ≤ W
  hit : ∀ {D}, M.F D → ∃ H : Finset V, H.card ≤ b ∧
    ∀ U ⊆ D, M.C U → Disjoint U H → M.gain U ≤ 0

def pins (K : ℕ) := ∃ P : Finset V, P.card ≤ K ∧ ∀ D, M.F D → Disjoint D P → M.gain D ≤ 0

def gap (W : ℤ) (K : ℕ) :=
  ∃ (P : Finset V) (p : V → ℤ) (U : Finset V),
    P.card ≤ K ∧ (∀ i, i ∉ P → p i = 0) ∧ (∀ i, |p i| ≤ 2*W) ∧
    M.C U ∧ ∀ D, M.F D → 3 * M.net p D < M.net p U

variable [Fintype V]

def left (P : Finset V) : ℤ :=
  (insert 0 ((univ.filter fun U ↦ M.C U ∧ Disjoint U P).image M.gain)).max'
    (insert_nonempty _ _)

def Best (K : ℕ) (P : Finset V) :=
  P.card ≤ K ∧ ∀ Q : Finset V, Q.card ≤ K → M.left P ≤ M.left Q

def Minimal (K : ℕ) (P : Finset V) :=
  M.Best K P ∧ ∀ Q : Finset V, M.Best K Q → P.card ≤ Q.card

end Market

def MarginalDrops : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (M : Market V) {b K : ℕ} {W : ℤ}, M.Rules b W →
    ∀ P, M.Minimal K P → ∃ d : V → ℤ,
      (∀ i ∈ P, 0 < d i ∧ d i ≤ W) ∧
      (∀ U, M.C U → M.gain U ≤ M.left P + ∑ i ∈ U ∩ P, d i) ∧
      ∃ U, M.C U ∧ P ⊆ U ∧ M.gain U = M.left P + ∑ i ∈ P, d i

def PinOrGap : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ K : ℕ,
    ∀ {V : Type} [DecidableEq V] [Fintype V] (M : Market V) (W : ℤ), M.Rules b W →
      M.pins K ∨ M.gap W K

end GroupOptimization.GeneralDeltaIP.Stable
