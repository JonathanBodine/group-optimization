import GeneralDeltaChallenges.LocalTransversal
import GeneralDeltaChallenges.TransferTables
import GeneralDeltaChallenges.HeightSeparation

/-!
# Cut systems with local labels

Local choices depend on at most three bits. A scope is active on a cut
when it sees both bits. Linear terms can be represented by singleton
scopes and are therefore never active. The test permits repeated cuts
with disjoint active scopes.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset GroupOptimization.Positive

variable {I G V : Type} [AddCommGroup G] [Fintype I] [Fintype V] [DecidableEq V]

def Changes (S X : Finset V) : Prop := ∃ x ∈ S, ∃ y ∈ S, x ∈ X ∧ y ∉ X

structure CutSystem (I V G : Type) [AddCommGroup G] [Fintype V] [DecidableEq V] where
  L : Finset (Finset V)
  ring : RingFamily L
  empty : ∅ ∈ L
  full : univ ∈ L
  scope : I → Finset V
  size : ∀ i, (scope i).card ≤ 3
  A : I → Finset V → Finset (Tag G)
  offers : ∀ i, ∀ X ∈ L, (A i X).Nonempty
  depends : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, X ∩ scope i = Y ∩ scope i → A i X = A i Y
  uncross : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, ∀ a ∈ A i X, ∀ b ∈ A i Y,
    ∃ c ∈ A i (X ∩ Y), ∃ d ∈ A i (X ∪ Y), c + d = a + b

namespace CutSystem

variable (D : CutSystem I V G)

def Admits (X : Finset V) (a : I → Tag G) : Prop := ∀ i, a i ∈ D.A i X

def Effective (X : Finset V) : Prop := ∃ a, D.Admits X a ∧ (∑ i, (a i).2) ≠ 0

def Apart (X Y : Finset V) : Prop :=
  ∀ i, Changes (D.scope i) X → ¬ Changes (D.scope i) Y

def Test (q : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ q → ∀ X : Fin m → Finset V, ∀ a : Fin m → I → Tag G,
    (∀ j, X j ∈ D.L) → (∀ j, D.Admits (X j) (a j)) →
    Pairwise (fun j k ↦ D.Apart (X j) (X k)) →
    (∑ j, ∑ i, (a j i).1) = 0 → (∑ j, ∑ i, (a j i).2) = 0

def Local {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ) (L : ℕ) : Prop :=
  ∀ i, ∀ x ∈ D.scope i, ∀ y ∈ D.scope i, cutDistance S w x y ≤ (L : ℝ)

end CutSystem

def CutPacking : Prop :=
  ∀ q L : ℕ, ∃ b : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ D : CutSystem I V G, D.Test q →
    ∀ {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ),
      (∀ h, S h ∈ D.L) → (∀ h, D.Effective (S h)) → (∀ h, 0 ≤ w h) →
      D.Local S w L → (∑ h, w h) ≤ (b : ℝ)

def CographicReduction : Prop := CutPacking → CographicTables

end GroupOptimization.GeneralDeltaIP.Packing
