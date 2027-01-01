import GeneralDeltaChallenges.AstraWalksWitnesses

/-! # Tracks, offending contacts and compatibility -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


abbrev Tracks := Finset (Finset ℕ)

structure Layout (n : ℕ) (L : Tracks) : Prop where
  ok : ∀ X ∈ L, X.Nonempty ∧ X ⊆ range n ∧ Interval X
  sep : ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → Disjoint X Y
  cover : ∀ i < n, ∃ X ∈ L, i ∈ X

def Refines (M L : Tracks) := ∀ X ∈ M, ∃ Y ∈ L, X ⊆ Y

def spanAt (i j : ℕ) := Icc (min i j) (max i j)

namespace Tour

variable {S : Finset I} (T : Tour f S)

def Simple (L : Tracks) := ∀ X ∈ L, Set.InjOn (fun i ↦ (T.x i).1) (X : Set ℕ)

def Contact (i j : ℕ) := (T.x i).1 = (T.x j).1

def Offending (i j k l : ℕ) := i < j ∧ k ≠ l ∧ T.Contact i k ∧ T.Contact j l ∧
  ¬ (T.x i = T.x k ∧ T.x j = T.x l ∧ k < l ∨
    T.x i = mate (T.x k) ∧ T.x j = mate (T.x l) ∧ l < k)

def Compatible (X Y : Finset ℕ) (r s : Bool) :=
  (∀ i ∈ X, ∀ k ∈ Y, T.Contact i k → orient r (T.x i) = orient s (T.x k)) ∧
  ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ Y, ∀ l ∈ Y, T.Contact i k → T.Contact j l →
    (prior r i j ↔ prior s k l)

structure Orderly (L : Tracks) : Prop where
  layout : Layout S.card L
  simple : T.Simple L
  good : ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ Y, ∀ l ∈ Y,
    ¬ T.Offending i j k l
  align : ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → ∀ r, ∃ s, T.Compatible X Y r s

def cutBound (k b : ℕ) := k + 16*b*Nat.choose k 2

def initialBound (a q : ℕ) := cutBound (2*witnessBudget a q + 1) (witnessBudget a q)

def OffendingWitness : Prop :=
  ∀ {V I : Type} {f : I → Dart V} {S : Finset I} (T : Tour f S) (i j k l : ℕ),
    j < S.card → k < S.card → l < S.card → Disjoint (Icc i j) (spanAt k l) →
    T.Offending i j k l → T.Witness (Icc i j ∪ spanAt k l)

def OrderedTracks : Prop :=
  ∀ {V I : Type} {f : I → Dart V} {S : Finset I} (T : Tour f S) (a q : ℕ),
  FewWords f a → FewCycles f q →
    (∃ L, T.Orderly L ∧ L.card ≤ initialBound a q) ∧
    (∀ L, Layout S.card L → T.Simple L →
      ∃ M, Refines M L ∧ T.Orderly M ∧ M.card ≤ cutBound L.card (witnessBudget a q)) ∧
    (∀ L M, T.Orderly L → Layout S.card M → Refines M L → T.Orderly M)

def OrderlyContacts := OffendingWitness ∧ OrderedTracks

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
