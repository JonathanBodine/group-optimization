import GeneralDeltaChallenges.TrackLists

/-! # A position and a switch on each row list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

structure Plan (A : Chart R C S T) (K : Type) (n : ℕ) where
  place : R → K
  pos : R → Fin (n+1)
  gap : K → C → Fin (n+1)
  base : K → C → ZMod 2
  distinct : ∀ i j, place i = place j → pos i = pos j → i = j
  read : ∀ a i j, place i = a → (A.entry i j = base a j ↔ pos i < gap a j)

def contacts (L : Plan A K n) (a : K) (j : C) :=
  (∃ i, L.place i = a ∧ L.pos i < L.gap a j) ∧
  ∃ i, L.place i = a ∧ L.gap a j ≤ L.pos i

def tight (L : Plan A K n) :=
  ∀ a j, contacts L a j → ∃ i, L.place i = a ∧ (L.pos i).val + 1 = (L.gap a j).val

def CutAt : Prop :=
  ∀ {R : Type} [Fintype R] (D : Set R) (f : R → ℕ) (b : R → ZMod 2) (u : ZMod 2)
    (n : ℕ), (∀ i, f i < n) →
    (∀ i ∈ D, ∀ j ∈ D, f i ≤ f j → b i ≠ u → b j ≠ u) →
    ∃ g : Fin (n+1), (∀ i ∈ D, b i = u ↔ f i < g.val) ∧
      ((∃ i ∈ D, f i < g.val) → ∃ i ∈ D, f i + 1 = g.val)

def ReadPositions : Prop :=
  ∀ {R C S T K : Type} [Fintype R] (A : Chart R C S T) (c : R → K) (f : R → ℕ),
    curves A c f → ∃ n, ∃ L : Plan A K n, tight L ∧ L.place = c ∧ ∀ i, (L.pos i).val = f i

def ContactAxis : Prop :=
  ∀ {R C S T K I : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n) (a : K) (p : I → C),
    tight L → (∀ i, contacts L a (p i)) →
    Axis (transposeChart A) p (cell L.place a) (L.gap a ∘ p) (fun i ↦ L.base a (p i) + 1)

def shared (L : Plan A K n) (a b : K) := {j | contacts L a j ∧ contacts L b j}

def compatible (L : Plan A K n) :=
  ∀ a b, aligned (L.gap a) (L.gap b) (shared L a b)

def ContactCuts : Prop :=
  ∀ h : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype C] [Fintype S] [Fintype T]
    {A : Chart R C S T} {n : ℕ} (L : Plan A K n) (a b : K), valid A →
    Fintype.card S ≤ h → Fintype.card T ≤ h → tight L →
    ∃ H Y, H.ncard + Y.ncard ≤ r ∧
      Cuts (L.gap a ∘ (Subtype.val : shared L a b → C)) (L.gap b ∘ Subtype.val) H Y

end GroupOptimization.GeneralDeltaIP.Track
