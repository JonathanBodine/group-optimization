import GeneralDeltaChallenges.GridFilter

/-! # Independent components at the endpoints of many pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Coordinates outside Y in its span, with independent images on
each endpoint after quotienting out all the other summands. -/
structure PairColumns (U : Space E) (Y C D L : Set E) : Prop where
  off : Disjoint Y L
  span : L ⊆ hull U Y
  first : rk (center U (Y \ C)) L = L.ncard
  last : rk (center U (Y \ D)) L = L.ncard

def MakeLink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (C D : Set E) (k : ℕ),
    Direct U P → (C,D) ∈ tests P → PairTest U (⋃₀ P) C D k →
    ∃ J : Set E, Disjoint (⋃₀ P) J ∧ k ≤ nullity (center U (⋃₀ P)) J ∧
      rk (center U ((⋃₀ P) \ C)) J = J.ncard ∧ rk (center U ((⋃₀ P) \ D)) J = J.ncard

def ChooseColumns : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (Y C D J : Set E) (c : ℕ),
    Disjoint Y J → c ≤ nullity (center U Y) J →
    rk (center U (Y \ C)) J = J.ncard → rk (center U (Y \ D)) J = J.ncard →
    ∃ B ⊆ J, ∃ L ⊆ J, overlap U B Y = 0 ∧ L.ncard = c ∧
      PairColumns (center U B) Y C D L

def KeepColumns : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (B : Set E),
    Direct U P → overlap U B (⋃₀ P) = 0 →
    Direct (center U B) P ∧ ∀ C D L : Set E,
      PairColumns U (⋃₀ P) C D L → PairColumns (center U B) (⋃₀ P) C D L

structure Assigned (U : Space E) (Y : Set E) (K : Set (Set E × Set E))
    (L : Set E × Set E → Set E) (c : ℕ) : Prop where
  cols : ∀ q ∈ K, PairColumns U Y q.1 q.2 (L q)
  size : ∀ q ∈ K, (L q).ncard = c
  apart : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint (L p) (L q)

def AssignPairs : Prop :=
  ∀ n c p s : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
      (D : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
      D.ncard ≤ s → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 h) →
      ∃ B L, overlap U B (⋃₀ P) = 0 ∧ Assigned (center U B) (⋃₀ P) K L c ∧
        ∀ q ∈ K, Disjoint (L q) D

def AllPairs : Prop :=
  ∀ n c m : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space E) (L : Set E × Set E → Set E), OmitBoth n V ∧ Direct V P ∧ Assigned V (⋃₀ P) (tests P) L c

end GroupOptimization.GeneralDeltaIP.Grid
