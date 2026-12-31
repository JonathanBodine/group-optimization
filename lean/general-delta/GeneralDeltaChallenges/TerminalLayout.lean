import GeneralDeltaChallenges.Terminals

/-! # The exports and all terminal pairs on a physical block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open Circuits
variable {n t q f : ℕ}

def unopposed (B : Fin n → Trio t) (V : Finset (Fin t)) :=
  ∃ η, Signs η ∧ ∀ i, ∀ v ∈ V, ∀ w ∈ V, v ∈ active (B i) → w ∈ active (B i) →
    η v * orientation (B i) v = η w * orientation (B i) w

def bounded (B : Fin n → Trio t) (q : ℕ) :=
  ∀ {m : ℕ} (V : Fin m → Finset (Fin t)), Pairwise (fun i j ↦ Disjoint (V i) (V j)) →
    (∀ i, ¬ unopposed B (V i)) → m ≤ q

def PairBound : Prop :=
  ∀ {n t q : ℕ} (A : Matrix (Fin (n*3)) (Fin t) ℤ),
    Stable.Clause.Packing (Gain.Reading.physical A) q → (∀ i, Legal (rows A i)) → bounded (rows A) q

def carried (z : Fin t → ℤ) (B : Trio t) :=
  PortMinor.permits (Set.range fun j i ↦ (B j i : ℚ)) (fun i ↦ (z i : ℚ))

def localRank (P : Matrix (Fin t) (Fin n) ℤ) (X : Finset (Fin n)) :=
  finrank ℚ (Submodule.span ℚ ((overQ P).col '' (↑X : Set (Fin n))))

def Layout (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t) :=
  M.IsTotallyUnimodular ∧ (∀ r, ∃ i, ∀ j ∉ S i, M r j = 0) ∧
  (∀ i, Legal (B i) ∧ localRank P (S i) ≤ 2) ∧
  ∀ i z, Circuit (null M) z → (∀ j ∉ S i, z j = 0) → carried (P *ᵥ z) (B i)

def LayoutOf : Prop :=
  ∀ {n f t : ℕ} (S : Shore.Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
    (e : Fin n ≃ Cells S) (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ),
    Partition S → (∀ i, (D i).Valid) → ⇑e.symm = Shore.physical S →
    panelMatches D (Shore.ports n) e F → (∀ j, Simple (A j)) →
    allowed ℚ D (Replication.copies (Actual.readings ℚ A) (Shore.ports n).symm) →
    Layout S F.M (F.back A) (rows A)

end GroupOptimization.GeneralDeltaIP.Terminals
