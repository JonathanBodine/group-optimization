import GeneralDeltaChallenges.ForestLocal

/-! # Splitting the graph at the last trial -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

def onDomain (a z : E → V) (A : Fin 4 → Finset V) (e : E) (i : View) :=
  e ∈ domain (star a z) (A i.castSucc)

def Separate (Y : V → Set E) (S : Finset V) (P : Set E) :=
  ∀ t ∉ S, Y t ⊆ P ∨ Y t ⊆ Pᶜ

structure Sector (a z : E → V) (A : Fin 4 → Finset V)
    (T : Tree V) (P : Set E) : Prop where
  valid : Valid T
  root : ∃ o, T.P o = ∅
  links : ∀ e ∈ P, a e ≠ z e
  liveOn : ∀ e ∈ P, ∀ t, t = a e ∨ t = z e → (t ∈ live T ↔ t ∉ removed A)
  steps : ∀ t ∈ live T, ∃ e ∈ P, adjacent a z e t (T.up t) ∧ ∀ i, onDomain a z A e i
  seen : ∀ e ∈ P, many (onDomain a z A e)
  full : ∀ e ∈ P, a e ∈ live T → z e ∈ live T → ∀ i, onDomain a z A e i
  split : Separate (star a z) (removed A) P
  rest : Pᶜ ⊆ domain (star a z) (A 3)

def Partition : Prop :=
  ∀ {V E : Type} [Fintype V] [Nonempty V] (a z : E → V)
    (A : Fin 4 → Finset V), (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
    ∃ (T : Tree V) (P : Set E), Sector a z A T P

def ThinCut : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {D k : ℕ}
    (a z : E → V) (L : Submodule ℚ (E → ℚ)), rho L ≤ D →
    distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∀ (S : Finset V) (P : Set E), Separate (star a z) S P →
      cutOrder L P ≤ 2*S.card + 3*(k + Nat.log 2 D)

def Patch : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (a z : E → V)
    (S : Finset V) (P : Set E) (X : V → P → ℚ) (Y : V → ↥(Pᶜ) → ℚ),
    Separate (star a z) S P →
    Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S X →
    Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S Y →
    ∃ M, Marked a z S M ∧ generated M = cutSum P (generated X) (generated Y)

end GroupOptimization.GeneralDeltaIP.ForestLift
