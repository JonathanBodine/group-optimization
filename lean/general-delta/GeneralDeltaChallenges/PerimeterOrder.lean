import GeneralDeltaChallenges.PerimeterSchedule

/-! # Choosing separated pairs in longitudinal order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

def Ordered : Prop :=
  ∀ {V : Type} [Fintype V] (t : V → ℕ) (N n : ℕ) (S : Set V), 2*n ≤ S.ncard →
    (∀ v ∈ S, 12 ≤ t v ∧ t v + 12 ≤ N) →
    (∀ v ∈ S, ∀ w ∈ S, v ≠ w → Gap (t v) (t w) 12) →
      ∃ x : PairIndex (Fin n) → V, Injective x ∧ Set.range x ⊆ S ∧ Schedule N (t ∘ x)

def WellSeparated : Prop :=
  ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u → Spaced u 12

end GroupOptimization.GeneralDeltaIP.Perimeter
