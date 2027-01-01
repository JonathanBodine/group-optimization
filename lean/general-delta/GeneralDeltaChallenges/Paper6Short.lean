import GeneralDeltaChallenges.Paper6Order

/-! # Lemma 6.8(3), the scope of the potential inference

The diagram sees only lengths. Attach gains after selecting a piece.
Its quarter-radius certificate gives a single potential for all internal
arcs of length strictly below one half. The unrestricted version fails
even on a loopless two-vertex graph with gains modulo two.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open GainGraphs Finset

variable {n e : ℕ} {G : Type} [AddCommGroup G]
  (D : GainMultidigraph (Fin n) (Fin e) G) (w : Fin e → ℚ)

def forgetGains : GainMultidigraph (Fin n) (Fin e) PUnit.{1} :=
  ⟨D.toArcEndpoints, fun _ ↦ 0⟩

def CycleBound : Prop :=
  ∀ C : SimpleCycle D, C.gain ≠ 0 → 1 ≤ (C.arcs.map w).sum

def ConsistentOn (A : Finset (Fin n)) (useArc : Fin e → Prop) : Prop :=
  ∃ p : Fin n → G, ∀ j, D.tail j ∈ A → D.head j ∈ A → useArc j →
    D.gain j = p (D.head j) - p (D.tail j)

def ShortPotentials : Prop :=
  ∀ {n e : ℕ} {G : Type} [AddCommGroup G]
    (D : GainMultidigraph (Fin n) (Fin e) G) (w : Fin e → ℚ) (A : Finset (Fin n)),
    0 ≤ w → CycleBound D w → quarter (forgetGains D) w A →
      ConsistentOn D A (fun j ↦ w j < 1/2)

def UnrestrictedFails : Prop :=
  ∃ (D : GainMultidigraph (Fin 2) (Fin 3) (ZMod 2)) (w : Fin 3 → ℚ),
    (∀ j, D.tail j ≠ D.head j) ∧ 0 ≤ w ∧ CycleBound D w ∧
    quarter (forgetGains D) w univ ∧ ¬ConsistentOn D univ (fun _ ↦ True)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
