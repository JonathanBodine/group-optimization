import GeneralDeltaChallenges.FlowOrder
import Mathlib.Data.Nat.Log

/-! # Lemma 6.8(3), a shrinking-state DAG with the stated numerical crossing bound

The diagram is given by its states and the close sets determining its
arcs by the explicit predicate Plan.Edge. Each such arc emits the set
difference. All walks qualify, including the required simple paths and
cycles. The trivial group in the graph records no labels. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


def depth (C : ℕ) := 12 + Nat.clog 2 C
def limit (C : ℕ) := 20000*C^2*depth C

variable {n e : ℕ}

def labels (e : ℕ) : Labelling.{0} e :=
  ⟨1,PUnit,inferInstance,Equiv.ofUnique (Fin 1) PUnit,fun _ ↦ 0,0⟩

def input (u v : Fin e → Fin n) (w : Fin e → ℚ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.vec e fun j ↦ .idx (u j).val)
    (.pair (.vec e fun j ↦ .idx (v j).val) (.rats w))))

def quarter (D : GainMultidigraph (Fin n) (Fin e) PUnit) (w : Fin e → ℚ)
    (A : Finset (Fin n)) :=
  ∃ x ∈ A, ∀ y ∈ A, ∃ p q : Walk D,
    p.start = x ∧ p.finish = y ∧ q.start = y ∧ q.finish = x ∧
    (p.arcs.map w).sum ≤ 1/4 ∧ (q.arcs.map w).sum ≤ 1/4

def DAG (P : Plan n PUnit) (D : GainMultidigraph (Fin n) (Fin e) PUnit)
    (w : Fin e → ℚ) (C : ℕ) :=
  P.Covers D w C (limit C) ∧
    ∀ A B, P.Edge A B → B ⊂ A ∧ quarter D w (A \ B)

def Diagrams : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ (q : ICode) (a b : ℕ),
    ∀ {n e : ℕ} (u v : Fin e → Fin n) (w : Fin e → ℚ), 0 ≤ w →
      Runs q a b (n+e) (input u v w) fun out ↦ ∃ P : Plan n PUnit,
        out = P.input (labels e).e ∧ DAG P (Flow.Tolls.network u v (labels e)) w C

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
