import GeneralDeltaChallenges.Paper6Solver
import GeneralDeltaChallenges.AstraCharges

/-! # Theorem 16.2. Signed balances and explicit tables, allowing empty menus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Balance

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset FlowPrivate Terminals Flow.Tables

structure Input where
  n : ℕ
  s : ℕ
  L : Labelling.{0} 0
  A : Fin s → Path n
  T : Fin s → Menu L.G
  d : Fin n → ℤ

namespace Input

variable (J : Input)

def size := J.n + J.s + J.L.m + ∑ i, (J.T i).size

def input : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair J.L.input (.pair (paths J.A) (.pair (menus J.T J.L.e) (.integerVector J.d))))

def live := ∀ j, 0 < (J.T j).size

def task (h : J.live) : Paper.S6.Balance.Task := ⟨J.n,J.s,J.L,J.A,J.T,J.d,h⟩

def reply (v : Value) :=
  (v = noResult ∧ ¬Nonempty (Pick J.T)) ∨
    ∃ (yes : Prop) (x : Pick J.T), v = output J.T yes x ∧ answer J.A J.T J.d J.L.r yes x

/-- With an empty table one may reject regardless of the promises. -/
def suitable (p g : ℕ) := ∀ h : J.live,
  J.L.m ≤ g ∧ (∀ j, Exchange (J.T j)) ∧
  (∀ j k l v a b, J.A j k = some (v,a) → J.A j l = some (v,b) → k = l) ∧
  (∀ j k, J.A j k = none → ∀ i, (J.T j).q i k = 0) ∧
  (J.task h).localPack p

end Input

def Balances : Prop :=
  ∀ p g : ℕ, ∃ (q : ICode) (u e : ℕ), ∀ J : Input, J.suitable p g →
    Runs q u e J.size J.input J.reply

end GroupOptimization.GeneralDeltaIP.Astra.Balance
