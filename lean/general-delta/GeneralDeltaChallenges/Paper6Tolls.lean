import GeneralDeltaChallenges.FlowToll
import Challenges.GroupConstrainedIP.Lemmas.PackingData

/-! # Lemma 6.8(2), vertex tolls or a robust light subgraph

The constants P and F depend only on the fixed parameters. A negative
reply includes the certificate itself, a fractional packing of cheap
nonzero-gain cycles of vertex load at most one. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tolls

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP NetworkOpt IP
open scoped Classical

structure Job (h : ℕ) where
  n : ℕ
  e : ℕ
  k : ℕ
  G : Type
  [add : AddCommGroup G]
  g : Fin k ≃ G
  D : PricedGraph G n e
  a : Fractions 1
  small : k ≤ h
  nonneg : 0 ≤ D.price.val
  pos : 0 < a.val 0

attribute [instance] Job.add

namespace Job

variable {h : ℕ} (i : Job h)

def size := i.n + i.e + i.k

def src : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.pricedGraph i.g i.D) (.fractions i.a))

def Robust (F c : ℕ) : Prop :=
  ∃ S : Finset (Fin i.e), (∑ j ∈ S, i.D.price.val j) ≤ F * i.a.val 0 ∧
    ∀ X : Finset (Fin i.n), X.card ≤ c →
      ∃ C : SimpleCycle i.D.D,
        C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

def reply (P F c : ℕ) (out : Value) :=
  (∃ y : Fractions i.n, out = .pair (.bit true) (.fractions y) ∧
    Charges i.D (i.a.val 0) ⊥ (4*P) y.val) ∨
  ∃ U : CycleList i.D.D, out = .pair (.bit false) (cyclesInput U) ∧
    Light i.D ⊥ (i.a.val 0) P U ∧ i.Robust F c

end Job

def VertexTolls : Prop :=
  ∀ h c : ℕ, 2 ≤ h → 1 ≤ c → ∃ P F : ℕ, 0 < P ∧ 0 < F ∧
    ∃ (q : ICode) (d b : ℕ), ∀ i : Job h, Runs q d b i.size i.src (i.reply P F c)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tolls
