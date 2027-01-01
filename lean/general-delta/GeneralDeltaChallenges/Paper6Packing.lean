import GeneralDeltaChallenges.Paper6Stable
import GeneralDeltaChallenges.PeelFlow

/-! # Lemma 6.6(1), sparse fractional edge and odd-cycle packing

A cycle is recorded as a path in the parity double cover, from one
copy of a vertex to the other. Each arc reverses parity, so the length
is odd. The path is inclusion-minimal and the arc tails project to
distinct vertices, so projection closes a simple cycle. A single arc
represents a single edge instead. Zero-weight catalogue positions do
not belong to the packing. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {V : Type} {n m : ℕ}

abbrev Arcs (V : Type) := Finset (Node V × Node V)

structure Item (V : Type) where
  cycle : Bool
  path : Arcs V

namespace Item

variable [Fintype V] (I : Item V)

/-- Count the tails of a closed tour, both endpoints of an edge. -/
def visits (v : V) := ∃ e ∈ I.path, e.1.1 = v ∨ (I.cycle = false ∧ e.2.1 = v)

def valid (G : Stable.Graph V) : Prop :=
  (∀ e ∈ I.path, arc G univ e.1 e.2) ∧
    if I.cycle then
      (∃ v b, Thin I.path (v,b) (v,!b)) ∧
      ∀ e ∈ I.path, ∀ f ∈ I.path, e.1.1 = f.1.1 → e = f
    else ∃ e, I.path = {e}

def encode (L : Stable.Numbering V) : Value := .pair (.bit I.cycle) (L.node.edges I.path)

end Item

def output (T : Fin m → Item (Fin n)) (x : IP.Fractions m) : Value :=
  .pair (.vec m fun j ↦ (T j).encode (Stable.Numbering.fin n)) (.fractions x)

structure Certificate (G : Stable.Graph (Fin n)) (w : Fin n → ℤ) (k : ℕ)
    (T : Fin m → Item (Fin n)) (x : Fin m → ℚ) : Prop where
  nonneg : 0 ≤ x
  valid : ∀ j, x j ≠ 0 → (T j).valid G
  support : (univ.filter fun j ↦ x j ≠ 0).card ≤ n
  saturation : ∀ v, ∑ j, (if (T j).visits v then x j else 0) = w v
  loss : ∀ Y, Stable.Optimum G univ w Y →
    ((∑ v, w v : ℤ) - 2 * ∑ v ∈ Y, w v : ℚ) ≤
      16 * k * ∑ j, if (T j).cycle then x j else 0

/-- No strict positivity or explicit input masses are needed. -/
def SparseCertificate : Prop :=
  ∀ k : ℕ, ∃ (q : ICode) (u e : ℕ),
    ∀ {n : ℕ} (G : Stable.Graph (Fin n)) (w : Fin n → ℤ),
      (∀ v, ¬ G.adj v v) → Stable.Pack G univ k → Supported G univ w →
      Runs q u e n (Stable.input G univ w) fun out ↦
        ∃ (m : ℕ) (T : Fin m → Item (Fin n)) (x : IP.Fractions m),
          out = output T x ∧ Certificate G w k T x.val

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

def WeightedAndLists : Prop := StrongStable ∧ OddPacking.SparseCertificate ∧ StableLists

end GroupOptimization.GeneralDeltaIP.Paper.S6
