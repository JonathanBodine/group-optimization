import GeneralDeltaChallenges.Paper6Short

/-! # Theorem 13.10 and Lemma N.2. Short walks, centers and potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders

variable {n e : ℕ} {G : Type} [AddCommGroup G]

def Routes (D : GainMultidigraph (Fin n) (Fin e) G) (w : Fin e → ℚ)
    (c x : Fin n) (φ : Fin n → G) : Prop :=
  ∃ p q : Walk D, p.start = c ∧ p.finish = x ∧ q.start = x ∧ q.finish = c ∧
    (p.arcs.map w).sum ≤ 1/4 ∧ (q.arcs.map w).sum ≤ 1/4 ∧ p.gain = φ x

/-- Every choice of sufficiently short forward walks works, including shortest walks. -/
def CenterPotential : Prop :=
  ∀ {n e : ℕ} {G : Type} [AddCommGroup G] (D : GainMultidigraph (Fin n) (Fin e) G)
    (w : Fin e → ℚ) (Q : Finset (Fin n)) (c : Fin n) (φ : Fin n → G),
    0 ≤ w → CycleBound D w → (∀ x ∈ Q, Routes D w c x φ) →
    ∀ j, D.tail j ∈ Q → D.head j ∈ Q → w j < 1/2 →
      D.gain j = φ (D.head j) - φ (D.tail j)

structure Schedule where
  n : ℕ
  e : ℕ
  u : Fin e → Fin n
  v : Fin e → Fin n
  L : Labelling.{0} e
  w : Fin e → ℚ
  h : 0 ≤ w

namespace Schedule

variable (i : Schedule)

def size := i.n + i.e + i.L.m

def src : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx i.n) (.pair (.vec i.e fun j ↦ .idx (i.u j).val)
    (.pair (.vec i.e fun j ↦ .idx (i.v j).val) (.pair i.L.input (.rats i.w)))))

/-- For every strictly descending transition the witness c is read from the output
by the close-set inclusion test. The potential table has one row per possible center. -/
def reply (C : ℕ) (out : Value) : Prop :=
  let D := Flow.Tolls.network i.u i.v i.L
  ∃ P : Plan i.n i.L.G, out = P.input i.L.e ∧ P.Covers D i.w C (limit C) ∧
    ∀ A B, P.Edge A B → B ⊂ A ∧ ∃ c, A \ B ⊆ P.close c ∧
      (∀ x ∈ A \ B, Routes D i.w c x (P.tag c)) ∧
      (CycleBound D i.w → ∀ j, D.tail j ∈ A \ B → D.head j ∈ A \ B → i.w j < 1/4 →
        D.gain j = P.tag c (D.head j) - P.tag c (D.tail j))

end Schedule

def LabelledDiagrams : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ (q : ICode) (a b : ℕ),
    ∀ i : Schedule, Runs q a b i.size i.src (i.reply C)

end GroupOptimization.GeneralDeltaIP.AstraWalks
