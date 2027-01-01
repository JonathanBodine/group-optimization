import GeneralDeltaChallenges.Paper6Signed
import GeneralDeltaChallenges.PortMultiple

/-! # Theorem 6.3(3), the signed minor formula

A site subset is unbalanced when no assignment of signs balances all
its internal links. This includes a pair of vertices joined by opposite
links. Taking disjoint unbalanced vertex sets is the signed-graph
form of vertex-disjoint negative-cycle packing. A component is marked
precisely when one of its sites has a signed unit reading. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Gain.Reading Stable.Clause
open scoped Classical

variable {t m c : ℕ} (A : Mat ℤ m t)

def Closed (S : Finset (Fin t)) : Prop :=
  ∀ i j, (physical A).ban i j → (i.1 ∈ S ↔ j.1 ∈ S)

def Marked (S : Finset (Fin t)) : Prop := ∃ e, ∃ i : Literal (Fin t), i.1 ∈ S ∧ A e = unit i

structure Components (B : Fin c → Finset (Fin t)) : Prop where
  unique : ∀ j, ∃! i, j ∈ B i
  live : ∀ i, (B i).Nonempty
  closed : ∀ i, Closed A (B i)
  connected : ∀ i S, Closed A S → ∀ j ∈ B i, ∀ k ∈ B i, j ∈ S ↔ k ∈ S

def PackIn {r : ℕ} (S : Finset (Fin t)) (P : Fin r → Finset (Fin t)) : Prop :=
  Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
  ∀ i, P i ⊆ S ∧ ¬ Balanced (physical A) (P i)

def Maximum (S : Finset (Fin t)) (p : ℕ) : Prop :=
  (∃ P : Fin p → Finset (Fin t), PackIn A S P) ∧
  ∀ {r : ℕ} (P : Fin r → Finset (Fin t)), PackIn A S P → r ≤ p

def eta (S : Finset (Fin t)) (p : ℕ) : ℕ := if 0 < p ∧ ¬ Marked A S then 1 else 0

def powers (s : ℕ) : Set ℕ := {d | ∃ j ≤ s, 2^j = d}

def loss : ℕ := t - (A.map (Int.castRingHom (ZMod 2))).rank

def RawSpectrum : Prop :=
  ∀ {m t p : ℕ} (A : Mat ℤ m t), (∀ e, Simple (A e)) →
    LinearIndependent ℚ (overQ A).col → Maximum A univ p →
    {d | d ≠ 0 ∧ ∃ J, Cap.magnitude Aᵀ J = d} =
      {d | ∃ j, loss A ≤ j ∧ j ≤ p ∧ 2^j = d} ∧
    Cap.content Aᵀ = 2^(loss A) ∧
    Cap.spectrum (Cap.rowSpace Aᵀ) = powers (p - loss A)

def ComponentSpectrum : Prop :=
  ∀ {m t c : ℕ} (A : Mat ℤ m t), (∀ e, Simple (A e)) →
    LinearIndependent ℚ (overQ A).col →
    ∀ (B : Fin c → Finset (Fin t)) (p : Fin c → ℕ),
      Components A B → (∀ i, Maximum A (B i) (p i)) →
      Cap.spectrum (Cap.rowSpace Aᵀ) = powers (∑ i, (p i - eta A (B i) (p i)))

/-- The formula applies separately to each output catalogue obtained on an
input component. All physical columns stay on the expanded side. -/
def OutputSpectrum : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type}
    [∀ i, Fintype (E i)] {r : I → ℕ} {m t c : ℕ} (P : PortMinor.Parts E r t)
    (C : Matrix (Fin t) Y ℚ), (∀ i, (P i).Good) →
    LinearIndependent ℚ (PortMinor.compact P C).row →
    ∀ (A : Mat ℤ m t) (e : Fin m ≃ ((I × Fin 3) ⊕ Y)),
      (PortMinor.compact P C).submatrix id e = (overQ A)ᵀ → (∀ j, Simple (A j)) →
    ∀ (B : Fin c → Finset (Fin t)) (p : Fin c → ℕ),
      Components A B → (∀ i, Maximum A (B i) (p i)) →
      Cap.spectrum (Display.space (PortMinor.expanded P C)) =
        powers (∑ i, (p i - eta A (B i) (p i)))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
