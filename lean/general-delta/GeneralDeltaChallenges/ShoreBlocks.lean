import GeneralDeltaChallenges.PortBlockProgram
import GeneralDeltaChallenges.PortNumbered
import GeneralDeltaChallenges.DisplaySegment

/-! # Partitioning the labels into numbered private blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

abbrev Family (n : ℕ) := Fin n → Finset (Fin n)
abbrev Domain {n : ℕ} (S : Family n) (i : Fin n) := Fin (S i).card
abbrev Cells {n : ℕ} (S : Family n) := Labels (Domain S) Empty

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def Partition (S : Family n) : Prop := ∀ j, ∃! i, j ∈ S i

def label (S : Family n) (i : Fin n) : Domain S i → Fin n :=
  (S i).orderEmbOfFin rfl

def physical (S : Family n) : Cells S → Fin n :=
  Sum.elim (fun ij ↦ label S ij.1 ij.2) Empty.elim

def Columns : Prop :=
  ∀ {n : ℕ} (S : Family n), Partition S → Bijective (physical S)

def ports (n : ℕ) : Fin (n*3) ≃ Ports (Fin n) Empty :=
  finProdFinEquiv.symm.trans (Equiv.sumEmpty _ Empty).symm

def Fitted (L : Rational n) (S : Family n) : Prop :=
  ∀ i, PortChart.ready (segment L (S i) true) (segment L (S i) false)

def Correct (L : Rational n) (S : Family n) (D : Boards (Domain S) p) : Prop :=
  ∀ i, PortChart.realizes (D i) (segment L (S i) true) (segment L (S i) false)

/-- The relation allows independently chosen private extensions.
Every local functional annihilating the private words reads an edge. -/
structure View {V : Type} (L : Rational n) (W : Space n) (S : Family n)
    (R : (Fin n → Bin) → (V → Bin) → Prop) : Prop where
  covers : ∀ w, w ∈ W ↔ ∃ x, R w x
  extendsTo : ∀ x, ∃ w, R w x
  read : ∀ i (f : (Domain S i → Bin) →ₗ[Bin] Bin),
    (∀ u ∈ modTwo (segment L (S i) true), f u = 0) →
    ∃ a z, ∀ w x, R w x → f (w ∘ label S i) = x z - x a

def graphic (L : Rational n) (W : Space n) (S : Family n) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (R : (Fin n → Bin) → (V → Bin) → Prop), View L W S R

def Fits : Prop :=
  ∀ {n : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
    (L : Rational n), Correct L S D → ∀ e : Fin n ≃ Cells S, ⇑e.symm = physical S →
      fits ℚ D (copies L e.symm)

def Compatible : Prop :=
  ∀ {n : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
    (L : Rational n) (W : Space n), Correct L S D → graphic L W S →
    compatible D (copies W (physical S))

def CanBuild : Prop :=
  ∀ {n : ℕ} (S : Family n) (L : Rational n), Fitted L S →
    ∃ (p : Fin n → ℕ) (D : Boards (Domain S) p), Correct L S D

end GroupOptimization.GeneralDeltaIP.Shore
