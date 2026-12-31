import GeneralDeltaChallenges.BagPacking

/-!
# Local transfer data for a bag of a signed tree

A port is one original coordinate or one incident side. We use the
three entries of the trace in Paper II, padding a singleton by its
negative and zero. A reversible transfer can be realized with zero
original coordinates on a side without a positive circuit.

The packing condition permits arbitrary reversible corrections to the
sum of the transfers. This lets the graphic and matrix arguments use
an auxiliary transfer any number of times if it costs no original label.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Assembly StarRefinement Signed

abbrev Transfer := Fin 3 → ℤ

def Tiny (t : Transfer) : Prop := ∀ j, |t j| ≤ 1

structure Ports (I : Type) (a n : ℕ) where
  slot : I → Slot a
  tag : I → Fin 3 → Fin n
  allow : I → Transfer → Prop

namespace Ports

variable {I : Type} {a n : ℕ} (D : Ports I a n) (d : Display a)

def read (x : Fin a → ℤ) (i : I) : Transfer := (D.slot i).trace x

def Free (i : I) (t : Transfer) : Prop := D.allow i t ∧ D.allow i (-t)

def Paid (i : I) (t : Transfer) : Prop := D.allow i t ∧ ¬ D.allow i (-t)

def Feasible (x : Fin a → ℤ) : Prop :=
  Kernel d x ∧ (∀ i, D.allow i (D.read x i)) ∧ ∃ i, D.read x i ≠ 0

def Shape : Prop := match d with
  | .graphic _ G => G.Loopless ∧ ∀ i f, D.slot i = .triple f → Ordered G f
  | .cographic _ G => G.Connected ∧ G.Loopless ∧
      ∀ i f, D.slot i = .triple f → Inward G (Set.range f)
  | .matrix _ A => A.IsTotallyUnimodular ∧ (overQ A).rank ≤ 5 ∧ ∀ i, (D.slot i).short

structure Valid (K : ℕ) (P : (Fin n → ℝ) → Prop) : Prop where
  shape : D.Shape d
  distinct : ∀ i, (D.slot i).distinct
  apart : ∀ i j, i ≠ j → Disjoint (D.slot i).uses (D.slot j).uses
  cover : ∀ l : Fin a, ∃ i, l ∈ (D.slot i).uses
  zero : ∀ i, D.allow i 0
  add : ∀ i s t, D.allow i s → D.allow i t → D.allow i (s+t)
  realizes : ∀ i t, D.allow i t → ∃ z, D.read z i = t
  visible : ∀ y, P y → ∃ z, D.Feasible d z ∧ (∀ i, Tiny (D.read z i)) ∧
    ∀ i j, D.read z i j ≠ 0 → |y (D.tag i j)| = 1
  nontrivial : ∀ z, D.Feasible d z → ∃ i, D.Paid i (D.read z i)
  limit : ∀ m : ℕ, ∀ z : Fin m → Fin a → ℤ, (∀ j, D.Feasible d (z j)) →
    (∀ i, ∃ t, D.Free i t ∧ Tiny ((∑ j, D.read (z j) i) + t)) → m ≤ K

end Ports

def GraphPorts : Prop :=
  ∀ {I : Type} [Fintype I] {a n v K : ℕ} (D : Ports I a n) (G : Graph v a)
    (P : (Fin n → ℝ) → Prop), D.Valid (.graphic v G) K P → GraphDisplay K P

def OrderPorts : Prop :=
  ∀ {I : Type} [Fintype I] {a n v K : ℕ} (D : Ports I a n) (G : Graph v a)
    (P : (Fin n → ℝ) → Prop), D.Valid (.cographic v G) K P → OrderDisplay K P

def MatrixPorts : Prop :=
  ∀ {I : Type} [Fintype I] {a n r K : ℕ} (D : Ports I a n) (A : Matrix (Fin r) (Fin a) ℤ)
    (P : (Fin n → ℝ) → Prop), D.Valid (.matrix r A) K P → TypeDisplay K P

/-- After removing the exceptional incidences, represent all remaining
visible circuits at one bag by the local transfer data above. -/
def PortConstruction : Prop :=
  ∀ {N h b k n e K : ℕ} (S : GroupConstrainedIP.SignedTree N b k)
    (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (ρ : GroupConstrainedIP.Coordinates N k ≃ Fin n)
    (J : Finset (GroupConstrainedIP.Coordinates N k)) (home : Fin N → Fin b)
    (F : Finset (Fin N)), 0 < N → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    Gain.PackLimit T F K → SignedModel T S → TreeExtension T S E ρ J → Owns S home →
    ∀ u : Fin b, ∃ (Z : Finset (Fin n)) (D : Ports (Fin N ⊕ Fin k) (S.cols u) n),
      Z.card ≤ 3*K ∧ D.Valid (S.display u) K
        (fun y ↦ AtBag S T E ρ home F u y ∧ ∀ j ∈ Z, y j = 0)

def PortReduction : Prop :=
  PortConstruction → GraphPorts → OrderPorts → MatrixPorts → BagDisplays

end GroupOptimization.GeneralDeltaIP.Packing
