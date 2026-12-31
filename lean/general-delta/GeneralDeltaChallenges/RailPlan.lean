import GeneralDeltaChallenges.RailsCenter

/-! # Local constraints and readings on a group of four items -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Spot (R : Type) := Fin 4 × R

def entry (D L : M → Bits R) (i : Spot M) (j : Spot R) :=
  if i.1 < j.1 then 0 else if i.1 = j.1 then D i.2 j.2 else L i.2 j.2

def signal [Fintype M] (D L : M → Bits R) (x : Bits (Spot M)) (j : Spot R) :=
  ∑ i, x i * entry D L i j

structure Plan (R M W : Type) (k : ℕ) where
  keep : W → Spot M
  support : Set (Spot M)
  start : Fin k → Spot R
  stop : Fin k → Spot R
  target : Fin 3 → Spot R
  encode : Bits W → Bits (Spot M)

def fits [Fintype M] (D L : M → Bits R) (u : Plan R M W k) (x : Bits (Spot M)) :=
  (∀ i ∉ u.support, x i = 0) ∧
    ∀ i, signal D L x (u.start i) = signal D L x (u.stop i)

structure Solves [Fintype M] (D L : M → Bits R) (u : Plan R M W k)
    (out : Bits W → Bits (Fin 3)) : Prop where
  stable : ∀ i a, L a (u.start i).2 = L a (u.stop i).2
  zero : u.encode 0 = 0
  includes : ∀ z, fits D L u (u.encode z)
  units : ∀ z, u.encode z ∘ u.keep = z
  unique : ∀ x, fits D L u x → u.encode (x ∘ u.keep) = x
  labels : ∀ z a, signal D L (u.encode z) (u.target a) = out z a

structure Located (T : R → R → Prop) (u : Plan R M W k) (a : R) : Prop where
  outputs : ∀ i, T (u.target i).2 a
  ties : ∀ i, T (u.start i).2 (u.stop i).2
  away : ∀ i, ¬T (u.start i).2 a
  apart : ∀ i j, i ≠ j → ¬T (u.start i).2 (u.start j).2
  distinct : ∀ i, (u.start i).1 ≠ (u.stop i).1

abbrev Upper (k : ℕ) := Plan (Fin 3) Bool Bool k
abbrev Lower (k : ℕ) := Plan Arm Unit Unit k

def colors (z : Bits Bool) : Bits (Fin 3) := ![z false,z true,z false + z true]

def stripe (z : Bits Unit) : Bits (Fin 3) := ![z (),0,z ()]

def upperPlan (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)) (k : ℕ) :=
  ∃ (a : Fin 3) (u : Upper k), Located T u a ∧ Injective u.target ∧
    Solves Laminar.triple L u colors

def One : Prop :=
  ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)),
    (∀ a b, T a b) → upperPlan T L 0

def Two : Prop :=
  ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)), Equivalence T →
    ∀ (v w a : Fin 3), v ≠ w → T v w → ¬T a v → upperPlan T L 1

def Three : Prop :=
  ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)),
    (∀ a b, T a b ↔ a = b) → upperPlan T L 2

def Top : Prop :=
  ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)), Equivalence T →
    ∃ k, upperPlan T L k

end GroupOptimization.GeneralDeltaIP.RailPlan
