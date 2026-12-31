import GeneralDeltaChallenges.FlowMoves
import GeneralDeltaChallenges.FiniteLP

/-! # A compact linear program for a signed direction or a cut potential -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

abbrev Row (I : Type) := Bool ⊕ I ⊕ (I × I × Bool)
abbrev Col (V I : Type) := Fin 1 ⊕ V ⊕ (I × V) ⊕ (I × I)

variable {V I : Type}

def u {T : Type} (i j : T) : ℤ := if i = j then 1 else 0

def cap (trial b : Bool) : ℤ := if trial || b then 1 else -1

def slope (i j : I) (b : Bool) : ℤ :=
  if i = j then (if b then -1 else 0) else sgn b

def factor (i j : I) (b : Bool) : ℤ :=
  if i = j ∧ b = false then 1 else -1

variable [LinearOrder V]

def low (d : Dart V) := min d.tail.1 d.head.1
def high (d : Dart V) := max d.tail.1 d.head.1
def axis (d : Dart V) (v : V) := u (low d) v - u (high d) v

def entry (f : I → Dart V) (trial : Bool) : Row I → Col V I → ℤ
  | .inl b, .inl _ => cap trial b
  | .inr (.inl _), .inl _ => 1
  | .inr (.inl j), .inr (.inl v) => Values f j v
  | .inr (.inl j), .inr (.inr (.inr (_,k))) => u j k
  | .inr (.inr (i,j,b)), .inr (.inr (.inl (l,v))) => slope i j b * u i l * axis (f j) v
  | .inr (.inr (i,j,b)), .inr (.inr (.inr p)) => factor i j b * u (i,j) p
  | _, _ => 0

def model (f : I → Dart V) (c : I → ℤ) (trial : Bool) : Problem (Row I) (Col V I) where
  A := Matrix.of (entry f trial)
  b := Sum.elim (fun _ ↦ 0) (Sum.elim c (fun _ ↦ 0))
  c := Sum.elim (fun _ ↦ if trial then 1 else 0)
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun p ↦ if trial then 0 else u p.1 p.2)))

variable {K : Type}

def point (t : K) (p : V → K) (h : I → V → K) (b : I → I → K) : Col V I → K :=
  Sum.elim (fun _ ↦ t) (Sum.elim p (Sum.elim (Function.uncurry h) (Function.uncurry b)))

def rate (x : Col V I → K) := x (.inl 0)
def price (x : Col V I → K) (v : V) := x (.inr (.inl v))
def level (x : Col V I → K) (i : I) (v : V) := x (.inr (.inr (.inl (i,v))))
def charge (x : Col V I → K) (i j : I) := x (.inr (.inr (.inr (i,j))))
def usage (y : Row I → K) (i : I) := y (.inr (.inl i))

variable [Fintype V] [Fintype I]

def gain (z : I → ℤ) := ∑ i, z i

structure Density (f : I → Dart V) (c z : I → ℤ) (p a : ℤ) : Prop where
  scale : 0 < p
  sign : a ≤ 0
  compare : ∀ x, bits x → flux f x = 0 → a * gain x ≤ p * (c ⬝ᵥ x)
  feasible : Feasible f z
  tight : p * (c ⬝ᵥ z) = a * gain z
  detects : a < 0 → 0 < gain z

def OptimalDensity : Prop :=
  ∀ {V I : Type} [LinearOrder V] [Fintype V] [Fintype I] (f : I → Dart V) (c : I → ℤ)
    (Z : Witness (Row I) (Col V I)), (model f c true).Cert Z →
    Density f c (usage Z.y) Z.p (rate Z.x)

def Auxiliary : Prop :=
  ∀ {V I : Type} [LinearOrder V] [Fintype V] [Fintype I] (f : I → Dart V) (c : I → ℤ),
    (model f c true).Ok ∧
    ((∀ x, bits x → flux f x = 0 → 0 ≤ c ⬝ᵥ x) → (model f c false).Ok) ∧
    ∀ trial, (model f c trial).Small 2

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
