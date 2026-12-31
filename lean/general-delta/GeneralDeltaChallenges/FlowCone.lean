import GeneralDeltaChallenges.SignedPairs

/-! # The signed flip cone detected by binary circulations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type}

def crosses (S : Finset V) (d : Dart V) : Prop := ¬ (d.tail.1 ∈ S ↔ d.head.1 ∈ S)

def inside (S : Finset V) (d : Dart V) : Prop := d.tail.1 ∈ S ∧ d.head.1 ∈ S

def bits (x : I → ℤ) : Prop := ∀ i, x i = 0 ∨ x i = 1

def within (z x : I → ℤ) : Prop := ∀ i, z i = 0 → x i = 0

variable [Fintype I]

def flux (f : I → Dart V) (z : I → ℤ) := ∑ i, z i • Values f i

def load (f : I → Dart V) (z : I → ℤ) (S : Finset V) :=
  ∑ i, if crosses S (f i) then z i else 0

structure Feasible (f : I → Dart V) (z : I → ℤ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  flow : flux f z = 0
  cut : ∀ S e, crosses S (f e) → 2 * z e ≤ load f z S

def localPrice (f : I → Dart V) (z c : I → ℤ) : Prop :=
  ∀ x, within z x → bits x → flux f x = 0 → 0 ≤ c ⬝ᵥ x

def CutCone : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (z c : I → ℤ),
    Feasible f z → localPrice f z c → 0 ≤ c ⬝ᵥ z

/-- A column can be generated integrally by the other columns in its
support. The cut inequalities rule out bridges. -/
def IntegralReturn : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (z : I → ℤ),
    Feasible f z → ∀ e, 0 < z e → ∃ t, within z t ∧ flux f t = 0 ∧ t e = 1

def BinaryValid : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (x : I → ℤ),
    bits x → flux f x = 0 → Feasible f x

end GroupOptimization.GeneralDeltaIP.Flow.Cone
