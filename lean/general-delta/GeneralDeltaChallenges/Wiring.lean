import GeneralDeltaChallenges.Mirror
import GeneralDeltaChallenges.SheetModel

/-!
# Grounded signed potentials in literal coordinates

A measurement is a directed edge from one signed literal to another.
A fixed literal has potential zero. This permits several ground points,
zero measurements and edges between opposite literals. Only edges
between nonfixed literals contribute to the pair graph.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

structure Wiring (V : Type) (N : ℕ) where
  rev : V → V
  inv : Function.Involutive rev
  base : V
  fixed : rev base = base
  src : Fin N → V
  dst : Fin N → V

namespace Wiring

variable {V : Type} {N : ℕ} (D : Wiring V N)

def Goes (e : Fin N) (x y : V) : Prop :=
  (D.src e = x ∧ D.dst e = y) ∨ (D.rev (D.dst e) = x ∧ D.rev (D.src e) = y)

def Link (e : Fin N) (x y : V) : Prop := D.Goes e x y ∨ D.Goes e y x

def Arc (x y : V) : Prop := D.rev x ≠ x ∧ D.rev y ≠ y ∧ ∃ e, D.Goes e x y

def Blocked (x : V) : Prop := D.rev x = x ∨ ∃ e y, D.Goes e x y ∧ D.rev y = y

def graph : Mirror V where
  rev := D.rev
  inv := D.inv
  adj x y := D.Arc x y ∨ D.Arc y x
  symm := Or.symm
  free := by rintro u v (h|h); exact h.1; exact h.2.1
  flip := by
    have aux : ∀ u v, D.Arc u v → D.Arc (D.rev v) (D.rev u) := by
      rintro u v ⟨hu,hv,e,h⟩
      refine ⟨fun eq ↦ hv (eq.symm.trans (D.inv _)),fun eq ↦ hu (eq.symm.trans (D.inv _)),e,?_⟩
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨(D.inv _).symm,(D.inv _).symm⟩
    exact fun {_ _} h ↦ h.elim (fun e ↦ Or.inr (aux _ _ e)) (fun e ↦ Or.inl (aux _ _ e))

inductive Rooted : ℕ → V → Prop
  | root {v} (fixed : D.rev v = v) : Rooted 0 v
  | step {k u v e} (link : D.Link e u v) (path : Rooted k v) : Rooted (k+1) u

def Grounded (A : ℕ) : Prop := ∀ v, ∃ k ≤ A, D.Rooted k v

def Odd (p : V → ℝ) : Prop := ∀ v, p (D.rev v) = -p v

def read (p : V → ℝ) : Fin N → ℝ := fun i ↦ p (D.dst i) - p (D.src i)

open scoped Classical in
def pulse (v : V) : Fin N → ℤ := fun i ↦
  ((if D.dst i = v then 1 else 0) - (if D.rev (D.dst i) = v then 1 else 0)) -
  ((if D.src i = v then 1 else 0) - (if D.rev (D.src i) = v then 1 else 0))

def Core (B : Finset (Fin N)) : Prop := ∀ i ∈ B, D.src i = D.base ∧ D.dst i = D.base

def Represents {h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)) : Prop :=
  D.Core B ∧ Fits TUFamily (restrictCols B T) ∧
    ∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 ↔
      ∃ (u : Fin N → ℝ) (p : V → ℝ), On B u ∧ realMatrix T *ᵥ u = 0 ∧ D.Odd p ∧
        x = u + D.read p

end Wiring

def GroundAnchors : Prop :=
  ∀ {V : Type} {N A : ℕ} (D : Wiring V N), D.Grounded A →
    ∀ v : V, ∃ S : Finset (Fin N), S.card ≤ A ∧
      ∀ p, D.Odd p → ∀ K : ℝ, 0 ≤ K → (∀ i ∈ S, |D.read p i| ≤ K) → |p v| ≤ A * K

def PulseWords : Prop :=
  ∀ {V : Type} [Fintype V] {N : ℕ} (D : Wiring V N) (X : Finset V),
    D.graph.Coherent X → (∀ v ∈ X, ¬ D.Blocked v) →
    (∀ v ∈ X, ∀ w, D.Arc v w → w ∈ X) →
      ∃ p, D.Odd p ∧ D.read p = realGain (∑ v ∈ X, D.pulse v) ∧
        ∀ i, (∑ v ∈ X, D.pulse v) i = 0 ∨ (∑ v ∈ X, D.pulse v) i = 1

def PulseExpansion : Prop :=
  ∀ {V : Type} [Fintype V] {N : ℕ} (D : Wiring V N) (p : V → ℝ), D.Odd p →
    D.read p = ∑ v, max 0 (p v) • realGain (D.pulse v)

end GroupOptimization.GeneralDeltaIP.Gain
