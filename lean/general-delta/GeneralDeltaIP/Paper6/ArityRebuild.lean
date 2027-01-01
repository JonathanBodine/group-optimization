import GeneralDeltaIP.Paper6.ArityArticulate
import GeneralDeltaChallenges.Paper6ChartLift

/-! # Exact potential differences on a fitted family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Subdivision
open Charts (rval)
namespace Draw

variable {k v : ℕ} {L : Rational k} {P S : Shore.Family k} {p : Fin k → ℕ}
  {D : Boards (Shore.Domain S) p} {a z : Fin (k*3) → Fin (v+1)}

abbrev End (k v : ℕ) := Fin (k*3) → Fin (v+1)
abbrev Price (v : ℕ) := Fin (v+1) → ℚ

def port (a : End k v) (i : Fin k) (j : Fin 3) :=
  a ((Shore.ports k).symm (.inl (i,j)))

def edge (a z : End k v) := Subdivision.diff ℚ (a ∘ (Shore.ports k).symm)
  (z ∘ (Shore.ports k).symm)

def field (S : Shore.Family k) (D : Boards (Shore.Domain S) p) (a z : End k v)
    (x : Price v) (i : Fin k) :=
  Charts.diff (port z i) (port a i) x 0 • rval (D i).a +
    Charts.diff (port z i) (port a i) x 1 • rval (D i).b

def FitsAt (S : Shore.Family k) (D : Boards (Shore.Domain S) p) (a z : End k v)
    (x : Price v) (w : Fin k → ℚ) (i : Fin k) :=
  w ∘ Shore.label S i - field S D a z x i ∈ Cap.rowSpace (D i).T

def pay (S : Shore.Family k) (D : Boards (Shore.Domain S) p) (w : Fin k → ℚ) :=
  pull ℚ D (w ∘ Shore.physical S)

theorem graph (c : Articulation L P S D a z) :
    coefficients ℚ D (copies L (Shore.physical S)) = LinearMap.range (edge a z) := by
  have eq := congrArg (fun W ↦ copies W (Shore.ports k).symm) c.graph
  dsimp only [channels,PortMap.code] at eq
  rw [copies_leftInverse _ (Shore.ports k).apply_symm_apply,copies_tension] at eq
  exact eq

theorem fitted (c : Articulation L P S D a z) :
    fits ℚ D (copies L (Shore.physical S)) :=
  Shore.fittedSpace _ _ _ c.valid (Shore.cells c.partition) rfl

theorem forward (c : Articulation L P S D a z) {w : Fin k → ℚ} (hw : w ∈ L) :
    ∃ x : Price v, edge a z x = pay S D w := by
  change pay S D w ∈ LinearMap.range (edge a z)
  rw [← graph c]
  exact ⟨_,⟨w,hw,rfl⟩,rfl⟩

theorem backward (c : Articulation L P S D a z) (x : Price v) :
    ∃ w ∈ L, edge a z x = pay S D w := by
  have mem : edge a z x ∈ coefficients ℚ D (copies L (Shore.physical S)) := by
    rw [graph c]
    exact ⟨x,rfl⟩
  obtain ⟨_,⟨w,hw,rfl⟩,eq⟩ := mem
  exact ⟨w,hw,eq.symm⟩

theorem allowedAt (c : Articulation L P S D a z) (i : Fin k) (x : Price v) :
    let f := Charts.diff (port z i) (port a i) x
    f 2 = f 0 + f 1 ∧ ((D i).a = 0 → f 0 = 0) ∧ ((D i).b = 0 → f 1 = 0) := by
  have h := (roundTrip (fun i ↦ (c.valid i).1) _ (fitted c)).1
  exact h (edge a z x) (by rw [graph c]; exact ⟨x,rfl⟩) i

theorem realized (c : Articulation L P S D a z) {w : Fin k → ℚ}
    {x : Price v} (hw : w ∈ L) (eq : edge a z x = pay S D w) (i : Fin k) :
    FitsAt S D a z x w i := by
  have h := residual (fun i ↦ (c.valid i).1) (fitted c) (z := w ∘ Shore.physical S)
    ⟨w,hw,rfl⟩
  unfold pay at eq
  rw [← eq] at h
  exact h.2 i

end Draw

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
