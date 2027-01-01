import GeneralDeltaChallenges.FlowScalarNetwork

/-! # Corner coordinates for real and integral flows (G.3) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical

namespace Corners

variable {p m : ℕ}

/-- Rows count upwards from the bottom, starting at zero. Columns
count from the left, starting at zero. A cell stores its incoming
horizontal, outgoing vertical and internal arcs, in that order. -/
def atArc (x : Arc p m → ℝ) (r a : ℕ) (k : Fin 3) :=
  if hr : r < p then if ha : a < m then x (⟨r,hr⟩,⟨a,ha⟩,k) else 0 else 0

def Circulation (x : Arc p m → ℝ) :=
  ∀ r a, atArc x r a 0 + atArc x (r+1) a 1 = atArc x r a 2 ∧
    atArc x r (a+1) 0 + atArc x r a 1 = atArc x r a 2

/-- H r a is the paper's Y at row p-r and column a, extended
by zero outside the mesh. -/
abbrev Field := ℕ → ℕ → ℝ

def Boundary (p m : ℕ) (H : Field) := ∀ r a, p ≤ r ∨ m ≤ a → H r a = 0

def arcs (H : Field) (e : Arc p m) :=
  let r := e.1.val
  let a := e.2.1.val
  ![H r a - H (r+1) a,H r a - H r (a+1),H r a - H (r+1) (a+1)] e.2.2

def Heights : Prop :=
  ∀ p m : ℕ, (∀ H, Boundary p m H → Circulation (arcs H : Arc p m → ℝ)) ∧
    (∀ x : Arc p m → ℝ, Circulation x → ∃! H, Boundary p m H ∧ arcs H = x) ∧
    ∀ H, Boundary p m H →
      ((∀ e : Arc p m, ∃ k : ℤ, arcs H e = k) ↔ ∀ r a, ∃ k : ℤ, H r a = k)

end Corners

end GroupOptimization.GeneralDeltaIP.Astra.Planar
