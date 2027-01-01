import GeneralDeltaChallenges.AstraPlanarGrid
import GeneralDeltaChallenges.AstraPlanarSlots

/-! # Flow minima, arbitrary prices and the table prices (G.6 and G.8) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

def total (γ : Arc p m → ℝ) (x : Arc p m → ℤ) := ∑ e, γ e * x e

def Least (γ : Arc p m → ℝ) (W : Finset ℕ → ℝ) :=
  ∀ S, Slots p m S →
    (∃ x, Binary x ∧ selected x = S ∧ total γ x = W S) ∧
    ∀ y, Binary y → selected y = S → W S ≤ total γ y

def LeastCosts : Prop :=
  ∀ {p m : ℕ} (γ : Arc p m → ℝ), (∃ W, Least γ W) ∧ ∀ W, Least γ W → Four p m W

def varpi (V : Finset ℕ → ℤ) (p r a : ℕ) :=
  V (rect p (r+1) (a+1)) - V (rect p r a)

def horizontal (V : Finset ℕ → ℤ) (e : Arc p m) :=
  let r := e.1.val
  let a := e.2.1.val
  if e.2.2 = 0 then varpi V p r a - (if a = 0 then 0 else varpi V p r (a-1)) else 0

def Pricing : Prop :=
  ∀ {p m : ℕ} {V : Finset ℕ → ℤ}, Plucker p m V → V (range p) = 0 →
    Least (fun e : Arc p m ↦ horizontal V e) (fun S ↦ V S)

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
