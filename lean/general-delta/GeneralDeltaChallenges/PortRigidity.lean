import GeneralDeltaChallenges.PortAtoms

/-! # Rigidity of two signed triangular channels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def silent (K : Submodule ℚ (ι → ℚ)) (f g : Form ι) :=
  K ⊓ (LinearMap.ker f ⊓ LinearMap.ker g)

def sizeSq (f g : Form ι) (x : ι → ℚ) := f x ^ 2 + g x ^ 2 - f x * g x

def TriangularNorm : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    triangle K f g → ∀ x, atom K x → x ∉ silent K f g →
    ∀ i, x i ≠ 0 → sizeSq f g x = x i ^ 2

def Rigid : Prop :=
  ∀ {ι : Type} [Fintype ι] {K H : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    silent K f g ≤ H → H ≤ K → finrank ℚ H = finrank ℚ (silent K f g) + 1 →
    ∀ x p q, p ∈ H → q ∈ H →
      sizeSq f g (x+p) = sizeSq f g x → sizeSq f g (x+q) = sizeSq f g x →
      sizeSq f g (x+p+q) = sizeSq f g x →
      p ∈ silent K f g ∨ q ∈ silent K f g

def OneShore : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
    linked K → triangle K f g → silent K f g ≤ inactive K X →
    finrank ℚ K = finrank ℚ (inactive K X) + 1 →
    finrank ℚ (inactive K X) = finrank ℚ (silent K f g) + 1 →
    (∀ z ∈ inactive K X, X.indicator z ∈ silent K f g) ∨
    (∀ z ∈ inactive K X, Xᶜ.indicator z ∈ silent K f g)

def StablePair : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
    linked K → triangle K f g → silent K f g ≤ inactive K X →
    inactive K X = K ∨ ∀ z ∈ silent K f g, X.indicator z ∈ silent K f g

end GroupOptimization.GeneralDeltaIP.PortSign
