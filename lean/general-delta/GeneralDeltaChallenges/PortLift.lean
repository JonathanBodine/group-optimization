import GeneralDeltaChallenges.PortExpand
import GeneralDeltaChallenges.ThreeAuto

/-! # A signed approximation from a graphic comparison on the coefficient space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open Replication ThreeRead Subdivision

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

variable [∀ i, Fintype (E i)] {N n : ℕ}

def code (K : Type) [Field K] (D : Boards E p) (σ : Fin N ≃ Ports I Y)
    (L : Submodule K (Labels E Y → K)) := copies (coefficients K D L) σ

def output (D : Boards E p) (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y)
    (A : Matrix (Fin N) (Fin t) ℤ) :=
  copies (rebuild ℚ D (copies (Actual.readings ℚ A) σ.symm)) e

def compatible (D : Boards E p) (W : Submodule (ZMod 2) (Labels E Y → ZMod 2)) :=
  ∃ (V : Type) (_ : Fintype V) (a z : Ports I Y → V),
    coefficients (ZMod 2) D W = tension (ZMod 2) a z

def WingNear (h k n : ℕ) (L R : Submodule ℚ (Fin n → ℚ)) :=
  Flow.WingFamily (cost h k) n R ∧ Cap.rho R ≤ 2 ^ cost h k ∧ distance L R ≤ radius h k

def close (U : Submodule (ZMod 2) (Fin N → ZMod 2)) (k : ℕ) :=
  ∃ (m : ℕ) (a z : Fin N → Fin m), distance U (tension (ZMod 2) a z) ≤ k

def Start : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {N h k : ℕ}, (∀ i, (D i).Valid) →
    ∀ (σ : Fin N ≃ Ports I Y) (L : Submodule ℚ (Labels E Y → ℚ))
    (W : Submodule (ZMod 2) (Labels E Y → ZMod 2)), fits ℚ D L → Cap.rho L ≤ h →
    distance (modTwo L) W ≤ k → compatible D W →
      Cap.rho (code ℚ D σ L) ≤ h ∧
      close (modTwo (code ℚ D σ L)) k ∧ RecoverGraph.near (modTwo (code ℚ D σ L)) (2*k)

def Finish : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {N n h k t : ℕ}, (∀ i, (D i).Valid) →
    ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y)
    (L : Submodule ℚ (Labels E Y → ℚ)) (A : Matrix (Fin N) (Fin t) ℤ),
      fits ℚ D L → Answer h k (code ℚ D σ L) A →
        WingNear h k n (copies L e) (output D σ e A)

def Approximate : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n h k : ℕ}, (∀ i, (D i).Valid) →
    ∀ (e : Fin n ≃ Labels E Y) (L : Submodule ℚ (Labels E Y → ℚ))
    (W : Submodule (ZMod 2) (Labels E Y → ZMod 2)), fits ℚ D L → Cap.rho L ≤ h →
    distance (modTwo L) W ≤ k → compatible D W →
      ∃ R, WingNear h k n (copies L e) R

end GroupOptimization.GeneralDeltaIP.PortMap
