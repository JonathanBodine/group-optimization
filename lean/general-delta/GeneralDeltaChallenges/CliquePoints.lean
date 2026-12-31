import GeneralDeltaChallenges.CliqueBasis

/-! # Repeated translates of independent points in a complete difference list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {M T ι : Type} [DecidableEq M] [DecidableEq T]

structure Points (A : Matrix M ι (ZMod 2)) (p : T → M → ZMod 2) : Prop where
  inj : Injective p
  origin : ∃ i, p i = 0
  units : ∀ j, ∃ i, p i = Pi.single j 1
  all : ∀ i k, i ≠ k → ∃ e, A.col e = p i + p k

def Active [Fintype M] (p : T → M → ZMod 2) : Set T :=
  {t | ¬ ∃ (u : M → ZMod 2) (a : ZMod 2), ∀ i, u ⬝ᵥ p i + a = if i = t then 1 else 0}

def StarLimit (U : Submodule (ZMod 2) (ι → ZMod 2)) (h : ℕ) : Prop :=
  ∀ {m : ℕ} (a x : ι) (r q : Fin m → ι), StarChart U a x r q → m ≤ h

def Repeated : Prop :=
  ∀ {M T ι : Type} [Fintype M] [DecidableEq M] [Fintype T] [Fintype ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (A : Matrix M ι (ZMod 2))
    (p : T → M → ZMod 2) (h : ℕ), Shows U A → Points A p → StarLimit U h →
    ∀ z : M → ZMod 2, z ≠ 0 →
      {j | z j = 0 ∧ ∃ i, p i = Pi.single j 1 + z}.ncard ≤ h + 1

def CountPoints : Prop :=
  ∀ a h : ℕ, ∃ b : ℕ, ∀ {M T ι : Type}
    [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T] [Fintype ι]
    (A : Matrix M ι (ZMod 2)) (p : T → M → ZMod 2) (S : Set M),
    Points A p → S.ncard ≤ a → (∀ e, (support (A.col e) \ S).ncard ≤ 2) →
    (∀ z : M → ZMod 2, z ≠ 0 →
      {j | z j = 0 ∧ ∃ i, p i = Pi.single j 1 + z}.ncard ≤ h + 1) →
      (Active p).ncard ≤ b

def PointBound : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {M T ι : Type}
    [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T] [Fintype ι]
    (L : Submodule ℚ (ι → ℚ)) (A : Matrix M ι (ZMod 2))
    (p : T → M → ZMod 2), rho L ≤ D → Shows (modTwo L) A → Points A p →
      (Active p).ncard ≤ b

end GroupOptimization.GeneralDeltaIP.Clique
