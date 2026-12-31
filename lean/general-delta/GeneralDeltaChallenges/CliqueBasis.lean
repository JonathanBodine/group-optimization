import GeneralDeltaChallenges.CliqueFano

/-! # Repairing all columns of a spanning clique by merging vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {M ι : Type} [DecidableEq M]

def Shows [Fintype M] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Matrix M ι (ZMod 2)) : Prop :=
  ∀ z, z ∈ U ↔ ∃ u : M → ZMod 2, ∀ j, z j = u ⬝ᵥ A.col j

structure Complete (A : Matrix M ι (ZMod 2)) : Prop where
  units : ∀ i, ∃ e, A.col e = Pi.single i 1
  pairs : ∀ i j, i ≠ j → ∃ e, A.col e = Pi.single i 1 + Pi.single j 1

def labelsOn (A : Matrix M ι (ZMod 2)) (S : Set M) := {j | support (A.col j) ⊆ S}

def FanoGrade : Prop :=
  ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Matrix M ι (ZMod 2)), Shows U A → Complete A → ∀ (S : Set M) (e : ι),
    3 ≤ (support (A.col e) \ S).ncard →
    ¬ Regular (Flag.grade U (labelsOn A S) (labelsOn A (S ∪ support (A.col e))))

def Greedy : Prop :=
  ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Matrix M ι (ZMod 2)) (k h : ℕ), Shows U A → Complete A →
    Flag.nonregularity U ≤ k → (∀ e, (support (A.col e)).ncard ≤ h) →
      ∃ S : Set M, S.ncard ≤ k*h ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2

def Spanning : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ a : ℕ, ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι]
    (L : Submodule ℚ (ι → ℚ)) (A : Matrix M ι (ZMod 2)), rho L ≤ D →
    Shows (modTwo L) A → Complete A →
      ∃ S : Set M, S.ncard ≤ a ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2

end GroupOptimization.GeneralDeltaIP.Clique
