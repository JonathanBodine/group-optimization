import GeneralDeltaChallenges.InterpolationUndo

/-! # Preparing coordinate errors for an inverse pivot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

structure Prepared (f : J → Bits I) (R : Set J) (C : Set I)
    (X : Set J) (u : Bits I) (p : ℕ) : Prop where
  errors : petals f X u p
  width : p = 1 ∨ p = 2
  avoid : ∀ i ∈ X, ∀ c ∈ C, f i c = u c
  uniform : p = 1 → ∀ i ∈ X, ∀ j ∈ X, ∀ a ∈ support (f i - u), ∀ b ∈ support (f j - u),
    u a = u b ∧ ∀ l ∈ R, f l a = f l b

def ThinPetals : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (C : Set I)
    (X : Set J) (u : Bits I) (p n : ℕ), petals f X u p → (p = 1 ∨ p = 2) →
    C.ncard + 2^(R.ncard+1) * n < X.ncard →
    ∃ T ⊆ X, n < T.ncard ∧ Prepared f R C T u p

def preparedLimit (r c k n : ℕ) := r + 2^k * manyRows (c + 2^(r+1)*n)

def Prepare : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
    (D R : Set J) (C : Set I) (r c k n : ℕ),
    R.ncard ≤ r → C.ncard ≤ c → editRows f D k →
    preparedLimit r c k n < finrank (ZMod 2) (rows f D) →
    ∃ X ⊆ D \ R, n < X.ncard ∧ ∃ u p, Prepared f R C X u p

def CommonError : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (X : Set J)
    (u : Bits I) (p k : ℕ) (V : Space I),
    petals f X u p → (p = 1 ∨ p = 2) → finrank (ZMod 2) V ≤ k →
    fits f X Set.univ V → 2^k*4 < X.ncard → ∃ e ∈ V, wt (e - u) + p ≤ 2

end GroupOptimization.GeneralDeltaIP.Interpolation
