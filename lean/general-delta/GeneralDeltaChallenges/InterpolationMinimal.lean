import GeneralDeltaChallenges.InterpolationSave

/-! # Minimal failures of sparse editing between two coordinate bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def low (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (k : ℕ) :=
  ∀ v, IdentityRows W D v → editRows (Y ∘ v) D k

structure Minimal (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (D R : Set J) (k : ℕ) : Prop where
  start : chart W R
  stop : chart W D
  fail : ¬ low W Y D k
  earlier : ∀ B, Between D R B → low W Y B k

def steps (k : ℕ) := 3*(2^k*4)+3

def pivotBound (k : ℕ) := preparedLimit (rowBound k) (columnBound (rowBound k)) (k+1) (steps k)

def AugmentEdit : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (D R : Set J) (k : ℕ), Minimal W Y D R k → (D \ R).Nonempty → low W Y D (k+1)

def UndoTest : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (D R : Set J) (k : ℕ) (v : J → Bits J), Minimal W Y D R k → IdentityRows W D v →
    ∀ S ⊆ D, ∀ (C : Set I) (X : Set J) (u : Bits I) (p : ℕ),
    X ⊆ (D \ R) \ S → steps k < X.ncard →
    Prepared (Y ∘ v) S C X u p → cost (Y ∘ v) S C k

def SmallChange : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (D R : Set J) (k : ℕ), Minimal W Y D R k →
    ∀ v, IdentityRows W D v → finrank (ZMod 2) (rows (Y ∘ v) (D \ R)) ≤ pivotBound k

def FindMinimal : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (R : Set J) (k : ℕ), chart W R →
    (∃ B, chart W B ∧ ¬ low W Y B k) → ∃ D, Minimal W Y D R k

def BetweenTables : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
    (D R : Set J) (k : ℕ), Minimal W Y D R k →
    ∀ v w, IdentityRows W D v → IdentityRows W R w →
    ∀ l : R → D, (∀ i : R, i.val ∈ D → (l i).val = i.val) →
      (∀ i : R, i.val ∉ D → (l i).val ∉ R) →
      finrank (ZMod 2) (rows (fun i : R ↦ Y (w i.val) - Y (v (l i).val)) Set.univ) ≤ pivotBound k

end GroupOptimization.GeneralDeltaIP.Interpolation
