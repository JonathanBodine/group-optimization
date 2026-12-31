import GeneralDeltaChallenges.SwitchPieces
import GeneralDeltaChallenges.BlockWitness

/-! # Private TU equations with signed exports on at most three sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Circuits

variable {N h r : ℕ} {I : Type}

def Part (π : Fin N → I) (b : I) (x : Fin N → ℤ) : Prop :=
  ∀ i, π i ≠ b → x i = 0

def portion (π : Fin N → I) (b : I) (x : Fin N → ℤ) (i : Fin N) : ℤ :=
  if π i = b then x i else 0

def Word (M : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ M *ᵥ x = 0

def Piece (M : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ Circuit (null M) x

def JointLimit (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (c : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (x : J → Fin N → ℤ),
    (∀ j, Word M (x j) ∧ P *ᵥ x j = 0 ∧ x j ≠ 0) →
    (∀ i, ∑ j, x j i ≤ 1) → Fintype.card J ≤ c

/-- A native column is a singleton block with no private equations.
The ownership map partitions coordinates. The kernel condition states
block independence without prescribing an order on private rows. -/
structure Wings (I : Type) (M : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin r) (Fin N) ℤ) where
  owner : Fin N → I
  sites : I → Finset (Fin r)
  polarity : I → Fin r → ℤ
  links : Set (Dart (Fin r))
  tu : M.IsTotallyUnimodular
  privateRows : ∀ x : Fin N → ℤ, M *ᵥ x = 0 → ∀ b, M *ᵥ portion owner b x = 0
  arity : ∀ b, (sites b).card ≤ 3
  signs : ∀ b, Signs (polarity b)
  exports : ∀ b z, Circuit (null M) z → Part owner b z →
    OnSites (sites b) (P *ᵥ z) ∧ Allowed links (P *ᵥ z) ∧
      (mass (P *ᵥ z) = 2 → polarity b ⬝ᵥ (P *ᵥ z) = 0)

def PiecePartition : Prop :=
  ∀ {N h : ℕ} (M : Matrix (Fin h) (Fin N) ℤ), M.IsTotallyUnimodular →
    ∀ x, Word M x → ∃ m : ℕ, ∃ f : Fin m → Fin N → ℤ, (∀ j, Piece M (f j)) ∧ ∑ j, f j = x

def PieceLimit : Prop :=
  ∀ {N h r c : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
    JointLimit M P c → ∀ {J : Type} [Fintype J] (x : J → Fin N → ℤ),
      (∀ j, Piece M (x j)) → ∑ j, x j = 1 → Limited (fun j ↦ P *ᵥ x j) c

def WingSwitch : Prop :=
  ∀ s c : ℕ, ∃ K : ℕ, ∀ {N h r : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s → M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    JointLimit M P c → ∃ η : Fin r → ℤ, Signs η ∧ ∀ x, Word M x → η ⬝ᵥ (P *ᵥ x) ≤ (K : ℤ)

def WingPin : Prop :=
  ∀ s c : ℕ, ∃ k : ℕ, ∀ {N h r : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s → M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    JointLimit M P c → ∃ S : Finset (Fin N), S.card ≤ k ∧
      Cap.rho (Cap.rowSpace (Gain.restrictCols (univ \ S) M) ⊔
        Cap.rowSpace (Gain.restrictCols (univ \ S) P)) ≤ 1

def WingReduction : Prop := SwitchPieces → WingSwitch
def PinWings : Prop := PhysicalFeedback → WingPin

end GroupOptimization.GeneralDeltaIP.Flow
