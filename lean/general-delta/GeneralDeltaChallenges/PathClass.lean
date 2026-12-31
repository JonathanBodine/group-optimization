import GeneralDeltaChallenges.PathPlacement

/-! # Separating paths with a guessed correction or a small hitting set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def height (t : ℕ) := 4 * 2^t

def pad (t : ℕ) {l : ℕ} (x : Bits l) : Bits t :=
  fun i ↦ if h : i.val < l then x ⟨i.val,h⟩ else 0

def view (t : ℕ) (B : Finset (Fin r)) (x : Bits r) : Bits (height t) :=
  pad (height t) (x ∘ B.orderEmbOfFin rfl)

def color (t : ℕ) (R : Matrix (Fin s) (Fin n) (ZMod 2)) (j : Fin n) :=
  pad t (R.col j)

def family (R : Matrix (Fin s) (Fin n) (ZMod 2)) (j : Fin n) : Finset (Fin n) :=
  {k | R.col k = R.col j}

def vote (F : Matrix (Fin r) (Fin n) (ZMod 2)) (W : Finset (Fin n)) : Bits r :=
  fun i ↦ if W.card < 2 * #{j ∈ W | F i j ≠ 0} then 1 else 0

def fixCol (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2))
    (E : Finset (Fin n)) (j : Fin n) := F.col j - vote F (E ∩ family R j)

def sameShift (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) :=
  ∀ j l, R.col j = R.col l → F.col j - Y.col j = F.col l - Y.col l

def OneClass : Prop :=
  ∀ {r n : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
    ∀ (J : Finset (Fin n)) (z : Bits r), (∀ j ∈ J, F.col j - Y.col j = z) →
    (∃ E ⊆ J, E.card ≤ 3 ∧ vote F E = z) ∨
      ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, PathHit.hits Y B j

def Separate : Prop :=
  ∀ {r n s t : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → IsPath Y → sameShift F Y R →
    ∃ (B : Finset (Fin r)) (E : Finset (Fin n)), B.card ≤ height t ∧
      E.card ≤ 3 * 2^t ∧ ∀ j, keep B (Y.col j) = 0 → fixCol F R E j = Y.col j

def Views : Prop :=
  ∀ {t r : ℕ} (B : Finset (Fin r)), B.card ≤ height t →
    ∀ x y, view t B x = view t B y ↔ keep B x = keep B y

end GroupOptimization.GeneralDeltaIP.PathClass
