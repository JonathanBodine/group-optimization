import GeneralDeltaChallenges.PathLabel

/-! # Grouping crossing columns by the two names of their endpoint parts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def TableExists : Prop :=
  ∀ {r n s t : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → sameShift F Y R →
    ∀ B : Finset (Fin r), B.card ≤ height t →
    ∀ {X : Finset (Bits r)} {a c : Fin n → Bits r} {name : Bits r → Fin (parts t)},
      Shape univ X → Named t Y B X a c name →
      ∃ T : Table t, ∀ j, T (key t F R B j) = tag B a c name j

def Good : Prop :=
  ∀ {r n s t : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t →
    ∀ (B : Finset (Fin r)) (E : Finset (Fin n)) (T : Table t),
      good F (data t F R B E T) (plan t F R B T)

def Placement : Prop :=
  ∀ {r n s t : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → PathShift.fits F R →
    ∃ (B : Finset (Fin r)) (E : Finset (Fin n)) (T : Table t),
      B.card ≤ height t ∧ E.card ≤ 3 * 2^t ∧ possible (data t F R B E T) (plan t F R B T)

end GroupOptimization.GeneralDeltaIP.PathClass
