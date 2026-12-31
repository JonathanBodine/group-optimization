import GeneralDeltaChallenges.RecoverRegular

/-! # Rectangles of a binary chart and the order of a separation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def rect (B : Mat n) (S T : Finset (Fin n)) :=
  B.submatrix (Subtype.val : ↥S → Fin n) (Subtype.val : ↥T → Fin n)

def order (U : Space n) (S : Finset (Fin n)) := cutOrder U (↑S : Set (Fin n))

def boundary (A : Matrix (Fin r) (Fin n) (ZMod 2)) : Mat n :=
  table A + (table A)ᵀ

def Shown (U : Space n) (B : Mat n) :=
  ∀ S, (rect B S Sᶜ).rank = order U S

def Crossing : Prop :=
  ∀ {n : ℕ} (B : Mat n), Reduced B → ∀ S,
    (rect (B+Bᵀ) S Sᶜ).rank = (rect B S Sᶜ).rank + (rect B Sᶜ S).rank

def CutFormula : Prop :=
  ∀ {n : ℕ} (B : Mat n), Reduced B → ∀ S,
    order (space B) S = (rect B S Sᶜ).rank + (rect B Sᶜ S).rank

def Display : Prop :=
  ∀ {n r : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Shown (space A) (boundary A) ∧ (boundary A)ᵀ = boundary A

def subrect (B : Mat n) (S T : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ T then B i j else 0

def Rectangle : Prop :=
  ∀ {n : ℕ} (B : Mat n) (S T : Finset (Fin n)),
    (subrect B S T).rank = (rect B S T).rank

end GroupOptimization.GeneralDeltaIP.RecoverRegular
