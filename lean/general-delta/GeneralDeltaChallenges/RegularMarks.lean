import GeneralDeltaChallenges.RegularShore
import GeneralDeltaChallenges.RegularPredict

/-! # Marks controlling the widths of two smaller regions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def spanned (B : Mat n) (Y H : Finset (Fin n)) :=
  H ⊆ Y ∧ (rect B H Yᶜ).rank = (rect B Y Yᶜ).rank

def Mark : Prop :=
  ∀ {n k : ℕ} (B : Mat n) (Y : Finset (Fin n)), (rect B Y Yᶜ).rank ≤ k →
    k ≤ Y.card → ∃ H, spanned B Y H ∧ H.card = k

def MarkBound : Prop :=
  ∀ {n : ℕ} (B : Mat n) (Y H P : Finset (Fin n)), Bᵀ = B → spanned B Y H →
    (rect B (Y ∩ P) (Y ∩ P)ᶜ).rank ≤ 2 * (rect B P Pᶜ).rank + (H ∩ P).card

def CrossBound : Prop :=
  ∀ {n : ℕ} (B : Mat n) (Y P : Finset (Fin n)),
    (rect B (Y ∩ P) (Y ∩ P)ᶜ).rank ≤ (rect B Y Yᶜ).rank + (rect B P Pᶜ).rank

def narrow (U : Space n) (m : ℕ) (Y S : Finset (Fin n)) :=
  S ⊆ Y ∧ S.Nonempty ∧ order U S ≤ 7*m ∧ order U (Y \ S) ≤ 6*m

def mismatched (U W : Space n) (m : ℕ) :=
  ∃ P : Finset (Fin n), order U P ≤ m ∧ ¬ same U W P ∧ ¬ same U W Pᶜ

def Peel : Prop :=
  ∀ {n b m d : ℕ} {U W : Space n} (B : Mat n) (L : Fin d → Finset (Fin n)),
    0 < m → Bᵀ = B → Shown U B → lists U m (6*m) L → Regular W → codimSum U W ≤ b+1 →
    mismatched U W m → ∀ Y, order U Y ≤ 6*m → 6*m < Y.card →
      ∃ i, narrow U m Y (Y ∩ L i) ∧ cheap U b (Y ∩ L i)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
