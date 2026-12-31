import GeneralDeltaChallenges.RegularCuts
import GeneralDeltaChallenges.ReachCode

/-! # Bounded-rank predictions and closed sides of a separation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {m h : ℕ}

def predict (B : Mat n) (a c : Fin m → Fin n) (F : Mat m) :=
  (B.submatrix id c * F) * B.submatrix a id

def faults (B C : Mat n) := univ.filter fun p : Fin n × Fin n ↦ B p.1 p.2 ≠ C p.1 p.2

def flood (B C : Mat n) (X : Finset (Fin n)) :=
  univ.filter fun j ↦ ∃ i ∈ X, Stable.CanReach (faults B C) i j

def Predict : Prop :=
  ∀ {n m : ℕ} (B : Mat n) (S T : Finset (Fin n)), S.Nonempty → T.Nonempty →
    (rect B S T).rank ≤ m →
      ∃ (a c : Fin m → Fin n) (F : Mat m),
        (∀ i, a i ∈ S) ∧ (∀ i, c i ∈ T) ∧
        ∀ i ∈ S, ∀ j ∈ T, B i j = predict B a c F i j

def Flood : Prop :=
  ∀ {n : ℕ} (B C : Mat n) (X : Finset (Fin n)),
    X ⊆ flood B C X ∧
    (rect B (flood B C X) (flood B C X)ᶜ).rank ≤ C.rank ∧
    ∀ S : Finset (Fin n), X ⊆ S →
      (∀ i ∈ S, ∀ j ∈ Sᶜ, B i j = C i j) → flood B C X ⊆ S

def lists {d : ℕ} (U : Space n) (m h : ℕ) (L : Fin d → Finset (Fin n)) :=
  (∀ i, order U (L i) ≤ m) ∧
  ∀ S : Finset (Fin n), (Sᶜ : Finset _).Nonempty → order U S ≤ m →
    ∀ X ⊆ S, X.Nonempty → X.card ≤ h → ∃ i, X ⊆ L i ∧ L i ⊆ S

end GroupOptimization.GeneralDeltaIP.RecoverRegular
