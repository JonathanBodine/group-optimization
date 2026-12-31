import GeneralDeltaChallenges.RegularShore

/-! # Combining approximations on disjoint sets of labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def piece (U : Space n) (S : Finset (Fin n)) (k : ℕ) (V : Space n) :=
  Regular V ∧ onSet V S ∧ codimSum (lower U S) V ≤ k

def SectionPiece : Prop :=
  ∀ {n h : ℕ} (U V : Space n) (S : Finset (Fin n)), Regular V →
    (codimSum (upper U S) V ≤ h ∨ codimSum (lower U S) V ≤ h) →
      piece U S (h + order U S) (upper V S)

def UnionPiece : Prop :=
  ∀ {n a b : ℕ} {U V W : Space n} {S T : Finset (Fin n)},
    Disjoint S T → piece U S a V → piece U T b W →
    piece U (S ∪ T) (a + b + order U S) (V ⊔ W)

def BothSides : Prop :=
  ∀ {n a b : ℕ} {U V W : Space n} {S : Finset (Fin n)},
    piece U S a V → piece U Sᶜ b W →
    Regular (V ⊔ W) ∧ codimSum U (V ⊔ W) ≤ a + b + order U S

def Split : Prop :=
  ∀ {n a b c : ℕ} {U V W X : Space n} {S Y : Finset (Fin n)},
    S ⊆ Y → piece U S a V → piece U (Y \ S) b W → piece U Yᶜ c X →
    Regular ((V ⊔ W) ⊔ X) ∧
      codimSum U ((V ⊔ W) ⊔ X) ≤ a + b + c + order U S + order U Y

end GroupOptimization.GeneralDeltaIP.RecoverRegular
