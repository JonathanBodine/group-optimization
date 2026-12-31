import GeneralDeltaChallenges.RegularPredict

/-! # A polynomial list of closed sides for fixed order and pin bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

def BoundaryCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ matrix (boundary (A i)))

def RectCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {S T : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ .mask (S i)) → SP E (fun i ↦ .mask (T i)) →
    SP E (fun i ↦ matrix (subrect (B i) (S i) (T i))) ∧
    SP E (fun i ↦ .idx (rect (B i) (S i) (T i)).rank)

def PredictCode : Prop :=
  ∀ {m : ℕ} {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)}
    {a c : ∀ i, Fin m → Fin (n i)} {F : Ω → Mat m},
    SP E (fun i ↦ matrix (B i)) → (∀ j, SP E (fun i ↦ .idx (a i j).val)) →
    (∀ j, SP E (fun i ↦ .idx (c i j).val)) →
    SP E (fun i ↦ .idx ((Fintype.equivFin (Mat m)) (F i)).val) →
    SP E (fun i ↦ matrix (predict (B i) (a i) (c i) (F i)))

def FloodCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {C : ∀ i, Mat (n i)} {X : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ matrix (C i)) → SP E (fun i ↦ .mask (X i)) →
    SP E (fun i ↦ .mask (flood (B i) (C i) (X i)))

def ClosedList : Prop :=
  ∀ (m h : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {U : ∀ i, Space (n i)},
    SP E (fun i ↦ matrix (B i)) → (∀ i, Shown (U i) (B i)) →
    ∃ (d : Ω → ℕ) (L : ∀ i, Fin (d i) → Finset (Fin (n i))),
      (∀ i, lists (U i) m h (L i)) ∧ SP E (fun i ↦ .vec (d i) fun j ↦ .mask (L i j))

def CutList : Prop :=
  ∀ (m h : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ SignTable.source (A i)) →
    ∃ (d : Ω → ℕ) (L : ∀ i, Fin (d i) → Finset (Fin (n i))),
      (∀ i, lists (space (A i)) m h (L i)) ∧ SP E (fun i ↦ .vec (d i) fun j ↦ .mask (L i j))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
