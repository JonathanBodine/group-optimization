import GeneralDeltaChallenges.DisplayJoin
import GeneralDeltaChallenges.DisplayReport
import GeneralDeltaChallenges.FindDisplay
import GeneralDeltaChallenges.CenterPrice

/-! # Locating a bounded product of clean centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
open Gain

variable {r a : ℕ}

/-- An explicit rational row presentation, a TU comparison, its signed tree and a center.
The home map need not be recorded since private columns determine it. -/
def record (H : Matrix (Fin r) (Fin n) ℤ) (A : Matrix (Fin a) (Fin n) ℤ)
    (S : SignedTree n b k) (u : Fin b) :=
  Value.pair (RecoverRegular.capSource H) (.pair (.integerMatrix A) (.pair S.encode (.idx u.val)))

def nucleus (t : ℕ) : Encoding := fun n L y ↦
  ∃ (r a b k : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (A : Matrix (Fin a) (Fin n) ℤ)
    (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b),
    0 < n ∧ L = Cap.rowSpace H ∧ A.IsTotallyUnimodular ∧ Model A S ∧ Owns S home ∧
      score L (Binary.rowSpace A) ≤ t ∧ ready L (Binary.rowSpace A) S home u ∧
      y = record H A S u

def combine (X : Finset (Fin n)) (l r : Value) :=
  Value.pair (.bit true) (.pair (.mask X) (.pair l r))

def leaf (P : Encoding) : Encoding := fun n L y ↦
  (n = 0 ∧ y = noResult) ∨ ∃ v, P n L v ∧ y = .pair (.bit false) v

def products (P : Encoding) : ℕ → Encoding
  | 0 => leaf P
  | h+1 => fun n L y ↦ leaf P n L y ∨
      ∃ (X : Finset (Fin n)) (V : Rational X.card) (Y : Rational Xᶜ.card) (l r : Value),
        L = assemble X V Y ∧ products P h _ V l ∧ products P h _ Y r ∧ y = combine X l r

def loss (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => 2*(2+2*t) + loss t h + loss t h

def prepared (t h : ℕ) : Encoding := fun n L y ↦
  ∃ R, products (nucleus t) h n R y ∧ codimSum L R ≤ loss t h

def one (t : ℕ) (L : Rational n) (W : Space n) (v : Value) :=
  (∃ z, nucleus t _ L z ∧ v = .pair (.bit false) z) ∨
   ∃ (X : Finset (Fin n)) (p q : Bool), split L W X p q ∧
      v = .pair (.bit true) (.pair (.mask X) (.pair (.bit p) (.bit q)))

def Single : Prop :=
  ∀ (t : ℕ) {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ SignTable.source (A i)) →
    (∀ i, Regular (BinaryCode.space (A i))) →
    (∀ i, 0 < n i) →
    (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ t) →
    BitRun src (fun i ↦ one t (Cap.rowSpace (H i)) (BinaryCode.space (A i)))

def Plan (t h : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ SignTable.source (A i)) →
    (∀ i, Regular (BinaryCode.space (A i))) →
    (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ h) →
    BitRun src (fun i ↦ prepared t h _ (Cap.rowSpace (H i)))

def Children : Prop :=
  ∀ (t h : ℕ), h+1 ≤ t → Plan t h → ∀ (p q : Bool)
    {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ SignTable.source (A i)) →
    (∀ i, Regular (BinaryCode.space (A i))) →
    BitData src (fun i ↦ .mask (X i)) →
    (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ h+1) →
    (∀ i, split (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (X i) p q) →
    BitRun src (fun i ↦ prepared t (h+1) _ (Cap.rowSpace (H i)))

def level (D a : ℕ) := 2*D + 2 * RecoverRegular.budget (2*a)

def PrepareFromPlan : Prop :=
  ∀ D a, Plan (level D a) (level D a) →
    ConvertAt (closeDisplay a) (prepared (level D a) (level D a)) D

def PlanCode : Prop := ∀ t h, h ≤ t → Plan t h

def Prepare : Prop := ∀ D a, ConvertAt (closeDisplay a) (prepared (level D a) (level D a)) D

end GroupOptimization.GeneralDeltaIP.DisplayTree
