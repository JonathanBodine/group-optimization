import GeneralDeltaChallenges.DisplayUnit
import GeneralDeltaChallenges.DisplaySegment

/-! # Testing the two restrictions of each branch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def flags (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  let Y : Set (Fin n) := ↑X
  let a := exactSide (project L Y) (project W Y)
  let d := exactSide (sectionSpace L Y) (sectionSpace W Y)
  Value.pair (.bit (decide a)) (.bit (decide d))

def report (L : Rational n) (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) :=
  Value.vec k fun j ↦
    let X := branch S home j
    .pair (flags L W X) (flags L W Xᶜ)

def pivot (L : Rational n) (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) (v : Value) :=
  (∃ u : Fin b, ready L W S home u ∧ v = .pair (.bit false) (.idx u.val)) ∨
  ∃ (X : Finset (Fin n)) (p q : Bool), split L W X p q ∧
    v = .pair (.bit true) (.pair (.mask X) (.pair (.bit p) (.bit q)))

def ExactSideCode : Prop :=
  ∀ (D : ℕ) {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {A : ∀ i, RecoverRegular.Mat (n i)},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ BinaryCode.matrix (A i)) →
    (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
    BitData src (fun i ↦ .bit (decide (exactSide (Cap.rowSpace (H i)) (BinaryCode.space (A i)))))

def FlagsCode : Prop :=
  ∀ (D : ℕ) {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {X : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ SignTable.source (A i)) →
    BitData src (fun i ↦ .mask (X i)) →
    (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
    BitData src (fun i ↦ flags (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (X i))

def ReportCode : Prop :=
  ∀ (D : ℕ) {Ω : Type} {src : Ω → Value} {n r a b k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ SignTable.source (A i)) →
    BitData src (fun i ↦ (S i).encode) →
    (∀ i, Owns (S i) (home i)) → (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
    BitData src (fun i ↦ report (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (S i) (home i))

def PivotCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {L : ∀ i, Rational (n i)} {W : ∀ i, Space (n i)}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ (S i).encode) →
    SP E (fun i ↦ report (L i) (W i) (S i) (home i)) →
    (∀ i, Owns (S i) (home i)) → (∀ i j, cutOrder (W i) (↑(branch (S i) (home i) j)) ≤ 2) →
    ∃ y, SP E y ∧ ∀ i, pivot (L i) (W i) (S i) (home i) (y i)

end GroupOptimization.GeneralDeltaIP.DisplayTree
