import GeneralDeltaChallenges.Motions

/-!
# Local transfer tables after reserving arms

The tag records a quotient label and an integer value. Every allowed
transfer is ternary and balanced. Sums staying ternary preserve the
tags. A subgroup of motions, called high, is priced linearly. Its
bounded elements can accompany any single allowed transfer. There is
a load bound only for the other transfers.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Assembly StarRefinement
open scoped Classical

variable {G I : Type} [AddCommGroup G] {a : ℕ}

structure TransferTable (G : Type) [AddCommGroup G] where
  allow : Transfer → Tag G → Prop
  high : AddSubgroup Transfer
  price : Transfer →+ Tag G
  zero : allow 0 0
  trivial : ∀ a, allow 0 a → a = 0
  small : ∀ t a, allow t a → Tiny t
  balanced : ∀ t a, allow t a → t 0 + t 1 + t 2 = 0
  add : ∀ s t a b, allow s a → allow t b → Tiny (s+t) → allow (s+t) (a+b)
  pure : ∀ t ∈ high, Tiny t → allow t (price t)
  finite : ∀ t, Set.Finite {a | allow t a}

def TransferTable.Request (T : TransferTable G) (J : ℕ) (t : Transfer) (a : Tag G) : Prop :=
  ∃ s u b, T.allow s b ∧ u ∈ T.high ∧ Box J u ∧ t = s+u ∧ a = b + T.price u

structure Tables (I : Type) (a : ℕ) (G : Type) [AddCommGroup G] extends Slots I a where
  entry : I → TransferTable G
  fits : ∀ i t b, (entry i).allow t b → toSlots.Fits i t

namespace Tables

variable [Fintype I] (P : Tables I a G) (d : Display a)

def Rule (J : ℕ) : Prop :=
  ∀ (z : Fin a → ℤ) (τ : I → Tag G), Kernel d z →
    (∀ i, (P.entry i).Request J (P.read z i) (τ i)) →
    (∑ i, (τ i).1) = 0 → (∑ i, (τ i).2) = 0

def Estimate (p L b : ℕ) : Prop :=
  ∀ {H : Type} [Fintype H] (z : H → Fin a → ℤ) (τ : H → I → Tag G) (w : H → ℝ),
    (∀ h, Kernel d (z h)) →
    (∀ h i, (P.entry i).allow (P.read (z h) i) (τ h i)) →
    (∀ h, ¬ (p : ℤ) ∣ ∑ i, (τ h i).2) → (∀ h, 0 ≤ w h) →
    (∀ i, (∑ h, if P.read (z h) i ∈ (P.entry i).high then 0 else w h) ≤ (L : ℝ)) →
    (∑ h, w h) ≤ (b : ℝ)

end Tables

def TablePacking : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {I : Type} [Fintype I] {a : ℕ} (P : Tables I a G) (d : Display a),
      P.Shape d → P.Rule d J → P.Estimate d p L b

def GraphicTables : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {I : Type} [Fintype I] {a v : ℕ} (P : Tables I a G) (D : Graph v a),
      P.Shape (.graphic v D) → P.Rule (.graphic v D) J → P.Estimate (.graphic v D) p L b

def CographicTables : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {I : Type} [Fintype I] {a v : ℕ} (P : Tables I a G) (D : Graph v a),
      P.Shape (.cographic v D) → P.Rule (.cographic v D) J → P.Estimate (.cographic v D) p L b

def MatrixTables : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {I : Type} [Fintype I] {a r : ℕ} (P : Tables I a G) (A : Matrix (Fin r) (Fin a) ℤ),
      P.Shape (.matrix r A) → P.Rule (.matrix r A) J → P.Estimate (.matrix r A) p L b

def TableReduction : Prop := TablePacking → DevicePacking

def ThreeCases : Prop := GraphicTables → CographicTables → MatrixTables → TablePacking

end GroupOptimization.GeneralDeltaIP.Packing
