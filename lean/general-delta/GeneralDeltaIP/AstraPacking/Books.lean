import GeneralDeltaChallenges.AstraPackingWords
import GeneralDeltaChallenges.TransferTables

/-! # At a sink large transfers need only be available in one direction -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing Assembly StarRefinement

structure Page (G : Type) [AddCommGroup G] where
  allow : Transfer → G → Prop
  high : Set Transfer
  price : Transfer →+ G
  zero : allow 0 0
  trivial : ∀ a, allow 0 a → a = 0
  free : (0 : Transfer) ∈ high
  small : ∀ t a, allow t a → Tiny t
  balanced : ∀ t a, allow t a → t 0 + t 1 + t 2 = 0
  add : ∀ s t a b, allow s a → allow t b → Tiny (s+t) → allow (s+t) (a+b)
  unique : ∀ t ∈ high, ∀ a, allow t a → a = price t

variable {I : Type} {a : ℕ}

/-- A low request (possibly zero) and at most J high requests. -/
def Page.Request (T : Page G) (J : ℕ) (t : Transfer) (g : G) : Prop :=
  ∃ (s : Transfer) (b : G), T.allow s b ∧
    ∃ (E : Type) (_ : Fintype E) (U : Finset E) (x : E → Transfer) (y : E → G),
      U.card ≤ J ∧ (∀ e ∈ U, T.allow (x e) (y e)) ∧ (∀ e ∈ U, x e ∈ T.high) ∧
      t = s + ∑ e ∈ U, x e ∧ g = b + ∑ e ∈ U, y e

structure Book (I : Type) (a : ℕ) (G : Type) [AddCommGroup G] extends Slots I a where
  entry : I → Page G
  fits : ∀ i t b, (entry i).allow t b → toSlots.Fits i t

namespace Book

variable [Fintype I] (P : Book I a G) (d : Display a)

def Rule (J : ℕ) (S : Set G) : Prop :=
  ∀ (z : Fin a → ℤ) (τ : I → G), Kernel d z →
    (∀ i, (P.entry i).Request J (P.read z i) (τ i)) → (∑ i, τ i) ∈ S

def Estimate (H : AddSubgroup G) (L b : ℕ) : Prop :=
  ∀ {R : Type} [Fintype R] (z : R → Fin a → ℤ) (τ : R → I → G) (w : R → ℝ),
    (∀ h, Kernel d (z h)) →
    (∀ h i, (P.entry i).allow (P.read (z h) i) (τ h i)) →
    (∀ h, (∑ i, τ h i) ∉ H) → (∀ h, 0 ≤ w h) →
    (∀ i, (∑ h, if P.read (z h) i ∈ (P.entry i).high then 0 else w h) ≤ (L : ℝ)) →
    (∑ h, w h) ≤ (b : ℝ)

end Book

def GraphicBooks : Prop :=
  ∀ q : ℕ, ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
    ∀ {I : Type} [Fintype I] {a v : ℕ} (P : Book I a G) (D : Graph v a),
      P.Shape (.graphic v D) → P.Rule (.graphic v D) J S →
      P.Estimate (.graphic v D) H L b

def CographicBooks : Prop :=
  ∀ q : ℕ, ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
    ∀ {I : Type} [Fintype I] {a v : ℕ} (P : Book I a G) (D : Graph v a),
      P.Shape (.cographic v D) → P.Rule (.cographic v D) J S →
      P.Estimate (.cographic v D) H L b

def MatrixBooks : Prop :=
  ∀ q : ℕ, ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
    ∀ {I : Type} [Fintype I] {a v : ℕ} (P : Book I a G) (D : Matrix (Fin v) (Fin a) ℤ),
      P.Shape (.matrix v D) → P.Rule (.matrix v D) J S →
      P.Estimate (.matrix v D) H L b

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
