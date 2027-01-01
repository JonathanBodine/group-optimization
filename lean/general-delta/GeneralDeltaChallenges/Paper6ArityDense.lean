import GeneralDeltaChallenges.Paper6ArityLabels

/-! # Theorem 6.3, arbitrary integral site rows before clearing

Extend the distinct-site list by assigning either sign to each unused
site and allowing the ground. This relaxes the hypothesis on circuit
images. Neither the matrix nor its physical labels are enlarged.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Matrix Function Polyhedra Binary PortMinor
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Dense (h t n : ℕ) where
  M : Mat ℤ h n
  P : Mat ℤ t n
  positive : Fin t → Bool

namespace Dense
variable {t p q : ℕ} (D : Dense p t q)

/-- Slot t is the ground. -/
def flag (s : Fin t → Bool) : Site t → Flag t :=
  Fin.lastCases none (fun j ↦ some (j,s j))

def data : Value :=
  .pair (RecoverRegular.capSource D.M)
    (.pair (.vec t fun j ↦ .bit (D.positive j)) (.integerMatrix D.P))

def raw : Raw p t q :=
  ⟨D.M,Matrix.of fun j e ↦ Stable.Box.act (D.positive j) (D.P j e)⟩

/-- A private circuit, scaled so that one entry is one, is primitive
for a TU matrix. Taking the endpoints equal also allows the zero image. -/
structure Coherent : Prop where
  tu : D.M.IsTotallyUnimodular
  images : ∀ x, PortSign.atom (PortMinor.dependencies (rat D.M)) x →
    (∃ e, x e = 1) → ∃ a b : Site t, rat D.P *ᵥ x =
      fun j ↦ (link (flag D.positive a) (flag D.positive b) j : ℚ)

variable {I Y : Type} {h n : I → ℕ}
    (A : ∀ i, Dense (h i) t (n i)) (F : Y → Flag t × Flag t)

def panel : Panel Y t h (fun _ ↦ t) n :=
  ⟨fun i ↦ (A i).raw,fun i ↦ flag (A i).positive,F⟩

variable [DecidableEq I]

/-- The given public rows, stacked above the block diagonal private
rows. The optional native columns have no private entries. -/
def matrix : Matrix (Fin t ⊕ PortMinor.Rows h) (Physical n Y) ℚ :=
  fromBlocks (Matrix.of fun j e ↦ rat (A e.1).P j e.2) (native F)
    (privateRows (panel A F).privatePart) 0

end Dense

def DenseCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {k t : Ω → ℕ}
    {h n : ∀ i, Fin (k i) → ℕ}
    {B : ∀ i j, Dense (h i j) (t i) (n i j)},
    BitData src (fun i ↦ .pair (.pair (.idx 1) (.rat 1)) (.vec (k i) fun j ↦ (B i j).data)) →
    BitData src (fun i ↦ .pair (.pair (.idx 1) (.rat 1)) (.vec (k i) fun j ↦ (B i j).raw.data))

def DenseInput : Prop := DenseCode ∧
  ∀ {I Y : Type} [DecidableEq I] {t : ℕ} {h n : I → ℕ}
    (A : ∀ i, Dense (h i) t (n i)) (F : Y → Flag t × Flag t),
    (∀ i, (A i).Coherent) → (∀ y, Legal (F y)) →
    LinearIndependent ℚ (Dense.matrix A F).row →
    (Dense.panel A F).matrix = Dense.matrix A F ∧ (Dense.panel A F).Ready

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
