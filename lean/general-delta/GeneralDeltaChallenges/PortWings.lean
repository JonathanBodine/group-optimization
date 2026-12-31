import GeneralDeltaChallenges.PortLinks
import GeneralDeltaChallenges.PortExport

/-! # Putting a signed substitution in the private-block model -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset Matrix Module Function
open GroupOptimization.GeneralDeltaIP.Flow Gain.Reading
open scoped Classical

open Circuits PortMinor

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t N : ℕ}

/-- Transfer to the numbered matrix API is independent of the block decomposition. -/
structure Local {J R L : Type} [Fintype L] (π : L → J)
    (M : Matrix R L ℤ) (P : Matrix (Fin t) L ℤ) (links : Set (Dart (Fin t))) where
  sites : J → Finset (Fin t)
  polarity : J → Fin t → ℤ
  tu : M.IsTotallyUnimodular
  split : ∀ z : L → ℤ, M *ᵥ z = 0 → ∀ b, M *ᵥ (fun j ↦ if π j = b then z j else 0) = 0
  arity : ∀ b, (sites b).card ≤ 3
  signs : ∀ b, Signs (polarity b)
  exports : ∀ z, Circuit (null M) z → ∀ b, (∀ j, z j ≠ 0 → π j = b) →
    place (sites b) (polarity b) (P *ᵥ z) ∧ Allowed links (P *ᵥ z)

def Number : Prop :=
  ∀ {J R L : Type} [Fintype L] {t h n : ℕ} (π : L → J)
    (M : Matrix R L ℤ) (P : Matrix (Fin t) L ℤ) (links : Set (Dart (Fin t))),
    Local π M P links → ∀ (e : Fin h ≃ R) (d : Fin n ≃ L),
    ∃ D : Wings J (M.submatrix e d) (P.submatrix id d), D.links = links

def shows (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) (A : Matrix (Fin N) (Fin t) ℤ)
    (σ : ((I × Fin 3) ⊕ Y) → Fin N) :=
  ∀ i j, compact P C i j = (A (σ j) i : ℚ)

def expand (P : Parts E p t) (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N) :
    Matrix (Fin t) (Labels E Y) ℤ :=
  Matrix.of fun r ↦ Sum.elim (fun j ↦
    A (σ (.inl (j.1,0))) r * (P j.1).a j.2 + A (σ (.inl (j.1,1))) r * (P j.1).b j.2)
    (fun y ↦ A (σ (.inr y)) r)

def Realize : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t N : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
    (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N),
    shows P C A σ → (∀ i, (P i).Good) → (∀ e, Simple (A e)) →
    (expand P A σ).map (Int.castRingHom ℚ) = readingMat P C ∧
      Nonempty (Local own (privateMat P Y) (expand P A σ) (links A))

def Represent : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t N : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
    (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N) {q n : ℕ} (d : Fin n ≃ Labels E Y),
    shows P C A σ → (∀ i, (P i).Good) → (∀ e, Simple (A e)) →
    Stable.Clause.Packing (physical A) q →
    WingFamily q n (Display.space ((expanded P C).submatrix id d))

end GroupOptimization.GeneralDeltaIP.PortLinks
