import GeneralDeltaChallenges.PortMultiple
import TrimodularChallenges.Toolkit

/-! # Primitive circuits of a collection of independent blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

open Circuits

variable {I : Type} {E : I → Type} {p : I → ℕ} {Y : Type} {t : ℕ}

abbrev Labels (E : I → Type) (Y : Type) := (Σ i, E i) ⊕ Y

def own : Labels E Y → I ⊕ Y := Sum.map Sigma.fst id

def privateMat (P : Parts E p t) (Y : Type) : Matrix (Rows p) (Labels E Y) ℤ :=
  fromCols (Matrix.of fun i j ↦ if h : i.1 = j.1 then
    (P i.1).T i.2 (h.symm ▸ j.2) else 0) 0

def readingMat (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) := (readings P).fromCols C

def IntegralTU : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t), (∀ i, (P i).Good) →
    (privateMat P Y).IsTotallyUnimodular

def Across : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
    privateMat P Y *ᵥ z = 0 ↔
    ∀ i, (P i).T *ᵥ (fun j ↦ z (.inl ⟨i,j⟩)) = 0

def Isolated : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
    Circuit (null (privateMat P Y)) z →
    ∃ b, ∀ j, z j ≠ 0 → own j = b

def CircuitAtom : Prop :=
  ∀ {E R : Type} [Fintype E] (T : Matrix R E ℤ) (z : E → ℤ),
    Circuit (null T) z → atom (LinearMap.ker (T.map (Int.castRingHom ℚ)).mulVecLin)
      (fun j ↦ (z j : ℚ))

def Export : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
    ∀ b, (∀ j, z j ≠ 0 → own j = b) →
      let val := readingMat P C *ᵥ (fun j ↦ (z j : ℚ))
      match b with
      | .inl i => permits (Set.range (trio (P i).u (P i).v)) val
      | .inr y => permits {C.col y} val

def ExportGlobal : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
      permits (Set.range (compact P C).col) (readingMat P C *ᵥ (fun j ↦ (z j : ℚ)))

end GroupOptimization.GeneralDeltaIP.PortMinor
