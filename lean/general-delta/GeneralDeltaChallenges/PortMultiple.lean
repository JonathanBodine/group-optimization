import GeneralDeltaChallenges.PortIntegral

/-! # Independent triangular substitutions on disjoint blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {I : Type} {E : I → Type} {p : I → ℕ} {Y : Type} {t : ℕ}

/-- Private integral rows and a pair of channels into the same public row set.
An unused channel has zero reading and zero public column. -/
structure Part (E : Type) (p t : ℕ) where
  T : Matrix (Fin p) E ℤ
  a : E → ℤ
  b : E → ℤ
  u : Fin t → ℚ
  v : Fin t → ℚ

def Part.Good {E : Type} [Fintype E] {p : ℕ} (P : Part E p t) :=
  Given P.T P.a P.b P.u P.v ∧ linked (dual (Cap.rowSpace P.T))

abbrev Parts (E : I → Type) (p : I → ℕ) (t : ℕ) := ∀ i : I, Part (E i) (p i) t
abbrev Rows (p : I → ℕ) := Σ i, Fin (p i)

def privateRows (P : Parts E p t) : Matrix (Rows p) (Σ i, E i) ℚ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then (P i.1).T i.2 (h.symm ▸ j.2) else 0

def readings (P : Parts E p t) : Matrix (Fin t) (Σ i, E i) ℚ :=
  Matrix.of fun r j ↦
    let B := P j.1
    inject B.a B.b B.u B.v r j.2

def ports (P : Parts E p t) : Matrix (Fin t) (I × Fin 3) ℚ :=
  Matrix.of fun r j ↦ namedMatrix (P j.1).u (P j.1).v r j.2

def expanded (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  fromBlocks (readings P) C (privateRows P) 0

def compact (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  (ports P).fromCols C

def tail (i : I) (P : Parts E p t) :
    Parts (fun j : {j // j ≠ i} ↦ E j) (fun j ↦ p j) t := fun j ↦ P j

def attached (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  (namedMatrix (P i).u (P i).v).fromCols C

def Expose : Prop :=
  ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (P i).Good → magnitudes (expanded P C) = magnitudes (expanded (tail i P) (attached i P C))

def Peel : Prop :=
  ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    magnitudes (compact P C) = magnitudes (compact (tail i P) (attached i P C))

def Multiple : Prop :=
  ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (∀ i, (P i).Good) → magnitudes (expanded P C) = magnitudes (compact P C)

def MultipleSpectra : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (∀ i, (P i).Good) → LinearIndependent ℚ (compact P C).row →
    LinearIndependent ℚ (expanded P C).row ∧
    Cap.spectrum (Display.space (expanded P C)) = Cap.spectrum (Display.space (compact P C)) ∧
    Cap.rho (Display.space (expanded P C)) = Cap.rho (Display.space (compact P C))

end GroupOptimization.GeneralDeltaIP.PortMinor
