import GeneralDeltaChallenges.Paper6Spectrum

/-! # Theorem 11.3(iii). Minor sets on arbitrary unions of output components. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three.Region

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Gain.Reading Paper.S6

variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t m n u : ℕ}
    {P : Parts E p t} {B : (I × Fin 3) → Fin t → ℤ}

variable (P B)

/-- There are up to three links per block, with zero or duplicate
columns for unused slots. No extra native columns are needed. -/
structure Describes : Prop where
  good : ∀ i, (P i).Good
  simple : ∀ j, Simple (B j)
  chart : ∀ i j, ports P i j = (B j i : ℚ)
  full : LinearIndependent ℚ (compact P (0 : Matrix (Fin t) Empty ℚ)).row

/-- A restriction to whole components. A wing with no live endpoint can
be assigned to either part. -/
def Closed (B : (I × Fin 3) → Fin t → ℤ) (K : Finset I) (f : Fin u ↪ Fin t) :=
  ∀ j v, B j v ≠ 0 → (j.1 ∈ K ↔ v ∈ Set.range f)

def part (P : Parts E p t) (K : Finset I) (f : Fin u ↪ Fin t) :
    Parts (fun j : ↥K ↦ E j) (fun j ↦ p j) u :=
  fun j ↦ ⟨(P j).T,(P j).a,(P j).b,(P j).u ∘ f,(P j).v ∘ f⟩

def small (B : (I × Fin 3) → Fin t → ℤ) (K : Finset I) (f : Fin u ↪ Fin t)
    (j : ↥K × Fin 3) := B (j.1,j.2) ∘ f

def links (B : (I × Fin 3) → Fin t → ℤ) (g : Fin m ≃ ((I × Fin 3) ⊕ Empty)) :=
  Matrix.of fun j ↦ Sum.elim B Empty.elim (g j)

def rows (P : Parts E p t) := Display.space (expanded P (0 : Matrix (Fin t) Empty ℚ))

/-- The catalogue at a ground includes the unary columns of both
ungrounded endpoints. Negative digons count through the two distinct
constraints in the physical system. -/
def Formula (P : Parts E p t) (B : (I × Fin 3) → Fin t → ℤ) :=
  ∀ {m c : ℕ} (g : Fin m ≃ ((I × Fin 3) ⊕ Empty))
    (C : Fin c → Finset (Fin t)) (q : Fin c → ℕ),
    Signed.Components (links B g) C →
    (∀ i, Signed.Maximum (links B g) (C i) (q i)) →
    Cap.spectrum (rows P) =
      Signed.powers (∑ i, (q i - Signed.eta (links B g) (C i) (q i)))

def Each (P : Parts E p t) (B : (I × Fin 3) → Fin t → ℤ) :=
  Formula P B ∧ ∀ {u : ℕ} (K : Finset I) (f : Fin u ↪ Fin t),
    Closed B K f → Formula (part P K f) (small B K f)

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
