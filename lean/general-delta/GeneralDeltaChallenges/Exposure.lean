import GeneralDeltaChallenges.Triangle

/-! # A chart with three exposed directions

The local coordinates of c388fcad589b5103. The three unsigned markers
are appended to an integral row presentation. Their representatives on
the original wing are allowed independent signs. The chart, exposure and
total unimodularity hypotheses are kept separate.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Exposure

open Binary Saturation Matrix

variable {κ : Type} {r : ℕ}

/-- The two coordinate vectors followed by their sum. -/
def triangle : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j => if j = i.castSucc ∨ j = 2 then 1 else 0

/-- Private rows above residual rows, with zero private entries on the markers. -/
def augmented (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ) :
    Matrix (Fin (r+2)) (κ ⊕ Fin 3) ℤ :=
  (fromBlocks A 0 T triangle).submatrix finSumFinEquiv.symm id

def stack (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ) :
    Matrix (Fin (r+2)) κ ℤ :=
  (augmented A T).submatrix id Sum.inl

/-- A private identity block with the two remaining rows cleared on it. -/
structure Chart (S P : Submodule ℚ (κ → ℚ)) (J : Fin r → κ)
    (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ) : Prop where
  sectionBasis : Cap.Presents A S
  identity : A.submatrix id J = 1
  cleared : ∀ i j, T i (J j) = 0
  projectionBasis : Cap.Presents (stack A T) P

def Exposes (T : Matrix (Fin 2) κ ℤ) (a : Fin 3 → κ) : Prop :=
  ∀ j, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, T i (a j) = s * triangle i j

/-- With exact reduction on the shore and a TU augmented chart, the
observed triangle gives a binary wing witness and a rational compression. -/
def FromChart : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι) {r : ℕ}
    (J : Fin r → X) (a : Fin 3 → X) (A : Matrix (Fin r) X ℤ) (T : Matrix (Fin 2) X ℤ),
    Chart (sectionSpace L X) (project L X) J A T → Exposes T a →
    (augmented A T).IsTotallyUnimodular →
    sectionSpace (modTwo L) X = modTwo (sectionSpace L X) →
    project (modTwo L) X = modTwo (project L X) →
    Two.Augmented (modTwo L) X J a ∧
    ∃ (η : Type) (_ : Fintype η) (M : Submodule ℚ (η → ℚ)),
      Minor L M ∧ Nat.card η ≤ Nat.card ↥(Xᶜ : Set ι) + 3 ∧ Expansion (modTwo M) (modTwo L)

end GroupOptimization.GeneralDeltaIP.Exposure
