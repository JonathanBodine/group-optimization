import TrimodularIP.Positive.Triple

/-!
# Local site interfaces used in Lemma 10.3

The charts are coordinate faces of the original space, with all fixed
coordinates retained as zeros. Each claim is a specialization of an
earlier statement to H = 3 Fⱼ. Repetitions in a triple of centered rows
are encoded by integer multiplicities.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}


def Lift (D : Matrix ι (Fin n) ℤ) (S : Set ι) (I : Finset ι) (i : ι)
    (q : Fin n → ℤ) : Prop :=
  PositionRay D q ∧ On D S (realVec q) ∧
    ∀ k ∈ I, (realMat D *ᵥ realVec q) k = if k = i then 1 else 0

/-- H1 with a designated loose row supplying the character.
Each site has a lift, so the site rows are automatically independent. -/
structure Local (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (j : κ) (S : Set ι) (I : Finset ι) : Prop where
  rows : MassRows D F γ
  lifts : ∀ i ∈ I, ∃ q, Lift D S I i q
  eq : ∀ x, On D S x → gain F j x = sumAt D I x

def NoTwo (D : Matrix ι (Fin n) ℤ) (S : Set ι) (I : Finset ι) :=
  ∀ q, PositionRay D q → On D S (realVec q) → sumAt D I (realVec q) ≠ 2

def Free (D : Matrix ι (Fin n) ℤ) (S : Set ι) (I : Finset ι) (f : (Fin n → ℝ) → ℝ) :=
  ∀ y, On D S y → 0 ≤ realMat D *ᵥ y → sumAt D I y = 0 → 0 ≤ f y

def Single (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (i k : ι) : Prop :=
  ∃ a : κ, Free D S I (fun y ↦ -(F *ᵥ y) a) ∧
    ∀ l, l = i ∨ l = k → ∀ q, Lift D S I l q → -(F *ᵥ realVec q) a = 2/3

def Hit (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I U : Finset ι) : Prop :=
  U ⊆ I ∧ ∃ a : κ, ∀ y, On D S y → 0 ≤ realMat D *ᵥ y →
    sumAt D U y - sumAt D I y / 3 ≤ -(F *ᵥ y) a

def PositiveAt (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (m : κ → ℤ) (i : ι) : Prop :=
  ∀ q, Lift D S I i q → 1 ≤ phi F m (realVec q)

def SumCert (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (m : κ → ℤ) : Prop :=
  0 ≤ m ∧ (∑ i, m i) = 3 ∧ Free D S I (phi F m)

/-- Earlier site facts, all before §10. No packing, loss, tangent
cone, vertex or extraction is part of these assumptions. -/
structure SiteFacts : Prop where
  /-- Projection after the fiber claim, and the six hit sets claim, in
  the special case of a complete graph of single-row certificates. -/
  six : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {S : Set ι} {I : Finset ι},
    Local D F γ j S I → NoTwo D S I → 2 ≤ I.card →
    (∀ i ∈ I, ∀ k ∈ I, i ≠ k → Single D F S I i k) →
    ∃ U : Fin 6 → Finset ι, (∀ a, Hit D F S I (U a)) ∧ ∀ i ∈ I, ∃ a, i ∈ U a
  /-- Lemma on masks (c), specialized to the unit minimum consequence. -/
  masks : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {S : Set ι} {I : Finset ι}
    {m : κ → ℤ}, Local D F γ j S I → NoTwo D S I → SumCert D F S I m →
    (∃ i ∈ I, ∃ k ∈ I, i ≠ k ∧ PositiveAt D F S I m i ∧
      PositiveAt D F S I m k ∧ ¬ Single D F S I i k) →
    ∀ i ∈ I, ∀ k ∈ I, i ≠ k → PositiveAt D F S I m i → PositiveAt D F S I m k →
      ∃ q, Lift D S I i q ∧ phi F m (realVec q) = 1
  /-- Strict gap claim, specialized to equal unit minima of one.
  A triple sum with those minima certifies every pair in the triple. -/
  gap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {S : Set ι} {I : Finset ι}
    {m : κ → ℤ}, Local D F γ j S I → NoTwo D S I → SumCert D F S I m →
    (∀ i ∈ I, PositiveAt D F S I m i ∧ ∃ q, Lift D S I i q ∧ phi F m (realVec q) = 1) →
    ∀ q, PositionRay D q → On D S (realVec q) → sumAt D I (realVec q) = 3 →
      ∃ r, PositionRay D r ∧ On D S (realVec r) ∧
        sumAt D I (realVec r) = 3 ∧ phi F m (realVec r) ≤ 2

end GroupOptimization.TrimodularIP.Positive
