module

public import TrimodularChallenges.Recoloring
public import Challenges.GroupConstrainedIP.Relaxation
public import GroupOptimization.Circuits.Decomposition

/-!
# Lemma 2.1 · TU-kernel toolkit

Projection sets the discarded coordinates to zero. This convention
preserves the original indexing even for a projection onto the empty
set. The timed part uses fraction arrays from Paper II.
-/

@[expose] public section
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Function Matrix IP Polyhedra GroupConstrainedIP GroupSFM.Machine
open Recoloring (eraseOn restricted)
open scoped Classical

namespace KernelFacts

variable {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ))

def TU : Prop :=
  ∃ (ρ : Type) (_ : Fintype ρ) (T : Matrix ρ ι ℤ), T.IsTotallyUnimodular ∧ null T = V

def CoordinateBasis (B : Set ι) : Prop :=
  Bijective (fun (v : V) (j : B) ↦ v.val j.val)

def Parametrizes (B : Set ι) (D : Matrix ι B ℤ) : Prop :=
  D.IsTotallyUnimodular ∧ columns D = V ∧ D.submatrix (Subtype.val : B → ι) id = 1 ∧
    (∀ j, Circuit V (D.col j)) ∧ ∀ x ∈ V, realMat D *ᵥ (fun i ↦ x i.val) = x

/-- Part (a). The two values of signed give the unrestricted minimum
and the minimum within the closed orthant of a prescribed representation. -/
def BasisAndForms : Prop :=
  (∀ B, CoordinateBasis V B → ∃ D, Parametrizes V B D) ∧
  (∀ q, Circuit V q → (∀ i, |q i| ≤ 1) ∧
    ∃ (B : Set ι) (D : Matrix ι B ℤ) (j : B), CoordinateBasis V B ∧
      Parametrizes V B D ∧ (q = D.col j ∨ q = -D.col j)) ∧
  ∀ (x a : ι → ℝ), 0 ≤ x →
    (∀ z : ι → ℤ, realVec z ∈ V → ∃ k : ℤ, a ⬝ᵥ realVec z = k) →
    ∀ signed : Bool, ∃ w : ι → ℤ,
      (signed = true → Conforms (realVec w) a) ∧
      (∀ v ∈ V, realVec w ⬝ᵥ v = a ⬝ᵥ v) ∧
      (∀ u : ι → ℝ, support u ⊆ support w → (∀ v ∈ V, u ⬝ᵥ v = 0) → u = 0) ∧
      ∀ q : ι → ℝ, (signed = true → Conforms q a) →
        (∀ v ∈ V, q ⬝ᵥ v = a ⬝ᵥ v) → (∑ i, |(w i : ℝ)| * x i) ≤ ∑ i, |q i| * x i

/-- Part (b). One linear section per coordinate basis of the restricted kernel. -/
def Sections : Prop :=
  ∀ S : Set ι,
    let P := V.map (eraseOn S)
    TU (restricted V S) ∧ TU P ∧
    ∀ B : Set ι, CoordinateBasis (restricted V S) B →
      ∃ L : P →ₗ[ℝ] V,
        (∀ x : P, eraseOn S (L x).val = x.val ∧ ∀ i ∈ B, (L x).val i = 0) ∧
        (∀ q : ι → ℤ, ∀ hq : realVec q ∈ P, ∃ r, (L ⟨realVec q,hq⟩).val = realVec r) ∧
        ∀ q, ∀ hq : Circuit P q, ∃ r, Circuit V r ∧
          (L ⟨realVec q,hq.elementary.mem⟩).val = realVec r

/-- Part (c). The existing Decomposes predicate requires strictly positive
coefficients, conformality, and at most dim V terms. -/
def ConformalSums : Prop :=
  (∀ x ∈ V, ∃ l, Decomposes V x l) ∧
  (∀ z : ι → ℤ, realVec z ∈ V → ∃ l, Decomposes V (realVec z) l ∧
    ∀ t ∈ l, ∃ n : ℕ, 0 < n ∧ t.weight = n) ∧
  ∀ x ∈ V, 0 ≤ x → ∀ z : ι → ℤ,
    z ∈ AddSubgroup.closure {q | Circuit V q ∧ 0 ≤ q ∧ support q ⊆ support x} ↔
      realVec z ∈ V ∧ support z ⊆ support x

/-- Part (d). The same projected circuit has lifts of both signs. -/
def SignedLifts : Prop :=
  ∀ x ∈ V, 0 ≤ x → ∀ q, Circuit (V.map (eraseOn (support x))) q →
    (∃ a, Circuit V a ∧ (∀ i ∉ support x, a i = q i) ∧ ∀ i ∈ support x, 0 ≤ a i) ∧
    (∃ b, Circuit V b ∧ (∀ i ∉ support x, b i = q i) ∧ ∀ i ∈ support x, b i ≤ 0)

def block (S : Set ι) (i : ι) : Set ι :=
  {j | Relation.EqvGen (fun u v ↦ u ∉ S ∧ v ∈ S ∧
    ∃ q, Circuit V q ∧ q u ≠ 0 ∧ q v ≠ 0 ∧ support q ⊆ insert u S) i j}

def Connected : Prop :=
  ∀ i j, (∃ z ∈ V, z i ≠ 0) → (∃ z ∈ V, z j ≠ 0) →
    ∃ q, Circuit V q ∧ q i ≠ 0 ∧ q j ≠ 0

def FormSplitting : Prop :=
  ∀ f : (ι → ℝ) →ₗ[ℝ] ℝ, (∃ x ∈ V, f x ≠ 0) →
    (∀ g : (ι → ℝ) →ₗ[ℝ] ℝ, (∃ x ∈ V, g x ≠ 0) →
      ∃ q, Circuit V q ∧ f (realVec q) ≠ 0 ∧ g (realVec q) ≠ 0) ∧
    (∀ q, Circuit V q → f (realVec q) = 0 →
      ∃ u v, Circuit V u ∧ Circuit V v ∧ f (realVec u) ≠ 0 ∧ f (realVec v) ≠ 0 ∧ q = u + v) ∧
    ∀ z, realVec z ∈ V ↔ z ∈ AddSubgroup.closure {q | Circuit V q ∧ f (realVec q) ≠ 0}

/-- Part (e). Deleting any union of graph components preserves the kernel.
Both this projection and its complement give the direct sum decomposition. -/
def Components {ρ : Type} (T : Matrix ρ ι ℤ) : Prop :=
  (∀ i, ∃ x ∈ null T, x i ≠ 0) →
  ∀ S : Set ι, LinearIndependent ℝ ((realMat T).col ∘ (Subtype.val : S → ι)) →
    columns (T.submatrix id (Subtype.val : S → ι)) = columns T →
    (∀ U : Set ι, (∀ i ∈ U, block (null T) S i ⊆ U) →
      ∀ x ∈ null T, eraseOn U x ∈ null T) ∧
    ∀ i,
      let A := block (null T) S i
      let W := restricted (null T) A
      A = {j | ∃ q, Circuit (null T) q ∧ q i ≠ 0 ∧ q j ≠ 0} ∧
        TU W ∧ Connected W ∧ FormSplitting W

/-- Computational clause of (c). Pairs with coefficient and row zero
are padding. Integral inputs receive integral weights. -/
def RationalDecomposition : Prop :=
  ∃ (program : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (x : Fractions n),
    T.IsTotallyUnimodular → overQ T *ᵥ x.val = 0 →
    Runs program d e (m+n) (.pair (.integerMatrix T) (.fractions x)) (fun out ↦
      (∃ (Q : Mat ℤ n n) (w : Fractions n), out = .pair (.integerMatrix Q) (.fractions w) ∧
        (∑ i, w.val i • intVec ℚ (Q i)) = x.val ∧
        ∀ i, (w.val i = 0 ∧ Q i = 0) ∨ (0 < w.val i ∧ Circuit (null T) (Q i) ∧
          Conforms (realVec (Q i)) (fun j ↦ (x.val j : ℝ)))) ∧
      ∀ z : Vec ℤ n, x.val = intVec ℚ z →
        ∃ (Q : Mat ℤ n n) (w : Fractions n) (a : Vec ℤ n),
          out = .pair (.integerMatrix Q) (.fractions w) ∧ w.val = intVec ℚ a ∧
          (∑ i, a i • Q i) = z ∧
          ∀ i, (a i = 0 ∧ Q i = 0) ∨
            (0 < a i ∧ Circuit (null T) (Q i) ∧ Conforms (realVec (Q i)) (realVec z)))

end KernelFacts

open KernelFacts

def KernelToolkit : Prop :=
  (∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] (T : Matrix ρ ι ℤ), T.IsTotallyUnimodular →
    let V := null T
    BasisAndForms V ∧ Sections V ∧ ConformalSums V ∧ SignedLifts V ∧
      Components T ∧ (Connected V → FormSplitting V)) ∧
  RationalDecomposition

end GroupOptimization.TrimodularIP
