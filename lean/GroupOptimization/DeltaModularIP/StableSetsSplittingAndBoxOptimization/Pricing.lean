module

public import Challenges.DeltaModularIP.Shared.PackingGains
public import Challenges.DeltaModularIP.Shared.StableSets
public import Challenges.DeltaModularIP.Shared.SumTrees
public import GroupOptimization.DeltaModularIP.Shared.Tests

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix
open Polyhedra (intVec)
open Circuits (realMat)
open scoped Classical symmDiff
open StableBox (AritySum SupermodularOn Piece OddPackingAtMost weight Readings Placement Link
  IsLink linkGraph ComponentPacking IsReading)

namespace StableBoxApp

variable {n m t : ℕ} {E G : Type}

/-! ## Appendix Q.1. Simultaneous lists of stable sets -/

/-- Appendix Q.1, “Local blocking”. A positive constant c_* satisfies the blocking property
of Lemma 15.1 for every group of order at most g and every sum ψ of ν-ary terms.
If every positive member of ℒ changes the label, at most c_* elements meet them all. -/
def BlockingBound (g ν cStar : ℕ) : Prop :=
  1 ≤ cStar ∧ ∀ {E G : Type} [Fintype E] [AddCommGroup G] [Fintype G],
    Fintype.card G ≤ g → ∀ ψ : Finset E → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
    StableBox.BlocksPositiveSets ψ cStar

/-- Appendix Q.1. The perturbed profits p′ break ties in the given vertex order.
The paper's v₁,…,vₙ are numbered from zero, so the exponent i − 1 is i.val. -/
def perturbedProfit (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  2 ^ n * p i + 2 ^ i.val

/-- Appendix Q.1, local blocking. Y is the unique p′-optimum of the query (ψ, r). -/
def UniqueOptimum (H : SimpleGraph (Fin n)) (p' : Fin n → ℤ)
    (ψ : Finset (Fin n) → G) (r : G) (Y : Finset (Fin n)) : Prop :=
  H.IsIndepSet Y ∧ ψ Y = r ∧
    ∀ X : Finset (Fin n), H.IsIndepSet X → ψ X = r → X ≠ Y →
      weight p' X < weight p' Y

/-- Appendix Q.1. The gain f(X) from flipping X at Y. -/
def flipGain (p' : Fin n → ℤ) (Y X : Finset (Fin n)) : ℤ :=
  weight p' (X \ Y) - weight p' (X ∩ Y)

/-- Appendix Q.1. A closed flip contains every neighbor in Y of each vertex it adds. -/
def ClosedFlip (H : SimpleGraph (Fin n)) (Y X : Finset (Fin n)) : Prop :=
  ∀ i ∈ Y, ∀ j ∉ Y, H.Adj i j → j ∈ X → i ∈ X

/-- Appendix Q.1, pricing. 𝓜(J) is the largest gain over closed sets avoiding the pins J.
The empty set is always available. -/
def 𝓜 (H : SimpleGraph (Fin n)) (p' : Fin n → ℤ) (Y J : Finset (Fin n)) : ℤ :=
  (Finset.univ.filter fun X ↦ ClosedFlip H Y X ∧ Disjoint X J).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ClosedFlip]⟩⟩ (flipGain p' Y)

/-- Appendix Q.1, pricing. I(π) maximizes priced profit over all stable sets S.
A vertex incurs its price exactly when S and Y disagree there. The prices are
rational since the drops are integral and η is a ratio of integers. -/
def I (H : SimpleGraph (Fin n)) (p' : Fin n → ℤ) (Y : Finset (Fin n)) (π : Fin n → ℚ) : ℚ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦ H.IsIndepSet S).sup'
    ⟨∅, by
      -- The private simplification lemma is part of the value of this definition.
      -- Use the same auxiliary name in the two presentations of the price.
      run_tac
        let gen ← Lean.getDeclNGen
        let base := Lean.mkPrivateNameCore
          `Challenges.DeltaModularIP.Lemmas.StableSetsSplittingAndBoxOptimization gen.namePrefix
        Lean.setDeclNGen { gen with namePrefix := base }
        Lean.Elab.Tactic.evalTactic (← `(tactic| simp [SimpleGraph.isIndepSet_iff]))
        Lean.setDeclNGen { (← Lean.getDeclNGen) with namePrefix := gen.namePrefix }⟩ fun S ↦
      (weight p' S : ℚ) - ∑ i ∈ S ∆ Y, π i

/-! ## Appendix Q.2. Two-variable systems with group-valued labels -/

/-- Appendix Q.2, a common box. Standing assumptions of the proof of Theorem 15.4
at Claims 1 and 2. The vertex x* maximizes c on 𝒬. Among the optimal integral
points of label r, x minimizes the ℓ₁ distance to x*. -/
structure CommonBox [AddCommGroup G] [Fintype G] (q g ν : ℕ)
    (R : Readings n m) (c : Fin n → ℤ) (ψ : (Fin n → ℤ) → G) (r : G)
    (xStar : Fin n → ℝ) (x : Fin n → ℤ) : Prop where
  groupBound : 1 ≤ g
  arity : 1 ≤ ν
  bounded : Bornology.IsBounded R.Q
  -- Fin.elim0 supplies no tables, leaving precisely the pair readings as edges.
  packing : ComponentPacking (linkGraph R.A Fin.elim0) q
  order : Fintype.card G ≤ g
  query : R.labels ν ψ
  vertex : xStar ∈ R.Q.extremePoints ℝ
  maximum : IsMaxOn (fun y ↦ intVec ℝ c ⬝ᵥ y) R.Q xStar
  feasible : intVec ℝ x ∈ R.Q
  target : ψ x = r
  optimal : ∀ y, intVec ℝ y ∈ R.Q → ψ y = r → c ⬝ᵥ y ≤ c ⬝ᵥ x
  nearest : ∀ y, intVec ℝ y ∈ R.Q → ψ y = r → c ⬝ᵥ y = c ⬝ᵥ x →
    (∑ i, |(x i : ℝ) - xStar i|) ≤ ∑ i, |(y i : ℝ) - xStar i|

/-- Appendix Q.2. Integer levels 1 ≤ j ≤ maxᵢ |aᵢ|. Taking the maximum of
the floors also gives an empty level set when there are no coordinates. -/
def levels (a : Fin n → ℝ) : Finset ℕ :=
  Finset.Icc 1 (Finset.univ.sup fun i ↦ ⌊|a i|⌋₊)

/-- Appendix Q.2, a common box. At level j, vʲ keeps the sign of aᵢ where
|aᵢ| ≥ j and vanishes elsewhere. Different levels may give the same vector. -/
def signedThreshold (a : Fin n → ℝ) (j : ℕ) (i : Fin n) : ℤ :=
  if (j : ℝ) ≤ |a i| then (SignType.sign (a i) : ℤ) else 0

end StableBoxApp

end GroupOptimization.DeltaModularIP
