module

public import GroupOptimization.DeltaModularIP.Shared.Tests

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupOptimization.Positive Finset
open scoped Classical

namespace Transversal

variable {E : Type} [DecidableEq E] {d m : ℕ}

export SignedCycles (τ)

/-- Section P.1. The maximum of the reward on the finite nonempty family L. -/
def M (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) : ℝ :=
  sSup (𝔉 '' (↑L : Set (Finset E)))

/-- Equation (P.1). Deletion of X retains just the members of L avoiding X. -/
def deletion (L : Finset (Finset E)) (X : Finset E) : Finset (Finset E) :=
  L.filter fun S ↦ Disjoint S X

/-- Lemma P.1. The finite ring family contains both endpoints and its cost
is nonnegative and submodular. The full ground set is written as univ. -/
structure Cost [Fintype E] (𝒵 : Finset (Finset E)) (c : Finset E → ℝ) : Prop where
  ring : RingFamily 𝒵
  empty : ∅ ∈ 𝒵
  full : univ ∈ 𝒵
  nonneg : ∀ Z ∈ 𝒵, 0 ≤ c Z
  submodular : GroupSFM.SubmodularOn 𝒵 c

/-- Lemma P.1. The members of 𝒵 costing at most t. -/
def cheap (𝒵 : Finset (Finset E)) (c : Finset E → ℝ) (t : ℝ) :=
  𝒵.filter fun Z ↦ c Z ≤ t

/-- Lemma P.1. Points in the class of x agree with x on membership in every cheap set. -/
def cheapClass [Fintype E] (𝒵 : Finset (Finset E)) (c : Finset E → ℝ) (t : ℝ) (x : E) :=
  univ.filter fun y ↦ ∀ Z ∈ cheap 𝒵 c t, y ∈ Z ↔ x ∈ Z

/-- Proposition P.3. The fixed primary prime p, the other primes p₂,…,pᵣ
in order, and their degree bounds d₂,…,dᵣ. All r primes are distinct. -/
structure Parameters where
  p : ℕ
  n : ℕ
  primes : Fin n → ℕ
  degrees : Fin n → ℕ
  prime : p.Prime
  secondaryPrime : ∀ i, (primes i).Prime
  distinct : Function.Injective primes
  other : ∀ i, primes i ≠ p

/-- Proposition P.3. The family, reward, primary polynomial a and secondary
polynomials Pᵢ. Each polynomial stores the coefficient indexed by I ⊆ E. -/
structure TestData (E : Type) (params : Parameters) where
  L : Finset (Finset E)
  𝔉 : Finset E → ℝ
  a : Finset E → ZMod params.p
  P : (i : Fin params.n) → Finset E → ZMod (params.primes i)

variable {params : Parameters}

/-- Section P.3. Passing the secondary tests means that all their values are nonzero. -/
def TestData.Passes (D : TestData E params) (S : Finset E) : Prop :=
  ∀ i, value (D.P i) S ≠ 0

/-- Proposition P.3. Admissible data of degree d include both conditions of (P.3). -/
structure Admissible (D : TestData E params) (d : ℕ) : Prop where
  reward : Reward D.L D.𝔉
  primaryDegree : DegreeAtMost d D.a
  secondaryDegree : ∀ i, DegreeAtMost (params.degrees i) (D.P i)
  passesEmpty : D.Passes ∅
  vanishes : value D.a ∅ = 0
  detects : ∀ S ∈ D.L, 0 < D.𝔉 S → D.Passes S → value D.a S = 1

/-- Proposition P.3. A single bound ϱ works for every finite ground set and all
admissible data of degree d for the fixed primes and secondary degrees. -/
def PrimaryBound (params : Parameters) (d ϱ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (D : TestData E params),
    Admissible D d → τ D.L D.𝔉 ≤ ϱ

/-- Section P.3. T on slot indicators sums the coefficients c_{v₁,…,v_d}
over ordered tuples of distinct vertices, with vⱼ in slot j. -/
def T [Fintype E] {p : ℕ} (a : Finset E → ZMod p) (𝒪 : Fin d → Finset E) : ZMod p :=
  ∑ v ∈ (univ : Finset (Fin d → E)).filter
    (fun v ↦ Function.Injective v ∧ ∀ j, v j ∈ 𝒪 j), a (univ.image v)

/-- Definition P.4 (Blocks). The common part O and the d slots of a block. -/
structure Block (E : Type) (d : ℕ) where
  O : Finset E
  slot : Fin d → Finset E

/-- Definition P.4. The union of the common part and every slot. -/
def Block.whole (A : Block E d) : Finset E := A.O ∪ univ.biUnion A.slot

/-- Definition P.4. The parts are pairwise disjoint in B and T is nonzero on the slots. -/
def Block.In [Fintype E] {p : ℕ} (A : Block E d) (B : Finset E) (a : Finset E → ZMod p) : Prop :=
  A.whole ⊆ B ∧ (∀ j, Disjoint A.O (A.slot j)) ∧
    (Pairwise fun j k ↦ Disjoint (A.slot j) (A.slot k)) ∧ T a A.slot ≠ 0

/-- Definition P.4. A block contributes nothing, or its common part and any set of slots. -/
def Block.Prescribed (A : Block E d) (Y : Finset E) : Prop :=
  Y = ∅ ∨ ∃ J : Finset (Fin d), Y = A.O ∪ J.biUnion A.slot

/-- Definition P.4 (Blocks). B passes the secondary tests and has a(B) = 0.
The m blocks in B are disjoint and all simultaneous prescribed removals
leave a member of L with reward at least −q M(𝔉). -/
structure AdmissibleBlocks [Fintype E] (D : TestData E params) (B : Finset E)
    (A : Fin m → Block E d) (q : ℝ) : Prop where
  member : B ∈ D.L
  primary : value D.a B = 0
  secondary : D.Passes B
  blocks : ∀ i, (A i).In B D.a
  disjoint : Pairwise fun i j ↦ Disjoint (A i).whole (A j).whole
  removals : ∀ Y : Fin m → Finset E, (∀ i, (A i).Prescribed (Y i)) →
    let S := B \ univ.biUnion Y
    S ∈ D.L ∧ D.𝔉 S ≥ -q * M D.L D.𝔉

/-- Lemmas P.5 and P.6. At threshold e every admissible instance has
m pairwise disjoint blocks in a common set B. Both e and q here are the integer
constants used in the induction of Section P.6. -/
def BlockBound (params : Parameters) (d m e q : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (D : TestData E params),
    Admissible D d → e ≤ τ D.L D.𝔉 →
      ∃ (B : Finset E) (A : Fin m → Block E d), AdmissibleBlocks D B A q

/-- Lemma P.6. Use one polynomial per prime, with the primary prime first
and the largest of the primary and secondary degree bounds. -/
def n₀ (params : Parameters) (d : ℕ) : ℕ :=
  commonCubeLength (params.p :: List.ofFn params.primes) (max d (univ.sup params.degrees)) 1

/-- Proof of Lemma P.6. The minimal positive sets, as in Paper I, Section 3. -/
def TestData.minimalPositive (D : TestData E params) :=
  D.L.filter (CongruencySubmodular.Transversals.MinimalPositive D.L D.𝔉)

/-- Proof of Lemma P.6. The profile π(v) consists of the minimal positive sets containing v. -/
def TestData.profile (D : TestData E params) (v : E) :=
  D.minimalPositive.filter fun Q ↦ v ∈ Q

/-- Proof of Lemma P.6. X(𝒲) is the union of the classes in 𝒲 inside U*. -/
def TestData.classes (D : TestData E params) (𝒲 : Finset (Finset (Finset E))) :=
  (D.minimalPositive.biUnion id).filter fun v ↦ D.profile v ∈ 𝒲

/-- Proof of Lemma P.6. An up-set of occurring profiles whose classes together
give a set with primary value zero passing the secondary tests. -/
def TestData.PassingUpSet (D : TestData E params) (𝒲 : Finset (Finset (Finset E))) : Prop :=
  let occurring := (D.minimalPositive.biUnion id).image D.profile
  𝒲 ⊆ occurring ∧ (∀ u ∈ 𝒲, ∀ w ∈ occurring, u ⊆ w → w ∈ 𝒲) ∧
    value D.a (D.classes 𝒲) = 0 ∧ D.Passes (D.classes 𝒲)

/-- Equation (P.4). Keep just the minimal profiles in the product after replacing
each xᵥ by the bit of its profile. Larger profiles are redundant on up-sets. -/
def TestData.minimalProfiles (D : TestData E params) (I : Finset E) :=
  let U := I.image D.profile
  U.filter fun u ↦ ∀ w ∈ U, ¬ w ⊂ u

/-- Equation (P.4). The coefficient c̃ of 𝒜 collects all monomials supported
inside B which reduce to the antichain 𝒜. -/
def TestData.reducedCoeff (D : TestData E params) (B : Finset E)
    (𝒜 : Finset (Finset (Finset E))) : ZMod params.p :=
  ∑ I ∈ B.powerset.filter (fun I ↦ D.minimalProfiles I = 𝒜), D.a I

/-- Equation (P.4). For distinct profiles wⱼ, sum c_{v₁,…,v_d} over one vertex
from each class X({wⱼ}). -/
def TestData.θ [Fintype E] (D : TestData E params) (w : Fin d → Finset (Finset E)) :=
  ∑ v ∈ (univ : Finset (Fin d → E)).filter
    (fun v ↦ ∀ j, v j ∈ D.classes {w j}), D.a (univ.image v)

/-- Section P.5. X minimizes the maximum reward among deletions whose
transversal number is at least e. -/
def LeastMaximum (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (e : ℕ) (X : Finset E) : Prop :=
  e ≤ τ (deletion L X) 𝔉 ∧
    ∀ Y, e ≤ τ (deletion L Y) 𝔉 → M (deletion L X) 𝔉 ≤ M (deletion L Y) 𝔉

/-- Section P.5. A deletion restricts only the family, leaving the polynomials unchanged. -/
def TestData.delete (D : TestData E params) (X : Finset E) : TestData E params :=
  { D with L := deletion D.L X }

/-- Lemmas P.7 and P.8. The standing degree, threshold and choice of X in Section P.5. -/
structure DeletionSetting (D : TestData E params) (d e : ℕ) (X : Finset E) : Prop where
  degree : 1 ≤ d
  admissible : Admissible D d
  threshold : 1 ≤ e
  large : e ≤ τ D.L D.𝔉
  least : LeastMaximum D.L D.𝔉 e X

/-- Lemma P.8. Any threshold e ≥ 1 for the least-maximum deletion and any q ∈ ℕ
for which the m blocks are admissible there suffice. Lemma P.5 supplies eₘ and qₘ. -/
structure ShrinkSetting [Fintype E] (D : TestData E params) (e q : ℕ) (X B : Finset E)
    (A : Fin m → Block E d) : Prop extends DeletionSetting D d e X where
  count : 1 ≤ m
  blocks : AdmissibleBlocks (D.delete X) B A q

/-- Section P.5. A removable set lies in B and leaves a member of L. -/
def Removable (L : Finset (Finset E)) (B Y : Finset E) : Prop :=
  Y ⊆ B ∧ B \ Y ∈ L

/-- Section P.5. The cost c(Y) at the maximum M of the deletion. -/
def c (𝔉 : Finset E → ℝ) (M : ℝ) (B Y : Finset E) : ℝ := M - 𝔉 (B \ Y)

/-- Lemma P.8. The md vertices of Ξ include exactly one from each slot. -/
def OnePerSlot (A : Fin m → Block E d) (Ξ : Finset E) : Prop :=
  Ξ.card = m * d ∧ ∀ i j, (Ξ ∩ (A i).slot j).card = 1

/-- Lemma P.8. The charge hᵢ is the cost of removing Hᵢ, the part of block i outside S. -/
def h (𝔉 : Finset E → ℝ) (M : ℝ) (B S : Finset E) (A : Fin m → Block E d) (i : Fin m) :=
  c 𝔉 M B ((A i).whole \ S)

/-- Equation (P.5). The sum of the hᵢ pays for the intersection B ∩ S just once. -/
def SumBound (𝔉 : Finset E → ℝ) (M b : ℝ) (B S : Finset E) (A : Fin m → Block E d) : Prop :=
  (∑ i, h 𝔉 M B S A i) ≤ m * b + M - 𝔉 (B ∩ S) ∧ M - 𝔉 (B ∩ S) ≥ 0

/-- Lemma P.8. The common part becomes Oᵢ ∖ S and Z gives the new slots. -/
def Block.shrink (A : Block E d) (S : Finset E) (Z : Fin d → Finset E) : Block E d :=
  ⟨A.O \ S, Z⟩

/-- Lemma P.8. Shrinking keeps the form nonzero on every block. Every prescribed
choice in a single shrunken block is removable at cost at most η(hᵢ + b). -/
def Shrunken [Fintype E] (D : TestData E params) (M b : ℝ) (B S : Finset E)
    (A : Fin m → Block E d) (Z : Fin m → Fin d → Finset E) : Prop :=
  let η : ℝ := 6 * d + 2
  ∀ i, (∀ j, Z i j ⊆ (A i).slot j \ S) ∧ T D.a (Z i) ≠ 0 ∧
    ∀ Y, ((A i).shrink S (Z i)).Prescribed Y →
      Removable D.L B Y ∧ c D.𝔉 M B Y ≤ η * (h D.𝔉 M B S A i + b)

end Transversal

end GroupOptimization.DeltaModularIP
