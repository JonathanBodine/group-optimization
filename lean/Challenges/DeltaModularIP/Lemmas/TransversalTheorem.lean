module

public import Challenges.DeltaModularIP.Shared.Tests

/-!
# Appendix P. Proof of the transversal theorem

As in Section 14, rewards and costs are written on all finite sets. Only their values
on the indicated ring family matter. The indices of the secondary tests run over
`Fin n`, with n = r − 1. Thus n = 0 allows a primary test alone.
-/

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

/-- Proposition P.3. The primary test a has degree at most d. At the empty set every secondary
test is nonzero and a vanishes. On each member with positive reward on which all secondary
tests are nonzero, a equals one, as required in (P.3). -/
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

/-- Equation (P.5). The sum of the hᵢ is at most mb plus one copy of M − 𝔉(B ∩ S). -/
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

open Transversal

/-- Equation (P.1) (Deletion). Under the standing assumptions of Section P.1,
deleting X lowers the transversal number by at most the size of X. -/
theorem transversalAfterDeletion (E : Type) [Fintype E] [DecidableEq E]
    (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (hL : Reward L 𝔉) (X : Finset E) :
    τ (deletion L X) 𝔉 ≥ τ L 𝔉 - X.card := by
  sorry

/-- Equation (P.2) (Two inequalities). Under the standing assumptions of Section P.1,
bound the reward of the intersection using M, and of the union using the intersection. -/
theorem intersectionAndUnionRewards (E : Type) [Fintype E] [DecidableEq E]
    (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (hL : Reward L 𝔉)
    (X Y : Finset E) (hX : X ∈ L) (hY : Y ∈ L) :
    𝔉 (X ∩ Y) ≥ 𝔉 X + 𝔉 Y - M L 𝔉 ∧
    𝔉 (X ∪ Y) ≥ 𝔉 X + 𝔉 Y - 𝔉 (X ∩ Y) := by
  sorry

/-- Lemma P.1 (Classes of cheap sets). Over any field, the indicator of
each class at threshold t lies in the span of indicators at threshold 2t. -/
theorem classesOfCheapSets (𝒮 : Type) [Fintype 𝒮] [DecidableEq 𝒮]
    (𝒵 : Finset (Finset 𝒮)) (c : Finset 𝒮 → ℝ) (hc : Cost 𝒵 c)
    (t : ℝ) (ht : max (c ∅) (c univ) ≤ t) (𝕂 : Type*) [Field 𝕂] (x : 𝒮) :
    bits 𝕂 (cheapClass 𝒵 c t x) ∈
      Submodule.span 𝕂 (bits 𝕂 '' (↑(cheap 𝒵 c (2 * t)) : Set (Finset 𝒮))) := by
  sorry

/-- Lemma P.2 (Protecting a multilinear value). If T is nonzero on the full sets,
one point per coordinate suffices. For any tuple H with Hⱼ ∈ 𝒵ⱼ containing the
selected point in slot j, we can find submembers on which T is nonzero. Their
costs are at most three times the largest cost among the endpoints and the Hⱼ.
For d > 0 the finite suprema are maxima.
For d = 0 the unique empty tuple satisfies all coordinate conditions and retains
the given nonzero value of T. -/
theorem protectingAMultilinearValue (𝕂 : Type*) [Field 𝕂] (d : ℕ)
    (𝒮 : Fin d → Type) [∀ j, Fintype (𝒮 j)] [∀ j, DecidableEq (𝒮 j)]
    (T : (Π j, 𝒮 j → 𝕂) →ₘₗ[𝕂] 𝕂)
    (𝒵 : (j : Fin d) → Finset (Finset (𝒮 j))) (c : (j : Fin d) → Finset (𝒮 j) → ℝ)
    (hc : ∀ j, Cost (𝒵 j) (c j)) (hne : T (fun j ↦ bits 𝕂 (univ : Finset (𝒮 j))) ≠ 0) :
    let t₀ := ⨆ j, max (c j ∅) (c j univ)
    ∃ x : (j : Fin d) → 𝒮 j, ∀ H : (j : Fin d) → Finset (𝒮 j),
      (∀ j, H j ∈ 𝒵 j ∧ x j ∈ H j) →
      ∃ Z : (j : Fin d) → Finset (𝒮 j),
        (∀ j, Z j ∈ 𝒵 j ∧ Z j ⊆ H j ∧ c j (Z j) ≤ 3 * max t₀ (⨆ k, c k (H k))) ∧
        T (fun j ↦ bits 𝕂 (Z j)) ≠ 0 := by
  sorry

/-- Proposition P.3 (Primary test). For each primary degree d the transversal
number of admissible data is bounded in terms of d, the primes and the secondary
degrees alone. At the empty set the secondary tests pass and the primary test vanishes.
The primary test equals one on every positive-reward member passing all secondary tests. -/
theorem primaryTest (params : Parameters) (d : ℕ) :
    ∃ ϱ : ℕ, PrimaryBound params d ϱ := by
  sorry

/-- Lemma P.5 (Many blocks). For any bound ϱ at degree d − 1, start with the constants
of Lemma P.6. Iterating the recurrence in Section P.6 gives a threshold eₘ and a
removal constant qₘ for m pairwise disjoint admissible blocks. -/
theorem manyBlocks (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ϱ : ℕ) (ih : PrimaryBound params (d - 1) ϱ) (m : ℕ) (hm : 1 ≤ m) :
    let n := n₀ params d
    let e₁ := n + ϱ
    let q₁ := n + d.choose 2 + d
    let η := 6 * d + 2
    let step (bounds : ℕ × ℕ) (k : ℕ) :=
      let (e, q) := bounds
      ((q + 2) * e + k * d + e₁, η * (2 * k * (q + 1) + q + q₁ + 2) + q₁ + 1)
    -- Start with Lemma P.6 and pass from k to k + 1 blocks for k = 1, …, m − 1.
    let (e, q) := (List.range' 1 (m - 1)).foldl step (e₁, q₁)
    BlockBound params d m e q := by
  sorry

/-- Lemma P.6 (One block). For any bound ϱ at degree d − 1, take e₁ = n₀ + ϱ and
q₁ = n₀ + binom(d, 2) + d. Every admissible instance with τ ≥ e₁ has a set B ∈ L that
passes the secondary tests, has a(B) = 0 and contains one block admissible with constant q₁. -/
theorem oneBlock (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ϱ : ℕ) (ih : PrimaryBound params (d - 1) ϱ) :
    let n := n₀ params d
    BlockBound params d 1 (n + ϱ) (n + d.choose 2 + d) := by
  sorry

/-- Proof of Lemma P.6 (A maximal passing up-set). There are n < n₀ maximal omitted
profiles and 𝔉(B) ≥ −nM. Choosing one vertex of each such profile gives a set
that meets every minimal positive set not contained in B. -/
theorem maximalPassingUpSet (params : Parameters) (d : ℕ) (_hd : 1 ≤ d) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (hD : Admissible D d) :
    ∃ 𝒰, Maximal D.PassingUpSet 𝒰 ∧
      let B := D.classes 𝒰
      let U := D.minimalPositive.biUnion id
      let omitted := U.image D.profile \ 𝒰
      let tops := omitted.filter fun u ↦ ∀ w ∈ omitted, ¬ u ⊂ w
      B ∈ D.L ∧ tops.card < n₀ params d ∧ D.𝔉 B ≥ -(tops.card : ℝ) * M D.L D.𝔉 ∧
        ∃ X ⊆ U \ B, X.image D.profile = tops ∧ X.card = tops.card ∧
          (∀ v ∈ U, v ∉ B ↔ ∃ x ∈ X, D.profile v ⊆ D.profile x) ∧
          ∀ Q ∈ D.minimalPositive, ¬ Q ⊆ B → ¬ Disjoint Q X := by
  sorry

/-- Equation (P.4). For an antichain of d profiles in the passing up-set 𝒰,
the reduced coefficient equals the sum over one vertex of each profile. -/
theorem reducedCoeffEqTheta (params : Parameters) (d : ℕ) (hd : 1 ≤ d) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (hD : Admissible D d)
    (𝒰 : Finset (Finset (Finset E))) (h𝒰 : D.PassingUpSet 𝒰)
    (w : Fin d → Finset (Finset E)) (hw : ∀ j, w j ∈ 𝒰) (hinj : Function.Injective w)
    (hanti : Pairwise fun i j ↦ ¬ w i ⊂ w j) :
    D.reducedCoeff (D.classes 𝒰) (univ.image w) = D.θ w := by
  sorry

/-- Proof of Lemma P.6 (Degree reduction). Let n count the maximal omitted profiles
of the maximal passing up-set 𝒰. If τ > n + ϱ, some d-element antichain in 𝒰 has
nonzero top coefficient, and B = X(𝒰) admits a block with constant n + binom(d, 2) + d. -/
theorem oneBlockFromProfileCount (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ϱ : ℕ) (ih : PrimaryBound params (d - 1) ϱ) (E : Type) [Fintype E] [DecidableEq E]
    (D : TestData E params) (hD : Admissible D d)
    (𝒰 : Finset (Finset (Finset E))) (h𝒰 : Maximal D.PassingUpSet 𝒰) :
    let B := D.classes 𝒰
    let U := D.minimalPositive.biUnion id
    let omitted := U.image D.profile \ 𝒰
    let tops := omitted.filter fun u ↦ ∀ w ∈ omitted, ¬ u ⊂ w
    let n := tops.card
    n + ϱ < τ D.L D.𝔉 →
      (∃ w : Fin d → Finset (Finset E), (∀ j, w j ∈ 𝒰) ∧ Function.Injective w ∧
        (Pairwise fun i j ↦ ¬ w i ⊂ w j) ∧
        D.reducedCoeff B (univ.image w) = D.θ w ∧ D.θ w ≠ 0) ∧
      ∃ A : Fin 1 → Block E d, AdmissibleBlocks D B A (n + d.choose 2 + d) := by
  sorry

/-- Proof of Lemma P.6 (The block). In a passing up-set 𝒰, an antichain of d profiles
with θ ≠ 0 gives a block in B = X(𝒰) without any lower bound on τ. Each prescribed
removal leaves a member of L and lowers the reward by at most (binom(d, 2) + d) M. -/
theorem oneBlockFromAntichain (params : Parameters) (d : ℕ) (hd : 1 ≤ d) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (hD : Admissible D d)
    (𝒰 : Finset (Finset (Finset E))) (h𝒰 : D.PassingUpSet 𝒰)
    (w : Fin d → Finset (Finset E)) (hw : ∀ j, w j ∈ 𝒰) (hinj : Function.Injective w)
    (hanti : Pairwise fun i j ↦ ¬ w i ⊂ w j) (hθ : D.θ w ≠ 0) :
    let B := D.classes 𝒰
    ∃ A : Block E d, A.In B D.a ∧ ∀ Y, A.Prescribed Y →
      B \ Y ∈ D.L ∧ D.𝔉 (B \ Y) ≥ D.𝔉 B - ((d.choose 2 : ℝ) + d) * M D.L D.𝔉 := by
  sorry

/-- Lemma P.7 (Large rewards after deletion). In the setting of Section P.5,
let X attain the least maximum M among deletions with transversal number at
least e. If τ ≥ te + |X′|, some member avoiding X′ earns at least tM. -/
theorem largeRewardsAfterDeletion (params : Parameters) (d e : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X : Finset E)
    (setup : DeletionSetting D d e X) (t : ℕ) (ht : 1 ≤ t) (X' : Finset E)
    (hτ : t * e + X'.card ≤ τ D.L D.𝔉) :
    ∃ S ∈ deletion D.L X', D.𝔉 S ≥ t * M (deletion D.L X) D.𝔉 := by
  sorry

/-- Lemma P.8 (Shrinking the blocks). Assume the least-maximum deletion and
the m admissible blocks there from Section P.5. One vertex in each slot ensures
that every S ∈ ℒ avoiding them satisfies (P.5) and allows all slots to shrink
outside S with T nonzero. Every prescribed choice Yᵢ in the shrunken block i
is removable with c(Yᵢ) ≤ (6d + 2)(hᵢ + b), where b = (q + 1)M. -/
theorem shrinkingTheBlocks (params : Parameters) (d m e q : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    ∃ Ξ, OnePerSlot A Ξ ∧ ∀ S ∈ D.L, Disjoint S Ξ →
      SumBound D.𝔉 M b B S A ∧ ∃ Z, Shrunken D M b B S A Z := by
  sorry

/-- Equation (P.5) (Sum of removal costs). Under the hypotheses of Lemma P.8,
the chosen vertices ensure that the costs sum to at most mb + M − 𝔉(B ∩ S)
and the last difference is nonnegative. -/
theorem sumOfRemovalCosts (params : Parameters) (d m e q : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    ∃ Ξ, OnePerSlot A Ξ ∧ ∀ S ∈ D.L, Disjoint S Ξ →
      (∑ i, h D.𝔉 M B S A i) ≤ m * b + M - D.𝔉 (B ∩ S) ∧ M - D.𝔉 (B ∩ S) ≥ 0 := by
  sorry

/-- Equation (P.6) (Cost of a prescribed removal). For S and shrunken blocks as
in Lemma P.8 the union Y of the choices Yᵢ is removable. For every nonempty I
containing all indices i with Yᵢ ≠ ∅, we have
𝔉(B ∖ Y) = M − c(Y) ≥ M − (6d + 2) ∑ i ∈ I, (hᵢ + b). -/
theorem costOfPrescribedRemoval (params : Parameters) (d m e q : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) (hΞ : OnePerSlot A Ξ) (S : Finset E) (hS : S ∈ D.L)
    (havoid : Disjoint S Ξ) (Z : Fin m → Fin d → Finset E)
    (Y : Fin m → Finset E) (hY : ∀ i, ((A i).shrink S (Z i)).Prescribed (Y i)) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    let η : ℝ := 6 * d + 2
    Shrunken D M b B S A Z →
    let U := univ.biUnion Y
    Removable D.L B U ∧ ∀ I : Finset (Fin m), I.Nonempty → (∀ i, Y i ≠ ∅ → i ∈ I) →
      D.𝔉 (B \ U) = M - c D.𝔉 M B U ∧
        M - c D.𝔉 M B U ≥ M - η * ∑ i ∈ I, (h D.𝔉 M B S A i + b) := by
  sorry

/-- Lemma P.5, induction step in Section P.6. Use the m-block bound on the deletion
of least maximum and the one-block bound on the second instance. Gluing gives the
specified threshold and removal constant for m + 1 blocks. -/
theorem manyBlocksStep (params : Parameters) (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (e₁ q₁ e q : ℕ) (he₁ : 1 ≤ e₁) (he : 1 ≤ e)
    (base : BlockBound params d 1 e₁ q₁) (ih : BlockBound params d m e q) :
    let η := 6 * d + 2
    let eNext := (q + 2) * e + m * d + e₁
    let qNext := η * (2 * m * (q + 1) + q + q₁ + 2) + q₁ + 1
    BlockBound params d (m + 1) eNext qNext := by
  sorry

/-- Proof of Lemma P.5 (A second instance). Assume τ ≥ (q + 2)e + md + e₁ and
the given blocks in the deletion of least maximum. After deleting Ξ and charging
b on nonempty sets, the transversal number is at least e₁. -/
theorem secondInstanceTransversal (params : Parameters) (d m e q e₁ : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) (hΞ : OnePerSlot A Ξ)
    (hτ : (q + 2) * e + m * d + e₁ ≤ τ D.L D.𝔉) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    e₁ ≤ τ (deletion D.L Ξ) (fun U ↦ D.𝔉 U - (if U = ∅ then 0 else b)) := by
  sorry

/-- Proof of Lemma P.5 (Gluing). In the second instance, fixing the bits of B to one
collects the coefficients of I ∪ J for J ⊆ B at each I disjoint from B. Given one block
in S there and the estimates of Lemma P.8 for S, append the part of that block outside B
to the shrunken blocks. These m + 1 blocks in B ∪ S are admissible with constant qNext. -/
theorem glueBlocks (params : Parameters) (d m e q q₁ : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) (hΞ : OnePerSlot A Ξ) (S : Finset E) (C : Block E d)
    (Z : Fin m → Fin d → Finset E) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    let fixBits (p : ℕ) (a : Finset E → ZMod p) (I : Finset E) :=
      if Disjoint I B then ∑ J ∈ B.powerset, a (I ∪ J) else 0
    let D' : TestData E params :=
      { L := deletion D.L Ξ
        𝔉 := fun U ↦ D.𝔉 U - (if U = ∅ then 0 else b)
        a := fixBits params.p D.a
        P := fun i ↦ fixBits (params.primes i) (D.P i) }
    AdmissibleBlocks D' S (fun _ : Fin 1 ↦ C) q₁ →
    SumBound D.𝔉 M b B S A → Shrunken D M b B S A Z →
    let last : Block E d := ⟨C.O \ B, fun j ↦ C.slot j \ B⟩
    let blocks : Fin (m + 1) → Block E d := Fin.snoc (fun i ↦ (A i).shrink S (Z i)) last
    let qNext := (6 * d + 2) * (2 * m * (q + 1) + q + q₁ + 2) + q₁ + 1
    AdmissibleBlocks D (B ∪ S) blocks qNext := by
  sorry

end GroupOptimization.DeltaModularIP
