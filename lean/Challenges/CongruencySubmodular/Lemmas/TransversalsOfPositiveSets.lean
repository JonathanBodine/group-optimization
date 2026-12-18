module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Section 3. Transversals of positive sets
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM

open scoped Classical Pointwise

open Transversals

/-- Lemma 3.1 (Unions of minimal positive sets). Each union belongs to L,
maximizes F among its submembers and has positive value whenever nonempty. -/
theorem unionsOfMinimalPositiveSets (V : Type) [DecidableEq V] [Fintype V]
    (L : Finset (Finset V)) (hL : RingFamily L) (h0 : ∅ ∈ L)
    (F : Finset V → ℝ) (hs : Supermodular L F) (hz : F ∅ = 0)
    (𝓡 : Finset (Finset V)) (minimal : ∀ X ∈ 𝓡, Transversals.MinimalPositive L F X) :
    let U := 𝓡.biUnion id
    U ∈ L ∧ (∀ X ∈ L, X ⊆ U → F X ≤ F U) ∧ (U.Nonempty → 0 < F U) := by
  sorry

/-- Lemma 3.2 (Values after excluding elements). Assume 1 ≤ b ≤ τ, where τ is the
transversal number of the positive sets. Let J₀ attain the minimum ratio δ.
Then δ > 0, (3.1) bounds F(T_J) below for every J, and (3.2) bounds the loss
from intersecting X with Nᵥ. Both differences of cardinalities are taken in ℝ. -/
theorem valuesAfterExcludingElements (V : Type) [DecidableEq V] [Fintype V]
    (L : Finset (Finset V)) (hL : RingFamily L) (h0 : ∅ ∈ L)
    (F : Finset V → ℝ) (hs : Supermodular L F) (hz : F ∅ = 0)
    (b : ℕ) (hb : 1 ≤ b) (hτ : ∀ P, Meets L F P → b ≤ P.card)
    (J₀ : Finset V) (small : J₀.card < b) (δ : ℝ)
    (attains : δ = F (T L F J₀) / (b - (J₀.card : ℝ)))
    (minimum : ∀ J : Finset V, J.card < b → δ ≤ F (T L F J) / (b - (J.card : ℝ))) :
    0 < δ ∧ (∀ J : Finset V, F (T L F J) ≥ (b - (J.card : ℝ)) * δ) ∧
    ∀ (v : V) (X : Finset V), X ∈ L → X ⊆ T L F J₀ →
      let N := T L F (insert v J₀)
      let M := F (T L F J₀)
      F X - F (X ∩ N) ≤ M - F N ∧ M - F N ≤ δ := by
  sorry

namespace Transversals

/-- Section 3.2. The nonzero characters of G are the nonzero homomorphisms
to ℚ/ℤ, written as `AddCircle (1 : ℚ)`. -/
abbrev NonzeroCharacter (G : Type) [AddCommGroup G] :=
  {χ : G →+ AddCircle (1 : ℚ) // χ ≠ 0}

/-- Lemma 3.3. Index the two occurrences of each nonzero character by 0 and 1.
By finite duality there are 2(m−1) indices. -/
abbrev Copies (G : Type) [AddCommGroup G] := NonzeroCharacter G × Fin 2

variable {V G : Type} [DecidableEq V] [AddCommGroup G] [Fintype G]

/-- Lemma 3.3. Standing assumptions for choosing profiles and forming disjoint sets.
The induction hypothesis is Theorem 1.2 for every smaller group. No transversal
of 𝓡 has fewer than 8(m−1) elements. Excluding any v costs at most δ. -/
structure Setting (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G)
    (J : Finset V) (δ : ℝ) : Prop where
  ring : RingFamily L
  empty : ∅ ∈ L
  supermodular : Supermodular L F
  normalized : F ∅ = 0
  zeroLabel : ∀ X ∈ L, (∑ v ∈ X, g v) = 0 → F X ≤ 0
  order : 2 ≤ Fintype.card G
  smaller : ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H < Fintype.card G →
    12 * (Fintype.card H - 1) ∈ transversalBounds H
  transversal : ∀ P : Finset V, (∀ X ∈ survivors L F J, (X ∩ P).Nonempty) →
    8 * (Fintype.card G - 1) ≤ P.card
  positive : 0 < δ
  loss : ∀ v, F (T L F J) - F (T L F (insert v J)) ≤ δ

/-- Lemma 3.3 (i) and (ii). U and the Nᵢ belong to L_J inside T. The disjoint
sets Dᵢ are detected by their assigned characters. U consists of the elements
of T missed by at most one Nᵢ. -/
structure DisjointSets (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G)
    (J : Finset V) (δ : ℝ) (U : Finset V) (D N : Copies G → Finset V) : Prop where
  member : U ∈ pin L ∅ J
  inside : U ⊆ T L F J
  subsets : ∀ i, D i ⊆ U
  disjoint : Pairwise fun i j ↦ Disjoint (D i) (D j)
  -- The first coordinate gives the character, the second selects one of its two copies.
  detected : ∀ i : Copies G,
    let χ := i.1.val
    χ (∑ v ∈ D i, g v) ≠ 0
  differences : ∀ i, D i = U \ N i ∧ N i ∈ pin L ∅ J ∧ N i ⊆ T L F J ∧
    F (N i) ≥ F (T L F J) - δ
  outside : ∀ v, v ∈ U ↔ v ∈ T L F J ∧ ∀ i j, v ∉ N i → v ∉ N j → i = j

end Transversals

/-- Lemma 3.3 (Disjoint sets with nonzero labels). All 2(m−1) sets Dᵢ are pairwise
disjoint. Each nonzero character detects the labels of two assigned sets.
Each Dᵢ = U ∖ Nᵢ for some Nᵢ in L_J contained in T with F(Nᵢ) ≥ M − δ.
U consists of the elements of T missed by at most one Nᵢ. -/
theorem disjointSetsWithNonzeroLabels (V G : Type) [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype G] (L : Finset (Finset V)) (F : Finset V → ℝ)
    (g : V → G) (J : Finset V) (δ : ℝ) (setup : Setting L F g J δ) :
    ∃ U D N, DisjointSets L F g J δ U D N := by
  sorry

/-- Claim 3.A. The profile of v is the subfamily of 𝓡 containing v. -/
def profile {V : Type} [DecidableEq V] (𝓡 : Finset (Finset V)) (v : V) :=
  𝓡.filter fun X ↦ v ∈ X

/-- Claim 3.A (Choosing profiles). Assume the setting of the proof of Lemma 3.3,
with 𝓡 the minimal positive sets avoiding J. Assign two profiles to each nonzero
character. They are pairwise incomparable and the assigned character detects
the sum of the labels over the atom C of all elements with that profile. -/
theorem choosingProfiles (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G)
    (J : Finset V) (δ : ℝ) (setup : Setting L F g J δ) :
    let 𝓡 := survivors L F J
    let C := fun p ↦ (T L F J).filter fun v ↦ profile 𝓡 v = p
    ∃ 𝓟 : Copies G → Finset (Finset V),
      (∀ i, (C (𝓟 i)).Nonempty) ∧ (Pairwise fun i j ↦ ¬ 𝓟 i ⊆ 𝓟 j) ∧
      ∀ i : Copies G,
        let χ := i.1.val
        χ (∑ v ∈ C (𝓟 i), g v) ≠ 0 := by
  sorry

/-- Lemma 3.4 (Nonzero label at bounded cost). For nonnegative submodular c
on a ring family with largest member D of nonzero label, some v in D lets
every member X containing v admit a submember of nonzero label costing
at most twice c(X). Only D needs to be finite. -/
theorem nonzeroLabelAtBoundedCost {V G : Type*} [DecidableEq V] [AddCommGroup G]
    (D : Finset V) (𝓓 : Finset (Finset V)) (hD : D ∈ 𝓓) (subsets : ∀ X ∈ 𝓓, X ⊆ D)
    (ring : RingFamily 𝓓) (c : Finset V → ℝ) (nonneg : ∀ X ∈ 𝓓, 0 ≤ c X)
    (submodular : SubmodularOn 𝓓 c) (g : V → G) (nonzero : (∑ v ∈ D, g v) ≠ 0) :
    ∃ v ∈ D, ∀ X ∈ 𝓓, v ∈ X →
      ∃ Y ∈ 𝓓, Y ⊆ X ∧ (∑ u ∈ Y, g u) ≠ 0 ∧ c Y ≤ 2 * c X := by
  sorry

/-- Lemma 3.5. The sumset starts at {0}. List order records the scanning order
and retains distinct occurrences of identical summands. -/
def sumset {G : Type} [AddCommGroup G] [DecidableEq G] (sets : List (Finset G)) :=
  sets.foldl (· + ·) ({0} : Finset G)

/-- Lemma 3.5. Scan the list in order. Keep a summand exactly when it enlarges
the sumset of the previously kept list. The second list records discards. -/
def greedySelection {G : Type} [AddCommGroup G] [DecidableEq G] (sets : List (Finset G)) :
    List (Finset G) × List (Finset G) :=
  sets.foldl (fun (kept, discarded) A ↦
    let B := sumset kept
    if B ⊂ B + A then (kept ++ [A], discarded) else (kept, discarded ++ [A])) ([], [])

/-- Lemma 3.5 (Greedy selection of summands). For every order the kept list has
at most |A|−1 entries and sumset A. Each discarded summand lies in Stab(A). -/
theorem greedySelectionOfSummands (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (sets : List (Finset G)) (zero : ∀ B ∈ sets, 0 ∈ B) :
    let A := sumset sets
    let (kept, discarded) := greedySelection sets
    kept.length ≤ A.card - 1 ∧ sumset kept = A ∧
      ∀ B ∈ discarded, ∀ a ∈ B, a ∈ AddAction.stabilizer G A := by
  sorry

/-- Lemma 3.6 (Subset sums). If each nonzero character detects its assigned
element, the subset sums of the assigned elements cover G. -/
theorem subsetSums (G : Type) [AddCommGroup G] [Fintype G] (a : NonzeroCharacter G → G)
    (detect : ∀ χ : NonzeroCharacter G, χ.val (a χ) ≠ 0) :
    ∀ g : G, ∃ I : Finset (NonzeroCharacter G), ∑ χ ∈ I, a χ = g := by
  sorry

/-- Lemma 3.7 (Label correction). In the setting and with the sets of Lemma 3.3,
one element per Dᵢ bounds F(X) for every member X of the original L avoiding
the chosen elements by 2(m−1)δ. -/
theorem labelCorrection (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G) (J : Finset V) (δ : ℝ)
    (setup : Setting L F g J δ) (U : Finset V) (D N : Copies G → Finset V)
    (sets : DisjointSets L F g J δ U D N) :
    ∃ v : Copies G → V, (∀ i, v i ∈ D i) ∧
      ∀ X ∈ L, (∀ i, v i ∉ X) → F X ≤ 2 * (Fintype.card G - 1 : ℝ) * δ := by
  sorry

/-- Claim 3.B (Shifted loss of deleting the sets Dᵢ). Assume the setting and
sets of Lemma 3.7. The set Uᵢ, written `maximizers i`, maximizes F between U ∖ Dᵢ and U.
Over both copies of every nonzero character, the total shifted loss is at most
2(m−1)δ + F(U) − M, where M = F(T_J).
The finite sum uses finsum since duality gives finiteness of the character group. -/
theorem shiftedLossOfDeletingSets (V G : Type) [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype G] (L : Finset (Finset V)) (F : Finset V → ℝ)
    (g : V → G) (J : Finset V) (δ : ℝ) (setup : Setting L F g J δ)
    (U : Finset V) (D N : Copies G → Finset V) (sets : DisjointSets L F g J δ U D N)
    (maximizers : Copies G → Finset V)
    (maximizes : ∀ i, maximizers i ∈ L ∧ U \ D i ⊆ maximizers i ∧ maximizers i ⊆ U ∧
      ∀ X ∈ L, U \ D i ⊆ X → X ⊆ U → F X ≤ F (maximizers i)) :
    let c := fun i Y ↦ F (maximizers i) - F (U \ Y)
    (∑ᶠ i, c i (D i)) ≤ 2 * (Fintype.card G - 1 : ℝ) * δ + F U - F (T L F J) := by
  sorry

end GroupOptimization.CongruencySubmodular
