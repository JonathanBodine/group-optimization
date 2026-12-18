import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

/-- Section 7.1. Independent variables for all arcs and vertices over ℂ. -/
abbrev Symbols (V E : Type) := MvPolynomial (E ⊕ V) ℂ

/-- Section 7.1. The common rational function field of all characters. -/
abbrev FunctionFieldOfGraph (V E : Type) := FractionRing (Symbols V E)

/-- Section 7.1. The generic matrix Ψχ, with a summand for each parallel arc. -/
def Ψ (D : GainMultidigraph V E G) (χ : AddChar G ℂ) : Matrix V V (FunctionFieldOfGraph V E) :=
  Matrix.of fun u v ↦ algebraMap (Symbols V E) (FunctionFieldOfGraph V E)
    ((if u = v then MvPolynomial.X (.inr u) else 0) -
      ∑ e, if D.tail e = u ∧ D.head e = v then
        MvPolynomial.X (.inl e) * MvPolynomial.C (χ (D.gain e)) else 0)

/-- Section 7.1. Restrict the inverse Tχ to A by B. -/
def linkageMatrix (D : GainMultidigraph V E G) (A B : Finset V) (χ : AddChar G ℂ) :=
  ((Ψ D χ)⁻¹).submatrix (Subtype.val : A → V) (Subtype.val : B → V)

/-- Claim 7.A (Bordered relation). Fix a missing gain ρ in the proof of Theorem 7.1.
For every pair of terminal lists, allowing repetitions, and every character-independent
C, the character-weighted sum of the bordered determinants in (7.1) vanishes. -/
theorem borderedRelation :
    ∀ (D : GainMultidigraph V E G) (A B : Finset V) (ρ : G), 2 ≤ Fintype.card G →
      Wall.Missing D A B ρ → ∀ k ≤ Fintype.card G - 1, ∀ (I : Fin k → A) (J : Fin k → B)
        (C : Mat (FunctionFieldOfGraph V E) k k),
        (∑ χ : AddChar G ℂ, algebraMap ℂ (FunctionFieldOfGraph V E) (χ (-ρ)) *
          (Ψ D χ).det * (C - (linkageMatrix D A B χ).submatrix I J).det) = 0 := by
  sorry

/-- Claim 7.B (Rank bound). With ρ missing as in the proof of Theorem 7.1, some
nontrivial character gives rank at most d − 2. -/
theorem rankBound :
    ∀ (D : GainMultidigraph V E G) (A B : Finset V) (ρ : G), 2 ≤ Fintype.card G →
      Wall.Missing D A B ρ → ∃ χ : AddChar G ℂ, χ ≠ 1 ∧
        (linkageMatrix D A B 1 - linkageMatrix D A B χ).rank ≤ Fintype.card G - 2 := by
  sorry

/-- Section 7.2. Reach in both directions while avoiding X. -/
def SameComponent (D : GainMultidigraph V E Unit) (X : Finset V) (u v : V) :=
  ∀ a b, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
    ∃ W : Walk D, W.start = a ∧ W.finish = b ∧ W.Avoids X

/-- Section 7.2. The intersecting bramble and order threshold of Theorem 7.2. -/
def Bramble (D : GainMultidigraph V E Unit) (B : Finset (Finset V)) (s : ℕ) :=
  BrambleWall.IsIntersectingBramble D B ∧ BrambleWall.HittingNumberGe B s

/-- Lemma 7.3 (Location). Use the threshold wc supplied by Theorem 7.2 for this width
and length. There is a cycle for which, after every deletion of fewer than N vertices X,
each cluster has an input in Comp(X), the component containing the surviving bramble. -/
theorem location :
    ∀ (N w l wc : ℕ), 1 ≤ N → 3*N ≤ w → 2 ≤ l →
      (∀ (V E : Type) [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit) B,
        Bramble D B wc → HasCycle D (whole V E) w l) →
      ∀ (D : GainMultidigraph V E Unit) B, Bramble D B (N*wc) →
        ∃ C : WellLinkedCycle D w l, C.Trimmed ∧
          ∀ X : Finset V, X.card < N → ∀ i, ∃ v ∈ (C.cluster i).I,
            ∃ U ∈ B, Disjoint U X ∧ ∃ u ∈ U, SameComponent D X u v := by
  sorry

/-- Section 7.3. Switching by a potential retains the arc set. -/
def switched (D : GainMultidigraph V E G) (φ : V → G) (a : E) :=
  D.gain a + φ (D.tail a) - φ (D.head a)

/-- Section 7.2. Index a cyclic interval by an offset and its length. -/
def atOffset {l : ℕ} (i : Fin l) (j : ℕ) : Fin l :=
  (⇑(finRotate l))^[j] i

/-- Section 7.2. The interval [a,b) contains clusters a through b−1. Its internal joining
paths start at a through b−2. The linkage out of b−1 is excluded, even for a full turn. -/
def intervalRegion {D : GainMultidigraph V E G} {w l : ℕ} (C : WellLinkedCycle D w l)
    (i : Fin l) (a b : ℕ) :=
  C.region (atOffset i '' Set.Ico a b) (atOffset i '' Set.Ico a (b-1))

/-- Lemma 7.4. A linkage with cycles restricted to the middle interval, after switching. -/
def Routed (D : GainMultidigraph V E G) (R : Region V E) (φ : V → G)
    (A B : Finset V) (g : G) :=
  ∃ F : PathCycleFamily D A.card,
    let L := F.linkage
    let P := F.packing
    L.starts = A ∧ L.ends = B ∧ (track L).inside R ∧
    (∀ C ∈ P.cycles, ∀ a ∈ C.arcs, a ∈ R.edges) ∧
    (∑ i, ((L.path i).arcs.map (switched D φ)).sum) + P.totalGain = g

/-- Lemma 7.4 (Slots with linkages of every gain in K), parts (i)–(iii).
After switching, find an interval labelled in K and 24m² disjoint slots [a,b) within it.
In the middle interval [c,d), each pair of prescribed terminal subsets of equal size
between one and w − 1 admits every gain in K. -/
theorem slotsWithLinkages :
    ∀ (m w : ℕ), 2 ≤ m → 2 ≤ w → Fintype.card G ≤ m →
      let l := (24*m^2*(m*2^w+2))^m
      ∀ (D : GainMultidigraph V E G) (C : WellLinkedCycle D w l), C.Trimmed →
        ∃ (φ : V → G) (K : AddSubgroup G) (i : Fin l) (r : ℕ)
          (a b c d : Fin (24*m^2) → ℕ), r ≤ l ∧
          (∀ e ∈ (intervalRegion C i 0 r).edges, switched D φ e ∈ K) ∧
          Pairwise (fun j k ↦ Disjoint (Set.Ico (a j) (b j)) (Set.Ico (a k) (b k))) ∧
          ∀ j, a j < c j ∧ c j < d j ∧ d j < b j ∧ b j ≤ r ∧
            -- The middle interval [c,d) runs from the inputs at c to the outputs at d−1.
            ∀ (A B : Finset V), A ⊆ (C.cluster (atOffset i (c j))).I →
              B ⊆ (C.cluster (atOffset i (d j-1))).O →
              A.card = B.card → 1 ≤ A.card → A.card < w →
              ∀ g ∈ K, Routed D (intervalRegion C i (c j) (d j)) φ A B g := by
  sorry

end GroupOptimization.GroupConstrainedIP
