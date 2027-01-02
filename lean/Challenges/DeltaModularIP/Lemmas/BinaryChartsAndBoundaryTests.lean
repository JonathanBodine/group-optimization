module

public import Challenges.DeltaModularIP.Shared.BinaryCharts
public import Challenges.DeltaModularIP.Shared.CylinderNetwork

/-!
# Binary charts and boundary tests (Appendices D.17–D.23)

All charts, edge vectors and their face sums are over the binary field. The coordinates
of a pair of vectors on disjoint sets are indexed by the sum of the two sets.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module BinaryCharts
open scoped Classical

/-! ### Appendix D.17. Conventions for binary charts -/

/-- Lemma D.43 (Thinning). In a sequence of at least a(b+1)^(b(m-1)+1) terms, some
m terms have one color and all their increasing pairs have one color. The terms
are indexed by position, so even repeated terms keep their places. -/
theorem thinning (a b m N : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hN : a * (b + 1) ^ (b * (m - 1) + 1) ≤ N)
    (termColor : Fin N → Fin a) (pairColor : Fin N → Fin N → Fin b) :
    ∃ (i : Fin m ↪o Fin N) (c : Fin a) (d : Fin b),
      (∀ l, termColor (i l) = c) ∧ ∀ l l', l < l' → pairColor (i l) (i l') = d := by
  sorry

/-! ### Appendix D.18. Forbidden sequences and laminar supports -/

/-- Lemma D.44 (Three copies). The row supports of a six by nine binary matrix
forming a forbidden sequence of length three are not laminar. -/
theorem threeCopies (A : Matrix (Fin 6) (Fin 9) (ZMod 2)) (hA : ForbiddenSequence A 3) :
    ¬ LaminarRowSupports A := by
  sorry

/-! #### Lemma 9.3, Step 2. Merging two compatible cells

The two cells can be any disjoint nonempty compatible sets of columns. The activity and
sampling claims refer to states reachable by the refinement rule in Step 2(b). Only
`boundedRefinement` requires exclusion of a forbidden sequence in the current matrix.
-/

/-- Lemma 9.3, Step 2(a). Each row is active on at most one part per cell.
On a pair of parts, compatibility of two rows depends only on their relative flips. -/
theorem partActivity {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Reachable) :
    (∀ f b, {P ∈ s.parts | P ⊆ s.cell b ∧ Active s.M f P}.Subsingleton) ∧
    ∀ P ∈ s.parts, ∀ Q ∈ s.parts, ∀ f g N N' u v,
      Flips s.M N {f, g} {P, Q} u → Flips s.M N' {f, g} {P, Q} v →
      (∀ i ∈ ({f, g} : Set R), u i P + u i Q = v i P + v i Q) →
      (Compatible N {f, g} (P ∪ Q) ↔ Compatible N' {f, g} (P ∪ Q)) := by
  sorry

/-- Lemma 9.3, Step 2(b). Every eligible family has a sample. Any such sample
is nonempty, has at most 8 · 2⁴ columns and still rules out compatible flips. -/
theorem refinementSample {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Reachable) (Q : Set R) (hQ : s.Obstruction Q) :
    (∃ S, s.Sample Q S) ∧ ∀ S, s.Sample Q S →
      S.Nonempty ∧ S.ncard ≤ 8 * 2 ^ 4 ∧ ¬ AdmitsFlips s.M Q s.parts S := by
  sorry

/-- Lemma 9.3, Step 2(b). Excluding a forbidden sequence of length k ≥ 2 in M bounds
every refinement run, the number of parts and both removal counts in terms of k alone.
Every run can reach termination. The proof of Lemma 9.3 takes k = h(ρₗ). -/
theorem boundedRefinement (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℕ, ∀ {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C),
      ¬ ForbiddenSequence s.M k → s.Reachable →
      s.steps < B ∧ s.parts.ncard ≤ B ∧ s.rows.ncard ≤ B ∧ s.cols.ncard ≤ B ∧
      ∃ t, Relation.ReflTransGen CellMerge.Step s t ∧ t.Finished := by
  sorry

/-- Lemma 9.3, Step 2(c). Groups of different links are disjoint. On each
unlinked pair at most two listed rows suffice for the erasures. -/
theorem partLinks {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) :
    s.links.Pairwise (fun L K ↦ Disjoint (s.group L) (s.group K)) ∧
      ∃ U erase, s.Erasures U erase := by
  sorry

/-- Lemma 9.3, Step 2(d). On two linked parts a single assignment works
simultaneously for all remaining rows. -/
theorem linkedFlips {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) (L : Set (Set C)) (hL : L ∈ s.links) :
    AdmitsFlips s.M s.rowsᶜ L (⋃₀ L) := by
  sorry

/-- Lemma 9.3, Step 2(e). In a surviving part P, no three columns have pairwise
distinct patterns on each of two distinct incident groups. Each maximal list has at
most two columns, giving boundedly many special patterns. The group zones and the
free zone of P partition the columns of P. -/
theorem groupZones {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) :
    (∀ P ∈ s.parts, ∀ L ∈ s.incident P, ∀ K ∈ s.incident P, L ≠ K →
      ¬ ∃ x : Fin 3 → C, (∀ i, x i ∈ P) ∧
        Pairwise fun i j ↦ s.DistinctPatterns L K (x i) (x j)) ∧
    (∃ T, s.MaximalLists T) ∧
    ∀ T, s.MaximalLists T → ∀ P ∈ s.parts,
      (∀ L ∈ s.incident P, (s.special T P L).ncard ≤ 2 * ((s.incident P).ncard - 1) ∧
        ∀ K ∈ s.incident P, L ≠ K → (T P L K).ncard ≤ 2) ∧
      ∀ x ∈ P, ∃! L, L ∈ s.arrays ∧ P ∈ L ∧ x ∈ s.zone T P L := by
  sorry

/-- Lemma 9.3, Step 2(f). A private row varies in at most one zone of its part. -/
theorem privateRowZone {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C)
    (hs : s.Finished) (U : Set (Set C) → Set R) (erase : R → Set C) (he : s.Erasures U erase)
    (T : CellMerge.Lists C) (hT : s.MaximalLists T) (f : R) (P : Set C)
    (hf : s.PrivateAt erase f P) :
    {L ∈ s.arrays | P ∈ L ∧ Active s.M f (s.zone T P L)}.Subsingleton := by
  sorry

/-- Lemma 9.3, Step 2(g). The disjoint arrays give laminar supports on X and preserve M off X.
The counts of parts, removed rows and removed columns bound the rank of M' − M.
The rows of M'' − M' lie in the span of at most two zone indicators per array. -/
theorem mergedMatrix :
    ∃ b : ℕ → ℕ → ℕ → ℕ,
    ∀ {R C : Type} [Fintype R] [Fintype C] (s : CellMerge R C), s.Finished →
    ∀ U erase, s.Erasures U erase → ∀ T, s.MaximalLists T →
      let M' := s.trimmed erase T
      s.arrays.Pairwise (fun L K ↦ Disjoint (s.arrayRows erase T L) (s.arrayRows erase T K) ∧
        Disjoint (s.arrayCols T L) (s.arrayCols T K)) ∧
      (M' - s.M).rank ≤ b s.parts.ncard s.rows.ncard s.cols.ncard ∧
      ∃ M'', s.Normalized erase T M'' ∧ (M'' - M').rank ≤ 2 * s.arrays.ncard ∧
        (∀ f, ∀ x ∉ s.X, M'' f x = s.M f x) ∧
        LaminarRowSupports (M''.submatrix id (Subtype.val : s.X → C)) ∧
        Compatible M'' Set.univ s.X := by
  sorry

/-! ### Appendix D.19. From samples to the whole chart -/

/-- Lemma D.45 (Bounded witnesses). If sp(A) exceeds k, it already exceeds k on
a submatrix whose numbers of rows and columns are both bounded by q₀(k). -/
theorem boundedWitnesses (k : ℕ) :
    ∃ q₀ : ℕ, ∀ {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C (ZMod 2)),
      k < spd A → ∃ (S : Set R) (T : Set C), S.ncard ≤ q₀ ∧ T.ncard ≤ q₀ ∧
        k < spd (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)) := by
  sorry

/-! ### Appendix D.20. A uniform alternative over all bases -/

/-- Equation (D.3) (Change of basis). In the normalized chart RI the columns at I
are the identity. K lists the retained elements and D numbers the removed elements F'
and the added elements J' in their respective orders. The new submatrix M is block
triangular with identity first block, so it is nonsingular exactly when C is.
Only then do the new columns form a basis and the block inverse formula apply. -/
theorem basisPivot {K D E : Type} [Fintype K] [Fintype D] [Fintype E]
    [DecidableEq K] [DecidableEq D] (R : Matrix (K ⊕ D) E (ZMod 2))
    (I : K ⊕ D ↪ E) (J' : D ↪ E) (hI : IsUnit (R.submatrix id I).det)
    (_hnew : Disjoint (Set.range I) (Set.range J')) :
    let RI := (R.submatrix id I)⁻¹ * R
    let I' := Sum.elim (I ∘ Sum.inl) J'
    let B := RI.submatrix Sum.inl J'
    let C := RI.submatrix Sum.inr J'
    let M := RI.submatrix id I'
    RI.submatrix id I = 1 ∧ M = fromBlocks 1 B 0 C ∧
      (IsUnit M ↔ IsUnit C) ∧
      (IsUnit M → M⁻¹ = fromBlocks 1 (B * C⁻¹) 0 C⁻¹) := by
  refine ⟨Matrix.nonsing_inv_mul _ hI, ?_⟩
  sorry

/-! ### Appendix D.21. Boundary tests -/

/-- Lemma D.46 (Two Fano gadgets). Both the marked four-cycle and the three-rung
ladder, in any order of the top readings, have a coordinate minor equal to F₇.
The independent vertex and mark units allow all choices of the linear form's values. -/
theorem twoFanoGadgets :
    (∀ V : BinarySpace CycleLabels, (V : Set _) = Set.range cycleReadings →
      CoordinateMinor V fano) ∧
    (∀ (p : Equiv.Perm (Fin 3)) (V : BinarySpace LadderLabels),
      (V : Set _) = Set.range (ladderReadings p) → CoordinateMinor V fano) := by
  sorry

/-- Lemma D.47 (Triangular layers). Columns on disjoint E_g lie in A_g and the
later Z spaces. Each Z_g, embedded in the direct sum, lies in the span of all
columns of E_g. The nonregular diagonal spaces count towards the layer number.
The finite direct sum is written as a dependent product. The summands themselves
may be infinite-dimensional. -/
theorem triangularLayers {q : ℕ} {E : Type} [Fintype E] (A : Fin q → Type)
    [∀ g, AddCommGroup (A g)] [∀ g, Module (ZMod 2) (A g)]
    (x : E → ∀ g, A g) (E' : Fin q → Set E) (Z : ∀ g, Submodule (ZMod 2) (A g))
    (hdisjoint : Pairwise fun i j ↦ Disjoint (E' i) (E' j))
    (hspan : ∀ g,
      (Z g).map (LinearMap.single (ZMod 2) A g) ≤ Submodule.span (ZMod 2) (x '' E' g))
    (htri : ∀ g, ∀ e ∈ E' g, (∀ j < g, x e j = 0) ∧ ∀ j > g, x e j ∈ Z j) :
    let V := representedSpace x
    let V' := fun g ↦ representedSpace (fun e : E' g ↦ x e.val g)
    {g | ¬ Regular (V' g)}.ncard ≤ layers V := by
  sorry

/-- Lemma D.48 (Lanes). For distinct integer positions with uniform comparisons,
after deleting the two end items the roles split into lanes with disjoint convex
hulls. In each lane the item blocks run forward or backward. The equivalence
classes of the setoid are the lanes. -/
theorem lanes {O : Type} [Fintype O] {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (p : Fin ℓ → O → ℤ)
    (hdistinct : Injective (uncurry p))
    (horder : ∀ α β i j k l, compare i j = compare k l → (p i α < p j β ↔ p k α < p l β)) :
    ∃ lane : Setoid O,
      (∀ α β, ¬ lane.r α β → LaneBefore p lane α β ∨ LaneBefore p lane β α) ∧
      ∀ α, ∃ increasing, LaneOrder p lane α increasing := by
  sorry

/-! ### Appendix D.22. Residual heights in the proof of Lemma 9.8 -/

/-- Lemma 9.8, Heights 1–3. The disjoint paths give a feasible flow of value d + 1.
Among the finitely many feasible flows an optimum exists. For every optimum the least
residual costs increase by the cost on used traversals, are nondecreasing on used splits
and nonincreasing on unused splits, and never increase along a listed cycle edge. -/
theorem residualHeights {U E : Type} [Fintype U] [Fintype E] {d n t : ℕ}
    (A : CylinderNetwork U E (d + 1) n) (hA : A.InAnnulus t) :
    (∃ f, A.Optimal f) ∧
    ∀ f : A.Arc → ℕ, A.Optimal f →
      ∃ h, A.Heights f h ∧
        (∀ a, 0 < f (A.traverse a) →
          h (A.head (A.traverse a)) - h (A.tail (A.traverse a)) = A.cost (A.traverse a)) ∧
        -- The split at q goes from q⁻ = .inr (q, false) to q⁺ = .inr (q, true).
        (∀ q, (0 < f (A.split q) → h (.inr (q, false)) ≤ h (.inr (q, true))) ∧
          (f (A.split q) = 0 → h (.inr (q, true)) ≤ h (.inr (q, false)))) ∧
        ∀ a : A.Traversal, A.Listed a.val.1 →  -- a.val.1 is the edge e in (e, q, q').
          h (A.head (A.traverse a)) ≤ h (A.tail (A.traverse a)) := by
  sorry

/-! ### Appendix D.23. Transport of tests -/

/-- Equation (D.4) (Gap and vertex relations). For the solutions of Rw = Hu(a),
the gap relation consists of the pairs with even u and Rw = Hu. The vertex
relation is parametrized by the transposes of R and dif H = H Inc_gap.
The nonempty boundary list has length n+1. The rows of R may be dependent. -/
theorem gapAndVertexRelations {C E : Type} [Fintype C] [Fintype E] {n : ℕ}
    (R : Matrix C E (ZMod 2)) (H : Matrix C (Fin (n + 1)) (ZMod 2)) :
    let S := solutions R H
    gapRelation S = {z | (∑ j, z (.inr j)) = 0 ∧ R *ᵥ (z ∘ Sum.inl) = H *ᵥ (z ∘ Sum.inr)} ∧
      (dual S : Set _) = Set.range fun z ↦ Sum.elim (Rᵀ *ᵥ z) ((H * gapIncidence n)ᵀ *ᵥ z) := by
  sorry

/-- Lemma D.49 (Three bases near pairs). If V has three disjoint coordinate bases
and is within ρ of a space spanned by vectors of weight at most two, its dimension
a is at most 5ρ. -/
theorem threeBasesNearPairs {E : Type} [Fintype E] (V V' : BinarySpace E) (a ρ : ℕ)
    (hdim : finrank (ZMod 2) V = a) (I : Fin 3 → Set E)
    (hbasis : ∀ i, CoordinateBasis V (I i)) (hdisjoint : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (hspan : GraphicReadouts.PairSpanned V')
    (hnear : dist V V' ≤ ρ) : a ≤ 5 * ρ := by
  sorry

namespace BinaryCharts

export PlaneWall (Graph PolygonalPath Drawing Face)

end BinaryCharts

/-- Lemma D.50 (Planar gradients). In a finite multigraph embedded in the sphere,
an edge vector is a gradient exactly when its sum around every face vanishes.
Sum over both sides of every edge, counting an edge twice on the same face. -/
theorem planarGradients {V E : Type} [Fintype V] [Fintype E] (Γ : BinaryCharts.Graph V E)
    (v : V → ℂ) (P : E → PolygonalPath) (hΓ : Drawing Γ v P) (x : E → ZMod 2) :
    (∃ a : V → ZMod 2, ∀ e, x e = a (Γ e false) + a (Γ e true)) ↔
      ∀ f, Face v P f → (∑ e, ∑ s : Bool, if SideOnFace (P e) s f then x e else 0) = 0 := by
  sorry

end GroupOptimization.DeltaModularIP
