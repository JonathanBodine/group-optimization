module

public import Challenges.DeltaModularIP.Shared.Fence

/-!
# Appendix J. The zero-label fence and the return network

Lemmas J.1–J.7 use the parameters, grids and cuts of `Shared.Fence`.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence GainGraphs

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

/-- Lemma J.1 (Shifts). Both arcs receive the same new edge label. Walk labels
change by the endpoint difference. Closed walks, words and every generating
family retain their labels or generating property. The graph H itself is fixed,
so communication and all other properties stated without labels are unchanged. -/
theorem shifts [DecidableEq V] (hG : 2 ≤ Fintype.card G)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) (φ : State V → G) (hφ : Potential φ) :
    let γ' := shift H γ φ
    (∀ e x y, H.CoverArc e x y → γ' e = γ e - φ y + φ x) ∧
    (∀ W : Walk (cover H),
      Fence.label γ' W = Fence.label γ W + (φ W.start - φ W.finish)) ∧
    (∀ W : Walk (cover H), W.start = W.finish → Fence.label γ' W = Fence.label γ W) ∧
    (∀ S, H.Word S → (∑ e ∈ S, γ' e) = ∑ e ∈ S, γ e) ∧
    ∀ ρ Ω, Generating H γ ρ Ω ↔ Generating H γ' ρ Ω := by
  sorry

/-- Lemma J.2 (Thinning to label zero). Keep w columns in increasing order
and all rows. A potential makes the trimmed fence have label zero. The lines
are subpaths of the old ones and the retained crossings are unchanged. -/
theorem thinningToLabelZero (hG : 2 ≤ Fintype.card G)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) (Ξ : OneState H)
    (r w w' : ℕ) (hw : 1 ≤ w) (hw' : w * Fintype.card G ^ (2 * r) ≤ w')
    (F : Alternating Ξ r w') :
    ∃ (j : Fin w ↪o Fin w') (φ : State V → G) (F' : Alternating Ξ r w),
      Potential φ ∧ Trimmed F j F' ∧ ZeroLabel F' (shift H γ φ) := by
  sorry

/-- Lemma J.3 (Marking). For t ≤ T families with at least P members and a rule each, mark
at most 2tM marking atoms. Select M pieces satisfying the rule from distinct indexed members
of each family, allowing repeated walks. Every marking atom visited by a piece is marked,
and no atom is an end atom of two pieces. -/
theorem marking (p : Parameters G) (H : SignedGraph V E) (hH : Loopless H) (Ξ : OneState H)
    {shape : Shape} {r w : ℕ} (F : Grid Ξ shape r w) (Z : Zone p r shape)
    (t : ℕ) (ht : t ≤ p.T) (L : Fin t → WalkFamily F Z) (𝒬 : Fin t → Walk (cover H) → Prop)
    (hrule : ∀ u, Rule (L u) (𝒬 u)) (hsize : ∀ u, p.P ≤ (L u).size) :
    Nonempty (Marking L 𝒬) := by
  sorry

/-- Lemma J.4 (Damage). For a marking as in Lemma J.3 and at most m deleted
vertices, bound the dirty indices and spoiled atoms. Clean indices protect
their atoms and lines. Each family retains a surviving piece with unspoiled ends. -/
theorem damage (p : Parameters G) (H : SignedGraph V E) (hH : Loopless H) (Ξ : OneState H)
    {shape : Shape} {r w : ℕ} (F : Grid Ξ shape r w) (Z : Zone p r shape)
    (t : ℕ) (ht : t ≤ p.T) (L : Fin t → WalkFamily F Z) (𝒬 : Fin t → Walk (cover H) → Prop)
    (hrule : ∀ u, Rule (L u) (𝒬 u)) (hsize : ∀ u, p.P ≤ (L u).size)
    (A : Marking L 𝒬) (X : Finset V) (hX : X.card ≤ p.m) :
    (dirty F X Prod.fst).ncard ≤ 2 * X.card ∧
    (dirty F X Prod.snd).ncard ≤ 2 * X.card ∧
    {a ∈ F.atoms | Spoiled F X a}.ncard ≤ 5 * (14 * X.card) ^ 2 ∧
    CleanLines F X Prod.fst ∧ CleanLines F X Prod.snd ∧
    ∀ u, ∃ k, Survives (A.η u k) X ∧
      ∀ a ∈ F.atoms, EndAtom (A.η u k) a → ¬ Spoiled F X a := by
  sorry

/-- Lemma J.5 (Zero-label fence from a rooted wall). After a shift the given
rooted subdivision contains a zero-label fence with 2a rows, w columns and
buffers of c_L rows. It has the nail property up to P and every one of its
c_N standard boxes is usable. -/
theorem zeroLabelFenceFromRootedWall (p : Parameters G) (a w Q : ℕ)
    (ha : 3 * p.cL * p.cN + 2 * p.cL ≤ 2 * a) (hw : max (p.P + 1) (3 * p.cL * p.cN) ≤ w)
    (hQ : p.wallOrder a w ≤ Q) (H : SignedGraph V E) (hH : Loopless H) (γ : E → G)
    (Ω : Finset V → Set (State V)) (hΩ : Generating H γ (p.s - 1) Ω)
    (Ξ : OneState H) (W : Wall Ξ Q) (hW : Rooted p W Ω) :
    ∃ (φ : State V → G) (F : Alternating Ξ (2 * a) w) (B : Buffers p (2 * a)),
      Potential φ ∧ InWall F W ∧ B.upper = p.cL ∧ B.lower = p.cL ∧
      ZeroLabel F (shift H γ φ) ∧ NailProperty F B Ω p.P ∧
      UsableBoxes F B (standardBox p p.cL) := by
  sorry

/-- Lemma J.6 (Return network). For some usable box and every cut, contraction preserves words and
unbalanced cycle packings. The network links any ν inputs to any ν outputs for ν ≤ j_*.
After deleting at most b vertices, exterior AA and BB walks exist and each nontrivial character
detects an exterior AB label or the sum of an exterior AA label and an exterior BB label. -/
theorem returnNetwork [DecidableEq V] [DecidableEq E] (p : Parameters G)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G)
    (Ω : Finset V → Set (State V)) (hΩ : Generating H γ p.P Ω)
    (Ξ : OneState H) {r w : ℕ} (F : Alternating Ξ r w) (B : Buffers p r)
    (hzero : ZeroLabel F γ) (hnail : NailProperty F B Ω p.P)
    (O : Fin p.cN → Fence.Box) (hboxes : UsableBoxes F B O) :
    ∃ k, Nonempty (Cut F (O k)) ∧
      ∀ C : Cut F (O k), C.Contraction γ ∧ C.Linkage p ∧ C.Detection p γ := by
  sorry

/-- Lemma J.7 (Anchored fences). If both ends of all but at most 100|X|
columns communicate with Ω_X under each allowed deletion, a shift gives a
padded zero-label fence in some one-state subgraph, with the nail property up
to P and a separated family of c_N usable boxes as required in Lemma J.6. -/
theorem anchoredFences (p : Parameters G) (H : SignedGraph V E) (hH : Loopless H)
    (γ : E → G) (Ω : Finset V → Set (State V)) (hΩ : Generating H γ p.n Ω)
    (Ξ : OneState H) (F₀ : Alternating Ξ (p.r₃ + 4 * p.n + 4) p.w₃')
    (hends : Anchored F₀ Ω p.n) :
    ∃ (φ : State V → G) (Ξ' : OneState H) (r w : ℕ) (F : Alternating Ξ' r w)
      (B : Buffers p r) (O : Fin p.cN → Fence.Box),
      Potential φ ∧ ZeroLabel F (shift H γ φ) ∧ NailProperty F B Ω p.P ∧
      UsableBoxes F B O := by
  sorry

end GroupOptimization.DeltaModularIP
