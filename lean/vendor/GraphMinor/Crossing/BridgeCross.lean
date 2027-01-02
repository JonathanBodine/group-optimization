-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Crossing.BridgeLemma3
public import GraphMinor.Crossing.BridgeSweep
public import GraphMinor.HP25.Sec5Search

/-!
# `BridgeCross`: finding crossings in distinct cycle bridges (Section 5.2 of the note)

This file formalizes the procedure $\operatorname{BridgeCross}(K, D)$ of
`docs/crossing/crossing_extractor.tex`, Section 5.2:

"When an alternating pair of candidates of different colors is found, we make two searches. For a
component bridge with component \(A\) and selected endpoints \(p,q\), we search in
\(K[A\cup\{p,q\}]\). For a chord, we use its edge. The two searches may return arbitrary paths:
their inner vertices belong to different bridges, and the four selected endpoints are distinct.

We call this whole procedure \(\operatorname{BridgeCross}(K,D)\). It takes time \(O(n+m)\) and,
when it succeeds, two path searches."

## Main definitions and results

* `BridgeData V`: computable representation of a `D`-bridge (`.comp A` for an off-cycle component
  vertex list `A : List V`, or `.chord u v` for a chord with endpoints `u, v ∈ D`).
* `allBridgeData G verts D`: computes the deduplicated list of all `D`-bridges of `G` on `verts`.
* `BridgeData.findPath G bd p q`: constructs a `D`-path in `G` between `p` and `q` using `bd`
  (searching in `(G \ edge p q)` with allowed interior `A` for a component bridge `.comp A`, and
  using the single edge for a chord bridge `.chord u v`).
* `bridgeCross G verts D`: the full procedure $\operatorname{BridgeCross}(K, D)$.
* `bridgeCross_valid`, `bridgeCross_usesDistinctBridges`: soundness of `bridgeCross`.
* `bridgeCross_isSome_of_usesDistinctBridges`, `bridgeCross_isSome_iff`: completeness of
  `bridgeCross` for crossings using distinct cycle bridges.
* `bridgeCross_isSome_iff_isCrossed_of_planar`: completeness on planar inputs (given Lemma 4).
* `bridgeCrossSearches_le_two`, `length_allBridgeCandidates_le`, `bridgeCrossSteps_le`: step count
  and search count bounds.
-/

@[expose] public section

namespace GraphMinor.Crossing

open SimpleGraph GraphMinor.HP25

variable {V : Type*}

/-! ### 1. Computable bridge data and attachment indices -/

/-- Computable representation of a `D`-bridge:
- `comp A`: an off-cycle component represented by its vertex list `A : List V`;
- `chord u v`: a chord with endpoints `u, v ∈ D`. -/
inductive BridgeData (V : Type*) where
  | comp (A : List V) : BridgeData V
  | chord (u v : V) : BridgeData V
  deriving DecidableEq, Repr

/-- Convert `BridgeData V` to its mathematical `Bridge V`. -/
def BridgeData.toBridge : BridgeData V → Bridge V
  | .comp A => .comp {x | x ∈ A}
  | .chord u v => .chord s(u, v)

/-- Boolean attachment test: whether vertex `v` is attached to bridge `bd` in `G`. -/
def BridgeData.attaches [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bd : BridgeData V) (v : V) : Bool :=
  match bd with
  | .comp A => A.any (fun a => decide (G.Adj a v))
  | .chord u w => decide (v = u ∨ v = w)

theorem BridgeData.attaches_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : List V} (bd : BridgeData V) {v : V} (hvD : v ∈ D) :
    bd.attaches G v = true ↔ IsBridgeAttachment G D bd.toBridge v := by
  cases bd with
  | comp A =>
    simp [attaches, toBridge, IsBridgeAttachment, hvD]
  | chord u w =>
    simp [attaches, toBridge, IsBridgeAttachment, hvD]

/-- Cyclic attachment index list in `0, ..., D.length - 1` of a bridge `bd`. -/
def BridgeData.attachmentIndices [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) (bd : BridgeData V) : List ℕ :=
  (List.range D.length).filter (fun i =>
    match D[i]? with
    | some v => bd.attaches G v
    | none => false)

theorem BridgeData.pairwise_attachmentIndices [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : List V) (bd : BridgeData V) :
    (bd.attachmentIndices G D).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem BridgeData.mem_attachmentIndices_lt [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : List V} {bd : BridgeData V} {i : ℕ}
    (hi : i ∈ bd.attachmentIndices G D) : i < D.length :=
  List.mem_range.mp (List.mem_filter.mp hi).1

theorem BridgeData.attaches_of_mem_attachmentIndices [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : List V} {bd : BridgeData V} {i : ℕ}
    (hi : i ∈ bd.attachmentIndices G D) :
    bd.attaches G (D[i]'(bd.mem_attachmentIndices_lt G hi)) = true := by
  have hlt := bd.mem_attachmentIndices_lt G hi
  have hfilt := (List.mem_filter.mp hi).2
  rw [List.getElem?_eq_getElem hlt] at hfilt
  exact hfilt

theorem BridgeData.attachmentIndices_eq_map_idxOf [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : List V} (hnd : D.Nodup) (bd : BridgeData V) :
    bd.attachmentIndices G D = (D.filter (bd.attaches G)).map D.idxOf :=
  (map_idxOf_filter_eq_filter_range hnd (bd.attaches G)).symm

/-! ### 2. Enumerating off-cycle components and chord bridges -/

theorem walk_support_mem_offCycleComp {G : SimpleGraph V} {D : List V} {v₀ y z : V}
    (w : (offCycleGraph G D).Walk y z) (hy : y ∈ offCycleComp G D v₀) :
    ∀ x ∈ w.support, x ∈ offCycleComp G D v₀ := by
  induction w with
  | nil =>
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hy
  | @cons y' m z' h w' ih =>
    have hm : m ∈ offCycleComp G D v₀ :=
      ⟨h.2.2, hy.2.trans (Adj.reachable h)⟩
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hy
    · exact ih hm x hx

/-! ### 3. Path construction in a single bridge (`BridgeData.findPath`) -/

/-- Construct a `D`-path in `G` from `p` to `q` using the bridge `bd`
(`docs/crossing/crossing_extractor.tex`, Section 5.2):
"For a component bridge with component \(A\) and selected endpoints \(p,q\), we search in
\(K[A\cup\{p,q\}]\). For a chord, we use its edge." -/
def BridgeData.findPath [DecidableEq V] [WalkSearch V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bd : BridgeData V) (p q : V) : Option (G.Walk p q) :=
  match bd with
  | .comp A =>
    match WalkSearch.find (G \ edge p q) A p q with
    | some w => some (w.mapLe sdiff_le)
    | none => none
  | .chord _ _ =>
    if h : G.Adj p q then
      some (Walk.cons h Walk.nil)
    else
      none

theorem offCycleGraph_le_sdiff_edge (G : SimpleGraph V) {D : List V} {p q : V} (hp : p ∈ D) :
    offCycleGraph G D ≤ G \ edge p q := by
  intro x y ⟨hadj, hxD, hyD⟩
  rw [sdiff_adj, edge_adj]
  refine ⟨hadj, ?_⟩
  rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact hxD hp
  · exact hyD hp

@[simp]
theorem walk_support_mapLe {G G' : SimpleGraph V} (h : G ≤ G') {u v : V} (w : G.Walk u v) :
    (w.mapLe h).support = w.support := by
  simp [Walk.mapLe]

/-! ### 4. The `bridgeCross` procedure and its correctness -/

/-- All candidates across all bridges in `bridges : List (BridgeData V)`, indexed by bridge color
`γ < bridges.length`. -/
def allBridgeCandidates [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) (bridges : List (BridgeData V)) : List Candidate :=
  (List.range bridges.length).flatMap (fun γ =>
    match bridges[γ]? with
    | some bd => candidatesOfIndices γ (bd.attachmentIndices G D)
    | none => [])

theorem mem_allBridgeCandidates_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : List V} {bridges : List (BridgeData V)} {I : Candidate} :
    I ∈ allBridgeCandidates G D bridges ↔
      ∃ (γ : ℕ) (hγ : γ < bridges.length),
        I ∈ candidatesOfIndices γ ((bridges[γ]'hγ).attachmentIndices G D) := by
  unfold allBridgeCandidates
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨γ, hγ, hmem⟩
    rw [List.getElem?_eq_getElem hγ] at hmem
    exact ⟨γ, hγ, hmem⟩
  · rintro ⟨γ, hγ, hmem⟩
    refine ⟨γ, hγ, ?_⟩
    rw [List.getElem?_eq_getElem hγ]
    exact hmem

theorem mem_allBridgeCandidates_spec [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : List V} {bridges : List (BridgeData V)} {I : Candidate}
    (hI : I ∈ allBridgeCandidates G D bridges) :
    ∃ (hγ : I.γ < bridges.length),
      I.l < I.r ∧ I.r < D.length ∧
      I.l ∈ (bridges[I.γ]'hγ).attachmentIndices G D ∧
      I.r ∈ (bridges[I.γ]'hγ).attachmentIndices G D := by
  obtain ⟨γ, hγ, hmem⟩ := (mem_allBridgeCandidates_iff G).mp hI
  obtain ⟨hlr, hγ_eq, hl_mem, hr_mem⟩ := mem_candidatesOfIndices_lt hmem
  rcases I with ⟨l, r, γ'⟩
  dsimp only at hlr hγ_eq hl_mem hr_mem ⊢
  subst hγ_eq
  exact ⟨hγ, hlr, (bridges[γ']'hγ).mem_attachmentIndices_lt G hr_mem, hl_mem, hr_mem⟩

/-! ### 5. Step count and search count bounds for `bridgeCross` -/

/-- Total number of bridge-attachment incidences across a list of bridges. -/
def totalAttachments [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) (bridges : List (BridgeData V)) : ℕ :=
  (bridges.map (fun bd => (bd.attachmentIndices G D).length)).sum

theorem length_flatMap_range_le {α β : Type*} (L : List α) (f : ℕ → List β)
    (g : α → ℕ) (hfg : ∀ (i : ℕ) (hi : i < L.length), (f i).length ≤ g (L[i]'hi)) :
    ((List.range L.length).flatMap f).length ≤ (L.map g).sum := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ,
      List.flatMap_append, List.length_append, List.map_append, List.sum_append]
    simp only [List.flatMap_singleton, List.map_singleton, List.sum_singleton]
    have ih' : ((List.range xs.length).flatMap f).length ≤ (xs.map g).sum := by
      apply ih
      intro i hi
      have hi' : i < (xs ++ [x]).length := by simp; omega
      have hget : (xs ++ [x])[i]'hi' = xs[i]'hi := List.getElem_append_left hi
      simpa [hget] using hfg i hi'
    have hlast_lt : xs.length < (xs ++ [x]).length := by simp
    have hlast_get : (xs ++ [x])[xs.length]'hlast_lt = x := by simp
    have hlast : (f xs.length).length ≤ g x := by
      simpa [hlast_get] using hfg xs.length hlast_lt
    exact Nat.add_le_add ih' hlast

/-- "There are at most twice as many candidates as attachments."
(`docs/crossing/crossing_extractor.tex`, Section 5.1), summed over all bridges. -/
theorem length_allBridgeCandidates_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) (bridges : List (BridgeData V)) :
    (allBridgeCandidates G D bridges).length ≤ 2 * totalAttachments G D bridges := by
  unfold allBridgeCandidates totalAttachments
  have hmul : (bridges.map (fun bd => 2 * (bd.attachmentIndices G D).length)).sum =
      2 * (bridges.map (fun bd => (bd.attachmentIndices G D).length)).sum := by
    induction bridges with
    | nil => simp
    | cons bd tl ih => simp [List.sum_cons, ih, Nat.mul_add]
  rw [← hmul]
  apply length_flatMap_range_le bridges
    (fun γ => match bridges[γ]? with
      | some bd => candidatesOfIndices γ (bd.attachmentIndices G D)
      | none => [])
    (fun bd => 2 * (bd.attachmentIndices G D).length)
  intro γ hγ
  rw [List.getElem?_eq_getElem hγ]
  exact length_candidatesOfIndices_le γ ((bridges[γ]'hγ).attachmentIndices G D)

/-- For any bridge `bd` at index `γ`, at most six of its candidates are active at any sweep
position `l₀` (`docs/crossing/crossing_extractor.tex`, Section 5.2). -/
theorem BridgeData.length_active_candidates_le_six [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : List V) (bd : BridgeData V) (γ l₀ : ℕ) :
    ((candidatesOfIndices γ (bd.attachmentIndices G D)).filter
      (fun I => decide (I.l ≤ l₀ ∧ l₀ < I.r))).length ≤ 6 :=
  length_active_candidatesOfIndices_le γ (bd.pairwise_attachmentIndices G D) l₀

/-- List of directed edges `(u, v)` of `G` on `verts.dedup`. Its length is `2 * |E(G)|`. -/
def directedEdges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) : List (V × V) :=
  verts.dedup.flatMap (fun u =>
    verts.dedup.filterMap (fun v => if G.Adj u v then some (u, v) else none))

theorem mem_directedEdges_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {verts : List V} {u v : V} :
    (u, v) ∈ directedEdges G verts ↔ u ∈ verts ∧ v ∈ verts ∧ G.Adj u v := by
  simp only [directedEdges, List.mem_flatMap, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨u', hu', v', hv', hif⟩
    split_ifs at hif with hadj
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl⟩
    exact ⟨hu', hv', hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨u, hu, v, hv, by simp [hadj]⟩

theorem exists_directedEdge_of_isBridgeAttachment [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {verts D : List V} (hG : IsSupportedOn G {x | x ∈ verts})
    {B : Bridge V} (hB : IsBridge G {x | x ∈ verts} D B)
    {v : V} (hatt : IsBridgeAttachment G D B v) :
    ∃ u, (u, v) ∈ directedEdges G verts ∧
      (if u ∈ D then Bridge.chord s(u, v) else Bridge.comp (offCycleComp G D u)) = B := by
  cases B with
  | comp A =>
    obtain ⟨r, hr_verts, hr_not_D, rfl⟩ := hB
    obtain ⟨_, u, hu_comp, hadj⟩ := hatt
    have hu_verts : u ∈ verts := offCycleComp_subset_supp hG hr_verts hu_comp
    have hv_verts : v ∈ verts := hG hadj.symm
    have hu_not_D : u ∉ D := hu_comp.1
    refine ⟨u, (mem_directedEdges_iff G).mpr ⟨hu_verts, hv_verts, hadj⟩, ?_⟩
    simp only [hu_not_D, ↓reduceIte, offCycleComp_eq_of_mem hu_comp]
  | chord e =>
    obtain ⟨p, q, rfl, hpD, hqD, hadj_pq, _⟩ := hB
    obtain ⟨_, hv_e⟩ := hatt
    rcases Sym2.mem_iff.mp hv_e with rfl | rfl
    · refine ⟨q, (mem_directedEdges_iff G).mpr ⟨hG hadj_pq.symm, hG hadj_pq, hadj_pq.symm⟩, ?_⟩
      simp only [hqD, ↓reduceIte, Sym2.eq_swap]
    · refine ⟨p, (mem_directedEdges_iff G).mpr ⟨hG hadj_pq, hG hadj_pq.symm, hadj_pq⟩, ?_⟩
      simp only [hpD, ↓reduceIte]

/-- List of all `(bridgeIndex, attachmentIndex)` pairs for a list of bridges. -/
def attachmentPairs [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) : List (BridgeData V) → List (ℕ × ℕ)
  | [] => []
  | bd :: tl =>
    (bd.attachmentIndices G D).map (fun i => (0, i)) ++
      (attachmentPairs G D tl).map (fun p => (p.1 + 1, p.2))

theorem length_attachmentPairs [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) (bridges : List (BridgeData V)) :
    (attachmentPairs G D bridges).length = totalAttachments G D bridges := by
  induction bridges with
  | nil => simp [attachmentPairs, totalAttachments]
  | cons bd tl ih => simp [attachmentPairs, totalAttachments, ih]

theorem nodup_attachmentPairs [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : List V) (bridges : List (BridgeData V)) :
    (attachmentPairs G D bridges).Nodup := by
  induction bridges with
  | nil => simp [attachmentPairs]
  | cons bd tl ih =>
    simp only [attachmentPairs]
    apply List.Nodup.append
    · refine ((List.nodup_range).filter _).map ?_
      intro a b h
      exact (Prod.mk.injEq 0 a 0 b).mp h |>.2
    · refine ih.map ?_
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨i, _, rfl⟩ := hx₁
      obtain ⟨⟨γ, j⟩, _, heq⟩ := hx₂
      simp only [Prod.mk.injEq] at heq
      omega

theorem mem_attachmentPairs_spec [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : List V} {bridges : List (BridgeData V)} {p : ℕ × ℕ}
    (hp : p ∈ attachmentPairs G D bridges) :
    ∃ (hγ : p.1 < bridges.length), p.2 ∈ (bridges[p.1]'hγ).attachmentIndices G D := by
  induction bridges generalizing p with
  | nil => cases hp
  | cons bd tl ih =>
    simp only [attachmentPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨Nat.zero_lt_succ tl.length, hi⟩
    · obtain ⟨hγ, hq2⟩ := ih hq
      exact ⟨Nat.succ_lt_succ hγ, hq2⟩

theorem nodup_length_le_of_forall_exists_map {α β : Type*} [DecidableEq β]
    {L₁ : List β} (L₂ : List α) (f : α → β)
    (hnd : L₁.Nodup) (hsub : ∀ x ∈ L₁, ∃ y ∈ L₂, f y = x) :
    L₁.length ≤ L₂.length := by
  have h1 : L₁.length ≤ (L₂.map f).length := by
    apply nodup_length_le_of_subset hnd
    intro x hx
    rw [List.mem_map]
    exact hsub x hx
  rwa [List.length_map] at h1

end GraphMinor.Crossing
