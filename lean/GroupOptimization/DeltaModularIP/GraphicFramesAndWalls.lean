import Challenges.DeltaModularIP.Shared.GraphicFrames
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairDrop
import GroupOptimization.DeltaModularIP.Shared.Routing.RouteContract
import GroupOptimization.DeltaModularIP.Shared.Terminal.Align

/-!
# Appendix C. Graphic frames and walls

The two numbered displays concern comparison profiles and the quotient onto 𝓠.
The lemmas concern binary spaces, clique models and modular lists.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques (ev pair Modular SpanningSide CliqueModel)

open GraphicFrames
open Shared

/-- Equation (C.1), comparison profiles in the proof of Proposition 7.2.
Assume its bounded rational cut with regular binary section and projection on S,
and the two binary block forms for V = bin L and a regular comparison V'.
Their symmetric distance is the sum of the two private costs plus q + t minus
twice the dimension of the common coefficient pairs. We move this last term to
the left to avoid truncated subtraction. -/
theorem comparisonProfiles {S R : Type} [Fintype S] [Fintype R]
    {D b q t : ℕ} (_hD : 1 ≤ D) (L : RationalSpace (S ⊕ R)) (_hμ : μ L ≤ D)
    (Ψ : ShoreBlock S q) (Φ : ShoreBlock R q) (Ξ : ShoreBlock S t) (Χ : ShoreBlock R t)
    (hV : bin L = blocks Ψ Φ) (_hcut : conn L (Set.range Sum.inl) = q) (_hb : q ≤ b)
    (_hsect : Regular Ψ.privateRows) (_hproj : Regular Ψ.projection)
    (_hreg : Regular (blocks Ξ Χ)) :
    dsym (bin L) (blocks Ξ Χ) +
        2 * finrank 𝔽₂ ↥(commonCoefficients Ψ Ξ ⊓ commonCoefficients Φ Χ) =
      dsym Ψ.privateRows Ξ.privateRows + dsym Φ.privateRows Χ.privateRows + q + t := by
  let side {A : Type} {k : ℕ} (P : ShoreBlock A k) : Trace.Side 𝔽₂ A (Fin k) :=
    ⟨P.projection, P.coeff, P.onto⟩
  rw [hV]
  have cost := Trace.costIdentity (side Ψ) (side Φ) (side Ξ) (side Χ)
  rw [Nat.card_fin, Nat.card_fin] at cost
  exact cost


section
variable {C : Type} [Fintype C] {T : BinarySpace C} (B : CoordinateBasis T)

omit [Fintype C] in
private theorem elementaryVectors_aux_slot (i j : B.J) :
    B.row i j.val = if j = i then 1 else 0 := by
  have h := (Equiv.ofBijective _ B.bijective).apply_symm_apply (Pi.single i 1)
  exact (congrFun h j).trans (Pi.single_apply _ _ _)

omit [Fintype C] in
private theorem elementaryVectors_aux_mem (i : B.J) : B.row i ∈ T :=
  ((Equiv.ofBijective _ B.bijective).symm (Pi.single i 1)).property

private theorem elementaryVectors_aux_row (i : B.J) : Elementary T (B.row i) := by
  apply PairRepair.unitElementary T B.J ((IsCoordinateBasis.pointwise_iff T B.J).mpr B.bijective)
    i i.property _ (elementaryVectors_aux_mem B i)
  intro j hj
  simpa [Subtype.ext_iff] using elementaryVectors_aux_slot B i ⟨j,hj⟩

-- The extra slot can be any prescribed point of the support.
private theorem elementaryVectors_aux_basis (w : C → 𝔽₂) (hw : Elementary T w)
    (b : C) (hb : b ∈ support w) :
    ∃ (B' : CoordinateBasis T) (i : B'.J), i.val = b ∧ B'.row i = w := by
  change w b ≠ 0 at hb
  have sees : PairRepair.sees T (insert b (support w)ᶜ) := by
    intro x hx hz
    have sub : support x ⊆ support w := fun j hj ↦ by_contra fun h ↦ hj (hz j (.inr h))
    exact (Clique.WordPlane.tiny hw hx sub).resolve_right
      (fun e ↦ hb (e ▸ hz b (Set.mem_insert _ _)))
  obtain ⟨J,sub,base,_⟩ := PairRepair.chartOn T _ sees
  have away (j) (hj : j ∈ J) (ne : j ≠ b) : w j = 0 :=
    not_ne_iff.mp ((sub hj).resolve_left ne)
  have mem : b ∈ J := by
    by_contra out
    exact hw.2.1 (base.1 w hw.1 fun j hj ↦ away j hj (fun eq ↦ out (eq ▸ hj)))
  let B' : CoordinateBasis T := ⟨J,(IsCoordinateBasis.pointwise_iff T J).mp base⟩
  let i : B'.J := ⟨b,mem⟩
  refine ⟨B',i,rfl,sub_eq_zero.mp (base.1 _ (T.sub_mem (elementaryVectors_aux_mem B' i) hw.1) ?_)⟩
  intro j hj
  apply sub_eq_zero.mpr
  change B'.row i (⟨j,hj⟩ : B'.J).val = w j
  rw [elementaryVectors_aux_slot B' i ⟨j,hj⟩]
  split
  · have e : j = b := congrArg Subtype.val ‹(⟨j,hj⟩ : B'.J) = i›
    rw [e, Relations.nz_one hb]
  exact (away j hj (fun e ↦ ‹(⟨j,hj⟩ : B'.J) ≠ i› (Subtype.ext e))).symm

omit [Fintype C] in
private theorem elementaryVectors_aux_expand {I : Type} [Fintype I] (p : I → B.J) (hp : Injective p)
    (w : C → 𝔽₂) (hw : w ∈ T) (off : ∀ j : B.J, j ∉ Set.range p → w j.val = 0) :
    w = ∑ i, w (p i).val • B.row (p i) := by
  have sees := ((IsCoordinateBasis.pointwise_iff T B.J).mpr B.bijective).1
  refine sub_eq_zero.mp (sees _ (T.sub_mem hw (T.sum_mem fun i _ ↦
    T.smul_mem _ (elementaryVectors_aux_mem B (p i)))) ?_)
  intro a ha
  apply sub_eq_zero.mpr
  suffices ∀ j : B.J, w j.val = (∑ i, w (p i).val • B.row (p i)) j.val from this ⟨a,ha⟩
  intro j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hj
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [elementaryVectors_aux_slot]
    intro k _ ne
    simp [elementaryVectors_aux_slot, hp.eq_iff, ne.symm]
  rw [off j hj]
  symm
  apply Finset.sum_eq_zero
  intro i _
  have ne : j ≠ p i := fun h ↦ hj ⟨i,h.symm⟩
  simp [elementaryVectors_aux_slot, ne]

private theorem elementaryVectors_aux_restrict (S : Set C) (U : BinarySpace C)
    (h : ∀ i, S.indicator (B.row i) ∈ U) (w : C → 𝔽₂) (hw : w ∈ T) :
    S.indicator w ∈ U := by
  have e : w = ∑ i : B.J, w i.val • B.row i :=
    elementaryVectors_aux_expand B id injective_id w hw (fun i hi ↦ (hi ⟨i,rfl⟩).elim)
  have eq : S.indicator w = ∑ i : B.J, w i.val • S.indicator (B.row i) := by
    funext j
    by_cases hj : j ∈ S
    · simpa [Finset.sum_apply,hj] using congrFun e j
    · simp [Finset.sum_apply,hj]
  rw [eq]
  exact U.sum_mem fun i _ ↦ U.smul_mem _ (h i)

omit [Fintype C] in
private theorem elementaryVectors_aux_inside {w : C → 𝔽₂} (hw : Elementary T w)
    {S : Set C} (hs : SplitsAlong T S) {a : C} (h : a ∈ support w) (ha : a ∈ S) :
    support w ⊆ S := by
  apply Set.indicator_eq_self.mp
  apply (Clique.WordPlane.tiny hw (hs w hw.1) ?_).resolve_left
  · intro e
    exact h (by simpa [ha] using congrFun e a)
  intro j hj
  by_cases hj' : j ∈ S
  · simpa [mem_support,hj'] using hj
  simp [mem_support,hj'] at hj

omit [Fintype C] in
private theorem elementaryVectors_aux_sub {K : B.overlapGraph.ConnectedComponent} {i : B.J}
    (hi : i ∈ K.supp) : support (B.row i) ⊆ B.componentSupport K :=
  Set.subset_iUnion₂_of_subset i hi Set.Subset.rfl

omit [Fintype C] in
private theorem elementaryVectors_aux_apart :
    Pairwise fun K L ↦ Disjoint (B.componentSupport K) (B.componentSupport L) := by
  intro K L ne
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,ai⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨j,hj,aj⟩ := Set.mem_iUnion₂.mp hb
  have same : B.overlapGraph.connectedComponentMk i = B.overlapGraph.connectedComponentMk j := by
    by_cases e : i = j
    · rw [e]
    exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
      (show B.overlapGraph.Adj i j from ⟨e, Set.not_disjoint_iff.mpr ⟨a,ai,aj⟩⟩))
  exact ne (((K.mem_supp_iff i).mp hi).symm.trans (same.trans ((L.mem_supp_iff j).mp hj)))

omit [Fintype C] in
private theorem elementaryVectors_aux_le (K : B.overlapGraph.ConnectedComponent) :
    B.componentSpan K ≤ T ⊓ Terminal.only (B.componentSupport K) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨elementaryVectors_aux_mem B i,Terminal.mem_only.mpr (elementaryVectors_aux_sub B hi)⟩

private theorem elementaryVectors_aux_project (K : B.overlapGraph.ConnectedComponent)
    (w) (hw : w ∈ T) : (B.componentSupport K).indicator w ∈ B.componentSpan K := by
  refine elementaryVectors_aux_restrict B _ _ ?_ w hw
  intro i
  by_cases hi : i ∈ K.supp
  · rw [Set.indicator_eq_self.mpr (elementaryVectors_aux_sub B hi)]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  have ne : B.overlapGraph.connectedComponentMk i ≠ K := mt (K.mem_supp_iff i).mpr hi
  have dis : Disjoint (support (B.row i)) (B.componentSupport K) :=
    (elementaryVectors_aux_apart B ne).mono_left (elementaryVectors_aux_sub B
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ i).mpr rfl))
  rw [Set.indicator_eq_zero.mpr dis]
  exact Submodule.zero_mem _

private theorem elementaryVectors_aux_split (K : B.overlapGraph.ConnectedComponent) :
    SplitsAlong T (B.componentSupport K) :=
  fun w hw ↦ (elementaryVectors_aux_le B K (elementaryVectors_aux_project B K w hw)).1

omit [Fintype C] in
private theorem elementaryVectors_aux_indep : iSupIndep B.componentSpan := by
  rw [iSupIndep_def]
  intro K
  have le : (⨆ L, ⨆ _ : L ≠ K, B.componentSpan L) ≤ Terminal.only (B.componentSupport K)ᶜ := by
    refine iSup_le fun L ↦ iSup_le fun ne ↦ ?_
    intro w hw
    have sub := Terminal.mem_only.mp (elementaryVectors_aux_le B L hw).2
    exact Terminal.mem_only.mpr fun a ha ↦ Set.disjoint_left.mp
      (elementaryVectors_aux_apart B ne) (sub ha)
  apply Submodule.disjoint_def.mpr
  intro w hw h
  have sub := Terminal.mem_only.mp (elementaryVectors_aux_le B K hw).2
  have out := Terminal.mem_only.mp (le h)
  exact funext fun a ↦ by_contra fun ne ↦ out (show a ∈ support w from ne) (sub ne)

private theorem elementaryVectors_aux_sum : (⨆ K, B.componentSpan K) = T := by
  refine le_antisymm (iSup_le fun K ↦ (elementaryVectors_aux_le B K).trans inf_le_left) ?_
  intro w hw
  have e : w = ∑ i : B.J, w i.val • B.row i :=
    elementaryVectors_aux_expand B id injective_id w hw (fun i hi ↦ (hi ⟨i,rfl⟩).elim)
  rw [e]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact (le_iSup B.componentSpan (B.overlapGraph.connectedComponentMk i))
    (Submodule.subset_span ⟨i,rfl,rfl⟩)

private theorem elementaryVectors_aux_one (w : C → 𝔽₂) (hw : Elementary T w) :
    ∃ K, w ∈ B.componentSpan K := by
  have ex : ∃ i : B.J, w i.val ≠ 0 := by
    by_contra! all
    exact hw.2.1 (((IsCoordinateBasis.pointwise_iff T B.J).mpr B.bijective).1 w hw.1
      (fun i hi ↦ all ⟨i,hi⟩))
  obtain ⟨i,hi⟩ := ex
  let K := B.overlapGraph.connectedComponentMk i
  have hit : i.val ∈ B.componentSupport K :=
    elementaryVectors_aux_sub B (K := K) (i := i) rfl (by simp [mem_support,elementaryVectors_aux_slot])
  have sub := elementaryVectors_aux_inside hw (elementaryVectors_aux_split B K) hi hit
  have mem := elementaryVectors_aux_project B K w hw.1
  rw [Set.indicator_eq_self.mpr sub] at mem
  exact ⟨K,mem⟩

-- A splitting set meeting a part must contain the whole part.
private theorem elementaryVectors_aux_part {S : Set C} (hS : S ∈ B.parts) :
    S.Nonempty ∧ SplitsAlong T S ∧
      ∀ R, SplitsAlong T R → ∀ a ∈ S, a ∈ R → S ⊆ R := by
  rcases hS with ⟨K,rfl⟩ | ⟨e,rfl,unused⟩
  · obtain ⟨i,hi⟩ := K.nonempty_supp
    refine ⟨⟨i.val,elementaryVectors_aux_sub B hi (by
      simp [mem_support,elementaryVectors_aux_slot])⟩,elementaryVectors_aux_split B K,?_⟩
    intro R split a ha hR b hb
    obtain ⟨j,hj,aj⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨k,hk,bk⟩ := Set.mem_iUnion₂.mp hb
    have reach : B.overlapGraph.Reachable j k := SimpleGraph.ConnectedComponent.exact
      (((K.mem_supp_iff _).mp hj).trans ((K.mem_supp_iff _).mp hk).symm)
    have propagate (l : B.J) (r : Relation.ReflTransGen B.overlapGraph.Adj j l) :
        support (B.row l) ⊆ R := by
      induction r with
      | refl => exact elementaryVectors_aux_inside (elementaryVectors_aux_row B j) split aj hR
      | tail _ adj ih =>
        obtain ⟨d,hd,hd'⟩ := Set.not_disjoint_iff.mp adj.2
        exact elementaryVectors_aux_inside (elementaryVectors_aux_row B _) split hd' (ih hd)
    exact propagate k ((SimpleGraph.reachable_iff_reflTransGen _ _).mp reach) bk
  refine ⟨Set.singleton_nonempty e,elementaryVectors_aux_restrict B _ _ ?_,?_⟩
  · intro i
    have dis : Disjoint (support (B.row i)) {e} :=
      Set.disjoint_singleton_right.mpr (fun h ↦ h (unused i))
    rw [Set.indicator_eq_zero.mpr dis]
    exact T.zero_mem
  rintro R _ a rfl ha
  exact Set.singleton_subset_iff.mpr ha

private theorem elementaryVectors_aux_parts : B.parts = {S | Component T S} := by
  ext S
  constructor
  · intro h
    obtain ⟨ne,split,least⟩ := elementaryVectors_aux_part B h
    refine ⟨ne,split,?_⟩
    rintro R sub ⟨a,ha⟩ closed
    exact sub.antisymm (least R closed a (sub ha) ha)
  intro h
  obtain ⟨⟨a,ha⟩,split,least⟩ := (show Component T S from h)
  have cover : ∃ R ∈ B.parts, a ∈ R := by
    by_cases hit : ∃ i, a ∈ support (B.row i)
    · obtain ⟨i,hi⟩ := hit
      exact ⟨_,.inl ⟨B.overlapGraph.connectedComponentMk i,rfl⟩,
        elementaryVectors_aux_sub B (i := i) rfl hi⟩
    exact ⟨{a},.inr ⟨a,rfl,fun i ↦ not_ne_iff.mp (fun hi ↦ hit ⟨i,hi⟩)⟩,rfl⟩
  obtain ⟨R,hr,ar⟩ := cover
  obtain ⟨ne,closed,sub⟩ := elementaryVectors_aux_part B hr
  exact (least R (sub S split a ar ha) ne closed) ▸ hr

private theorem elementaryVectors_aux_partition : Setoid.IsPartition B.parts := by
  obtain ⟨tag,_,comp⟩ := Clique.splitComponents T
  refine ⟨fun h ↦ (elementaryVectors_aux_part B h).1.ne_empty rfl,?_⟩
  intro a
  let S := tag ⁻¹' {tag a}
  have hs : S ∈ B.parts := by rw [elementaryVectors_aux_parts]; exact comp a
  refine ⟨S,⟨hs,rfl⟩,?_⟩
  rintro R ⟨hr,ha⟩
  obtain ⟨ne,closed,sub⟩ := elementaryVectors_aux_part B hr
  exact (comp a).2.2 R (sub S (comp a).2.1 a ha rfl) ne closed

private theorem elementaryVectors_aux_connected :
    B.parts.ncard = 1 ↔ Nonempty C ∧ NoSplitting T := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨S,eq⟩
    have hs : S ∈ B.parts := eq.symm ▸ Set.mem_singleton _
    obtain ⟨⟨a,_⟩,_,least⟩ := elementaryVectors_aux_part B hs
    have full (b : C) : b ∈ S := by
      obtain ⟨R,⟨hr,hb⟩,_⟩ := (elementaryVectors_aux_partition B).2 b
      rw [eq,Set.mem_singleton_iff] at hr
      exact hr ▸ hb
    refine ⟨⟨a⟩, ?_⟩
    rintro R ⟨b,hb⟩ split
    exact Set.eq_univ_of_forall fun c ↦ least R split b (full b) hb (full c)
  rintro ⟨⟨a⟩,no⟩
  refine ⟨Set.univ,?_⟩
  rw [elementaryVectors_aux_parts]
  exact Set.Subset.antisymm (fun S hs ↦ no S hs.1 hs.2.1)
    (Set.singleton_subset_iff.mpr ⟨⟨a,Set.mem_univ _⟩,fun _ h ↦ by simpa using h,
      fun R _ ne split ↦ no R ne split⟩)

private theorem elementaryVectors_aux_together (conn : B.parts.ncard = 1)
    (α β : T →ₗ[𝔽₂] 𝔽₂) (ha : α ≠ 0) (hb : β ≠ 0) :
    ∃ w : T, Elementary T w.val ∧ α w = 1 ∧ β w = 1 := by
  obtain ⟨⟨a⟩,no⟩ := (elementaryVectors_aux_connected B).mp conn
  have comp : Clique.Component T Set.univ :=
    ⟨⟨a,Set.mem_univ _⟩,fun _ h ↦ by simpa using h,fun R _ ne split ↦ no R ne split⟩
  have full : Block.center T (Set.univ)ᶜ = T := by ext z; rw [Clique.Section.mem]; simp
  obtain ⟨f,hf⟩ := α.exists_extend
  obtain ⟨g,hg⟩ := β.exists_extend
  have active (l : (C → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (h : l.comp T.subtype ≠ 0) :
      ∃ w ∈ T, l w ≠ 0 := by
    by_contra! zero
    exact h (LinearMap.ext fun x ↦ zero x x.property)
  have both := Clique.together T Set.univ comp f g
  rw [full] at both
  obtain ⟨w,hw,h₁,h₂⟩ := both (active _ (hf.trans_ne ha)) (active _ (hg.trans_ne hb))
  rw [← hf, ← hg]
  exact ⟨⟨w,hw.1⟩,hw,Relations.nz_one h₁,Relations.nz_one h₂⟩

-- At a shared coordinate of two neighbors, no third path row can contribute.
omit [Fintype C] in
private theorem elementaryVectors_aux_edge {l : ℕ} (P : SimpleGraph.pathGraph l ↪g B.overlapGraph)
    {i j : Fin l} (e : (SimpleGraph.pathGraph l).Adj i j) :
    ∃ a : C, ∀ q : Fin l → 𝔽₂,
      (∑ k, q k • B.row (P k)) a = q i + q j := by
  obtain ⟨a,ai,aj⟩ := Set.not_disjoint_iff.mp (P.map_adj_iff.mpr e).2
  refine ⟨a,?_⟩
  intro q
  rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ {i,j}), Finset.sum_pair e.ne]
  · simp [Relations.nz_one ai,Relations.nz_one aj]
  intro k _ hk
  have off : B.row (P k) a = 0 := by
    by_contra hit
    have adj (t : Fin l) (ht : t ∈ ({i,j} : Finset (Fin l))) (ha : a ∈ support (B.row (P t))) :
        (SimpleGraph.pathGraph l).Adj k t := by
      have ne : k ≠ t := fun h ↦ hk (h.symm ▸ ht)
      exact P.map_adj_iff.mp ⟨P.injective.ne ne,Set.not_disjoint_iff.mpr ⟨a,hit,ha⟩⟩
    have ki := SimpleGraph.pathGraph_adj.mp (adj i (by simp) ai)
    have kj := SimpleGraph.pathGraph_adj.mp (adj j (by simp) aj)
    have ij := SimpleGraph.pathGraph_adj.mp e
    omega
  rw [Pi.smul_apply,off,smul_zero]

omit [Fintype C] in
private theorem elementaryVectors_aux_path (l : ℕ) (pos : 0 < l)
    (P : SimpleGraph.pathGraph l ↪g B.overlapGraph) :
    let s := ∑ i, B.row (P i)
    (∀ w ∈ T, w ≠ 0 → support w ⊆ support s → w = s) ∧ Elementary T s := by
  intro s
  let t : Fin l := ⟨0,pos⟩
  have nz : s ≠ 0 := by
    have one : s (P t).val = 1 := by
      unfold s
      rw [Finset.sum_apply,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      · simp [elementaryVectors_aux_slot]
      intro i _ ne
      simp [elementaryVectors_aux_slot,P.injective.eq_iff,ne.symm]
    exact fun h ↦ one_ne_zero (one.symm.trans (congrFun h _))
  have unique (w : C → 𝔽₂) (hw : w ∈ T) (nw : w ≠ 0) (sub : support w ⊆ support s) :
      w = s := by
    let q : Fin l → 𝔽₂ := fun i ↦ w (P i).val
    have off (j : B.J) (hj : j ∉ Set.range P) : w j.val = 0 := by
      by_contra hit
      apply sub (show j.val ∈ support w from hit)
      unfold s
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have ne : j ≠ P i := fun h ↦ hj ⟨i,h.symm⟩
      simp [elementaryVectors_aux_slot,ne]
    have eq : w = ∑ i, q i • B.row (P i) :=
      elementaryVectors_aux_expand B P P.injective w hw off
    have step {i j : Fin l} (e : (SimpleGraph.pathGraph l).Adj i j) : q i = q j := by
      obtain ⟨a,read⟩ := elementaryVectors_aux_edge B P e
      have zero : s a = 0 := by
        simpa [s,CharTwo.add_self_eq_zero] using read (fun _ ↦ 1)
      have away : w a = 0 := by_contra fun h ↦ sub (show a ∈ support w from h) zero
      exact Relations.sum_zero.mp ((read q).symm.trans ((congrFun eq a).symm.trans away))
    have same (i : Fin l) : q t = q i := by
      have walk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
        (SimpleGraph.preconnected_pathGraph l t i)
      induction walk with
      | refl => rfl
      | tail _ e ih => exact ih.trans (step e)
    have qt : q t ≠ 0 := by
      intro h
      apply nw
      rw [eq]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← same i,h,zero_smul]
    have ones (i : Fin l) : q i = 1 := (same i).symm.trans (Relations.nz_one qt)
    simpa only [ones,one_smul] using eq
  exact ⟨unique,T.sum_mem (fun i _ ↦ elementaryVectors_aux_mem B (P i)),nz,
    fun w hw nw sub ↦ (unique w hw nw sub).symm ▸ Set.Subset.rfl⟩

end

/-- Lemma C.1 (Elementary vectors). The rows are elementary and elementary vectors
span. The overlap components give disjoint supports and a direct sum, with an
intrinsic partition including unused coordinates. There is one part exactly when
C is nonempty and T has no nontrivial splitting. The sum along an induced path is the unique
nonzero vector supported on its support. In a connected space an elementary
vector can meet two nonzero forms simultaneously. Every elementary vector
occurs as a row of some coordinate basis. -/
theorem elementaryVectors {C : Type} [Fintype C] (T : BinarySpace C) (B : CoordinateBasis T) :
    (∀ i, Elementary T (B.row i)) ∧ Submodule.span 𝔽₂ {w | Elementary T w} = T ∧
    (Pairwise fun K L ↦ Disjoint (B.componentSupport K) (B.componentSupport L)) ∧
    iSupIndep B.componentSpan ∧ (⨆ K, B.componentSpan K) = T ∧
    (∀ w, Elementary T w → ∃ K, w ∈ B.componentSpan K) ∧
    Setoid.IsPartition B.parts ∧ B.parts = {S | Component T S} ∧
    (∀ B' : CoordinateBasis T, B.parts = B'.parts) ∧
    (B.parts.ncard = 1 ↔ Nonempty C ∧ NoSplitting T) ∧
    (∀ (l : ℕ), 0 < l → ∀ P : SimpleGraph.pathGraph l ↪g B.overlapGraph,
      let s := ∑ i, B.row (P i)
      (∀ w ∈ T, w ≠ 0 → support w ⊆ support s → w = s) ∧ Elementary T s) ∧
    (B.parts.ncard = 1 → ∀ α α' : T →ₗ[𝔽₂] 𝔽₂, α ≠ 0 → α' ≠ 0 →
      ∃ w : T, Elementary T w.val ∧ α w = 1 ∧ α' w = 1) ∧
    (∀ w, Elementary T w → ∃ (B' : CoordinateBasis T) (i : B'.J), B'.row i = w) := by
  refine ⟨elementaryVectors_aux_row B, ?_, elementaryVectors_aux_apart B,
    elementaryVectors_aux_indep B, elementaryVectors_aux_sum B, elementaryVectors_aux_one B,
    elementaryVectors_aux_partition B, elementaryVectors_aux_parts B,
    fun B' ↦ (elementaryVectors_aux_parts B).trans (elementaryVectors_aux_parts B').symm,
    elementaryVectors_aux_connected B, elementaryVectors_aux_path B, elementaryVectors_aux_together B,
    ?_⟩
  · exact le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) (Relations.span_elementary T)
  intro w hw
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hw.2.1
  obtain ⟨B',i,_,eq⟩ := elementaryVectors_aux_basis w hw b hb
  exact ⟨B',i,eq⟩

/-- Lemma C.2 (Exact traces). For a component F modulo 𝓗 and two nonzero forms on
B_F, a sublist of F traces exactly a line on which both read one. The forms are
extended to W and required to be nonzero on B_F itself. -/
theorem exactTraces {X W : Type} [Fintype X] [AddCommGroup W] [Module 𝔽₂ W]
    (x : X → W) (𝓗 : Submodule 𝔽₂ W) (F : Set X) (hF : Component (relations x 𝓗) F)
    (α α' : W →ₗ[𝔽₂] 𝔽₂) (hα : ∃ v ∈ traceSpace x 𝓗 F, α v ≠ 0)
    (hα' : ∃ v ∈ traceSpace x 𝓗 F, α' v ≠ 0) :
    ∃ S ⊆ F, ∃ v : W, traceSpace x 𝓗 S = Submodule.span 𝔽₂ {v} ∧
      α v = 1 ∧ α' v = 1 := by
  let m := Terminal.combination x
  have span (S : Set X) : columnSpan x S = (Terminal.only S).map m := by
    rw [← Terminal.lin_columns]
    simp only [m, Terminal.combination_single]
    rfl
  have lifts (f : W →ₗ[𝔽₂] 𝔽₂) (hf : ∃ v ∈ traceSpace x 𝓗 F, f v ≠ 0) :
      ∃ w ∈ Pair.onSet (relations x 𝓗) F, (f.comp m) w ≠ 0 := by
    rw [traceSpace, span] at hf
    obtain ⟨_, ⟨⟨w, hw, rfl⟩, h⟩, ne⟩ := hf
    exact ⟨w, Pair.mem_onSet.mpr ⟨h, Terminal.mem_only.mp hw⟩, ne⟩
  obtain ⟨w, hw, ha, hb⟩ := Clique.together _ _ hF (α.comp m) (α'.comp m)
    (lifts α hα) (lifts α' hα')
  obtain ⟨hm, sub⟩ := Pair.mem_onSet.mp hw.1
  have one : ∀ a : 𝔽₂, a ≠ 0 → a = 1 := by decide
  refine ⟨support w, sub, m w, ?_, one _ ha, one _ hb⟩
  rw [traceSpace, span]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨⟨w, Terminal.mem_only.mpr Set.Subset.rfl, rfl⟩, hm⟩))
  rintro _ ⟨⟨u, hu, rfl⟩, h⟩
  by_cases zero : u = 0
  · rw [zero, map_zero]
    exact Submodule.zero_mem _
  have small := Terminal.mem_only.mp hu
  have same := hw.2.2 u (Pair.mem_onSet.mpr ⟨h, small.trans sub⟩) zero small
  rw [Relations.bits_equal (Set.Subset.antisymm small same)]
  exact Submodule.mem_span_singleton_self _

private theorem starPlanes_aux_even {V : Type} [Fintype V] {T : Set V} {z : V → 𝔽₂} :
    z ∈ evenOn T ↔ support z ⊆ T ∧ Even (support z).ncard := by
  rw [evenOn, Submodule.mem_inf, ev, evenSpace, LinearMap.mem_ker, LinearMap.mem_ker]
  simp only [LinearMap.sum_apply, LinearMap.proj_apply, Pair.sum_eq_support_card,
    Nat.card_coe_set_eq, ZMod.natCast_eq_zero_iff_even]
  rw [and_comm]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · intro h i hi
    by_contra no
    exact hi (congrFun h ⟨i,no⟩)
  intro sub
  exact funext fun i ↦ by_contra fun ne ↦ i.property (sub (show i.val ∈ support z from ne))

private theorem starPlanes_aux_pairs {V : Type} [Fintype V] {T : Set V}
    (ht : T.ncard = 3) {x y : V → 𝔽₂} (hx : x ∈ evenOn T) (hy : y ∈ evenOn T)
    (size : (support x).ncard = 2) {u : V} (hu : u ∈ T) (xu : x u = 0) (yu : y u ≠ 0) :
    ({x, y, x+y} : Set (V → 𝔽₂)) = {z : V → 𝔽₂ | support z ⊆ T ∧ (support z).ncard = 2} := by
  have pair_of (z : V → 𝔽₂) (hz : z ∈ evenOn T) (ne : z ≠ 0) :
      support z ⊆ T ∧ (support z).ncard = 2 := by
    obtain ⟨sub, k, hk⟩ := starPlanes_aux_even.mp hz
    have pos : 0 < (support z).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (Function.ne_iff.mp ne)
    have le := Set.ncard_le_ncard sub
    exact ⟨sub, by omega⟩
  have unique (z : V → 𝔽₂) (hz : z ∈ evenOn T) (ne : z ≠ 0) (zero : z u = 0) :
      z = x := by
    have eq (w : V → 𝔽₂) (hw : support w ⊆ T) (nw : (support w).ncard = 2)
        (zero : w u = 0) : support w = T \ {u} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · exact fun i hi ↦ ⟨hw hi, fun e ↦ hi ((show i = u from e).symm ▸ zero)⟩
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu), ht, Set.ncard_singleton, nw]
    obtain ⟨sub, sz⟩ := pair_of z hz ne
    exact Relations.bits_equal ((eq z sub sz zero).trans
      (eq x (starPlanes_aux_even.mp hx).1 size xu).symm)
  apply Set.Subset.antisymm
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨(starPlanes_aux_even.mp hx).1, size⟩
    · exact pair_of _ hy (fun e ↦ yu (congrFun e u))
    · exact pair_of _ ((evenOn T).add_mem hx hy)
        (fun e ↦ yu (by simpa [xu] using congrFun e u))
  rintro z ⟨sub, sz⟩
  have hz : z ∈ evenOn T := starPlanes_aux_even.mpr ⟨sub, by rw [sz]; decide⟩
  by_cases zero : z u = 0
  · exact Or.inl (unique _ hz (by rintro rfl; simp at sz) zero)
  right
  by_cases eq : z = y
  · exact Or.inl eq
  have h := unique (z-y) ((evenOn T).sub_mem hz hy) (sub_ne_zero.mpr eq)
    (by rw [Pi.sub_apply, Relations.nz_one zero, Relations.nz_one yu, sub_self])
  exact Or.inr (sub_eq_iff_eq_add.mp h)

private theorem starPlanes_aux_independent {A W : Type} [Fintype A] [AddCommGroup W]
    [Module 𝔽₂ W] (v : A → W) (P : Set A)
    (kill : ∀ w ∈ LinearMap.ker (columnSum v), support w ⊆ P → w = 0) :
    LinearIndependent 𝔽₂ (fun i : P ↦ v i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let w : A → 𝔽₂ := ∑ i : P, g i • Pi.single i.val 1
  have mem : w ∈ LinearMap.ker (columnSum v) := by
    change Terminal.combination v w = 0
    simp only [w, map_sum, map_smul, Terminal.combination_single]
    exact hg
  have sub : support w ⊆ P := by
    intro a ha
    by_contra out
    apply ha
    unfold w
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have ne : a ≠ i.val := fun e ↦ out (e.symm ▸ i.property)
    rw [Pi.smul_apply, Pi.single_eq_of_ne ne, smul_zero]
  intro i
  have h : w i.val = 0 := congrFun (kill w mem sub) i.val
  unfold w at h
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · simpa using h
  intro j _ ne
  rw [Pi.smul_apply, Pi.single_eq_of_ne (show i.val ≠ j.val from
    fun e ↦ ne (Subtype.ext e.symm)), smul_zero]

private theorem starPlanes_aux_reduce {A W : Type} [Fintype A] [AddCommGroup W]
    [Module 𝔽₂ W] (v : A → W) (P : Set A) (w : A → 𝔽₂) (a d : A)
    (h : support (w - pair a d) ⊆ P) :
    let π := (columnSpan v P).mkQ
    π (v a) + π (v d) = π (columnSum v w) := by
  have mem : Terminal.combination v (w - pair a d) ∈ columnSpan v P := by
    have hmap : columnSpan v P = (Terminal.only P).map (Terminal.combination v) := by
      rw [← Terminal.lin_columns]
      simp only [Terminal.combination_single]
      rfl
    rw [hmap]
    exact ⟨_, Terminal.mem_only.mpr h, rfl⟩
  rw [map_sub, pair, map_add, Terminal.combination_single, Terminal.combination_single] at mem
  dsimp only
  symm
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr mem

private theorem starPlanes_aux_contract {E Θ D G : Type} [Fintype E] [Fintype Θ]
    [AddCommGroup G] [Module 𝔽₂ G] (Y : GraphicFrame E Θ D) (η : E → G) (c : D)
    (x y : Cell Y c → 𝔽₂)
    (only : ∀ w ∈ privateDependencies Y c, support w ⊆ support x ∪ support y →
      w = 0 ∨ w = x ∨ w = y ∨ w = x+y)
    (a b d : Cell Y c) (ht : ThreeTypes x y a b d) :
    StarContraction Y c η x y a b d := by
  obtain ⟨⟨xa,ya⟩,⟨xb,yb⟩,xd,yd⟩ := (show (x a = 1 ∧ y a = 0) ∧
      (x b = 0 ∧ y b = 1) ∧ x d = 1 ∧ y d = 1 by simpa [ThreeTypes] using ht)
  have ad : a ≠ d := by rintro rfl; exact zero_ne_one (ya.symm.trans yd)
  have bd : b ≠ d := by rintro rfl; exact zero_ne_one (xb.symm.trans xd)
  let P := (support x ∪ support y) \ {a,b,d}
  have reduce (w : Cell Y c → 𝔽₂) (sub : support w ⊆ support x ∪ support y)
      (i : Cell Y c) (wi : w i = 1) (wd : w d = 1) (id' : i ≠ d)
      (zero : ∀ j ∈ ({a,b} : Set (Cell Y c)), j ≠ i → w j = 0) :
      support (w - pair i d) ⊆ P := by
    intro j hj
    have eq : w j ≠ pair i d j := fun h ↦ hj (by rw [Pi.sub_apply,h,sub_self])
    by_cases ji : j = i
    · subst j
      exact (eq (by simp [pair,wi,id'])).elim
    by_cases jd : j = d
    · subst j
      exact (eq (by simp [pair,wd,id'.symm])).elim
    have hit : w j ≠ 0 := by simpa [pair,ji,jd] using eq
    refine ⟨sub hit, ?_⟩
    rintro (ja|jb|jd')
    · exact hit (zero j (Or.inl ja) ji)
    · exact hit (zero j (Or.inr jb) ji)
    · exact jd jd'
  let v := fun e : Cell Y c ↦ (Y.column e, η e)
  have first := starPlanes_aux_reduce v P x a d
    (reduce x Set.subset_union_left a xa xd ad (by
      rintro j (rfl|rfl) ne
      · exact (ne rfl).elim
      · exact xb))
  have second := starPlanes_aux_reduce v P y b d
    (reduce y Set.subset_union_right b yb yd bd (by
      rintro j (rfl|rfl) ne
      · exact ya
      · exact (ne rfl).elim))
  refine ⟨starPlanes_aux_independent (fun e : Cell Y c ↦ (Y.column e).2 c) P ?_, first, second, ?_⟩
  · intro w hw sub
    have wa : w a = 0 := by_contra fun h ↦ (sub h).2 (by simp)
    have wb : w b = 0 := by_contra fun h ↦ (sub h).2 (by simp)
    rcases only w hw (sub.trans Set.sdiff_subset) with rfl|rfl|rfl|rfl
    · rfl
    · exact (one_ne_zero (xa.symm.trans wa)).elim
    · exact (one_ne_zero (yb.symm.trans wb)).elim
    · simp [xa,ya] at wa
  dsimp only at first second ⊢
  rw [← first, ← second, add_add_add_comm, Terminal.twice, add_zero]

/-- Lemma C.3 (Star planes). In a connected cell reading the plane of a triple,
every elementary private dependency reading a pair belongs to a plane with just
three nonzero dependencies on its support, all elementary and reading the three
pairs. All nonzero types occur. Keeping any one position of each type gives
independent private parts on the contracted set and the three star identities. -/
theorem starPlanes {E Θ D G : Type} [Fintype E] [Fintype Θ] [Fintype D]
    [AddCommGroup G] [Module 𝔽₂ G] [Fintype G]
    (Y : GraphicFrame E Θ D) (hY : Y.SmallCells) (η : E → G) (c : D) (T : Set Θ)
    (hT : T.ncard = 3) (hconn : NoSplitting (privateDependencies Y c))
    (hread : (privateDependencies Y c).map (reading Y c) = evenOn T)
    (x : Cell Y c → 𝔽₂) (hx : Elementary (privateDependencies Y c) x)
    (hpair : (support (reading Y c x)).ncard = 2) :
    ∃ y ∈ privateDependencies Y c,
      finrank 𝔽₂ (Submodule.span 𝔽₂ {x, y}) = 2 ∧
      {w | w ∈ privateDependencies Y c ∧ w ≠ 0 ∧ support w ⊆ support x ∪ support y} =
        {x, y, x + y} ∧
      (∀ w ∈ ({x, y, x + y} : Set (Cell Y c → 𝔽₂)), Elementary (privateDependencies Y c) w) ∧
      reading Y c '' {x, y, x + y} = {z : Θ → 𝔽₂ | support z ⊆ T ∧ (support z).ncard = 2} ∧
      (∃ a b d, ThreeTypes x y a b d) ∧
      ∀ a b d, ThreeTypes x y a b d → StarContraction Y c η x y a b d := by
  let A := privateDependencies Y c
  let f := reading Y c
  have im (z) (hz : z ∈ A) : f z ∈ evenOn T :=
    hread ▸ (show f z ∈ A.map f from ⟨_,hz,rfl⟩)
  -- Reading the third vertex detects precisely the pairs different from the first.
  obtain ⟨u,hu,out⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hpair.trans_lt
    (show 2 < T.ncard by omega))
  have xu : f x u = 0 := not_ne_iff.mp out
  obtain ⟨v,hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (support (f x)).ncard by
    change 0 < (support (reading Y c x)).ncard
    omega)
  have uv : u ≠ v := fun e ↦ out (e.symm ▸ hv)
  have pairmem : Relations.pair u v ∈ A.map f := by
    rw [show A.map f = evenOn T from hread, starPlanes_aux_even, Relations.support_pair uv,
      Set.ncard_pair uv]
    exact ⟨Set.insert_subset hu (Set.singleton_subset_iff.mpr ((starPlanes_aux_even.mp
      (im x hx.1)).1 hv)), by decide⟩
  obtain ⟨w,hw,ew⟩ := pairmem
  have hit : f w u ≠ 0 := by rw [ew]; simp [Relations.pair, uv]
  have component : Clique.Component A Set.univ :=
    ⟨⟨(Function.ne_iff.mp hx.2.1).choose, Set.mem_univ _⟩,
      fun z hz ↦ by simpa using hz, fun R _ ne h ↦ hconn R ne h⟩
  have full : Block.center A (Set.univ)ᶜ = A := by
    ext z
    rw [Clique.Section.mem]
    simp
  have grow := Clique.growWord A Set.univ component
  dsimp only at grow
  rw [full] at grow
  obtain ⟨y,hy,live⟩ := grow x hx ((LinearMap.proj u).comp f) xu ⟨w,hw,hit⟩
  change f y u ≠ 0 at live
  let W := Block.center A (support x ∪ support y)ᶜ
  have xm : x ∈ W := Clique.Section.mem.mpr ⟨hx.1,Set.subset_union_left⟩
  have ym : y ∈ W := Clique.Section.mem.mpr ⟨hy.1,Set.subset_union_right⟩
  have only (z) (hz : z ∈ A) (sub : support z ⊆ support x ∪ support y) :
      z = 0 ∨ z = x ∨ z = y ∨ z = x+y := by
    rw [add_comm x y]
    exact Clique.WordPlane.four hx hy (Clique.Section.mem.mpr ⟨hz,sub⟩)
  have span : Submodule.span 𝔽₂ {x,y} = W := by
    refine le_antisymm (Submodule.span_le.mpr (Set.insert_subset xm
      (Set.singleton_subset_iff.mpr ym))) ?_
    have mx : x ∈ Submodule.span 𝔽₂ {x,y} := Submodule.subset_span (by simp)
    have my : y ∈ Submodule.span 𝔽₂ {x,y} := Submodule.subset_span (by simp)
    intro z hz
    rcases only z hz.1 (Clique.Section.mem.mp hz).2 with rfl|rfl|rfl|rfl
    · exact Submodule.zero_mem _
    · exact mx
    · exact my
    · exact Submodule.add_mem _ mx my
  obtain ⟨dim,elem⟩ := Clique.wordPlane A x y hx hy
  have mem : ∀ z ∈ ({x,y,x+y} : Set _), z ∈ W ∧ z ≠ 0 := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨xm,hx.2.1⟩
    · exact ⟨ym, fun e ↦ live (by rw [e,map_zero]; rfl)⟩
    · exact ⟨W.add_mem xm ym, fun e ↦ live (by
        have h := congrArg (fun z ↦ f z u) e
        simpa [xu] using h)⟩
  refine ⟨y, hy.1, ?_, ?_, fun z hz ↦ elem z (mem z hz).1 (mem z hz).2, ?_, ?_,
    starPlanes_aux_contract Y η c x y only⟩
  · rw [span]
    exact dim
  · ext z
    constructor
    · rintro ⟨hz,nz,sub⟩
      exact (only z hz sub).resolve_left nz
    intro hz
    obtain ⟨hm,nz⟩ := mem z hz
    exact ⟨hm.1,nz,(Clique.Section.mem.mp hm).2⟩
  · rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, map_add]
    exact starPlanes_aux_pairs hT (im _ hx.1) (im _ hy.1) hpair hu xu live
  obtain ⟨d,hd,yd⟩ := hy.2.2.1
  obtain ⟨a,ha,ya⟩ := hy.2.2.2
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp (show ¬ support y ⊆ support x from
    fun sub ↦ hy.2.1.2.1 ((Clique.WordPlane.erase_zero _ _).mpr sub))
  exact ⟨a,b,d, Prod.ext (Relations.nz_one ha) ya, Prod.ext (not_ne_iff.mp nb)
    (Relations.nz_one hb), Prod.ext (Relations.nz_one hd) yd⟩

/-- Lemma C.4 (Enclosures). The order bounds the number of branches met. Below p
the join and meet are enclosures with the same total order, giving subadditivity
of ρ. When 2ρ < p there is a greatest minimum enclosure. Outside such a first
side a free set of size less than p − 1 extends freely. The bounds j on ρ are
arbitrary, so taking the least ones recovers the inequalities for ρ itself. -/
theorem enclosures {V : Type} [Fintype V] {p : ℕ} (H : SimpleGraph V) (K : CliqueModel H p) :
    (∀ I B, Encloses K ∅ I B →
      {i | ¬ Disjoint (K.branch i) I}.ncard ≤ (I ∩ B).ncard) ∧
    (∀ I₁ B₁ I₂ B₂, Encloses K ∅ I₁ B₁ → Encloses K ∅ I₂ B₂ →
      (I₁ ∩ B₁).ncard + (I₂ ∩ B₂).ncard < p →
      Encloses K ∅ (I₁ ∪ I₂) (B₁ ∩ B₂) ∧ Encloses K ∅ (I₁ ∩ I₂) (B₁ ∪ B₂) ∧
        ((I₁ ∪ I₂) ∩ (B₁ ∩ B₂)).ncard + ((I₁ ∩ I₂) ∩ (B₁ ∪ B₂)).ncard =
          (I₁ ∩ B₁).ncard + (I₂ ∩ B₂).ncard) ∧
    (∀ S₁ S₂ j₁ j₂, RhoLe K S₁ j₁ → RhoLe K S₂ j₂ → j₁ + j₂ < p →
      RhoLe K (S₁ ∪ S₂) (j₁ + j₂)) ∧
    (∀ S j, RhoLe K S j → 2 * j < p → ∃ I B, GreatestMinimum K S I B) ∧
    (∀ S I B v, Free K S → S.ncard + 1 < p → GreatestMinimum K S I B →
      v ∉ I → Free K (insert v S)) := by
  -- Ignore the edge bit. Every edge of H is available with either label.
  let G : Signed.Net V := ⟨fun u v _ ↦ H.Adj u v, fun _ _ _ h ↦ h.symm, fun _ _ _ h ↦ h.ne⟩
  have full : Signed.Full G K.branch := by
    refine ⟨fun i ↦ Set.nonempty_coe_sort.mp (K.connected i).nonempty, K.disjoint, ?_,
      fun i j h ↦ ⟨0, K.adjacent h⟩⟩
    intro i x hx y hy
    have walk {a b : K.branch i} (w : (H.induce (K.branch i)).Walk a b) :
        Signed.Joined G (K.branch i) a.val b.val := by
      induction w with
      | @nil v => exact Signed.Joined.refl v.property
      | @cons a b _ edge _ ih =>
        exact (Signed.Joined.single (G := G) (b := 0) edge a.property b.property).trans ih
    exact walk ((K.connected i) ⟨x, hx⟩ ⟨y, hy⟩).some
  have enc (S I B : Set V) : Routing.Encloses G K.branch S I B ↔ Encloses K S I B :=
    ⟨fun h ↦ ⟨⟨h.1.cover, fun _ _ e ↦ h.1.edge (b := 0) e⟩, h.2⟩,
     fun h ↦ ⟨⟨h.1.1, fun _ _ _ e ↦ h.1.2 e⟩, h.2⟩⟩
  have low (S : Set V) (j : ℕ) : Routing.Low G K.branch S j ↔ RhoLe K S j := by
    simp only [Routing.Low, RhoLe, enc]
  refine ⟨fun I B he ↦ Routing.hitBound G _ _ I B full ((enc _ _ _).mpr he), ?_, ?_, ?_, ?_⟩
  · intro I B X Y a b small
    have corners := Routing.corner G K.branch ∅ ∅ I B X Y full ((enc _ _ _).mpr a)
      ((enc _ _ _).mpr b) (by simpa using small)
    simpa only [enc, Set.empty_union, Set.empty_inter] using corners
  · intro S T j k a b small
    exact (low _ _).mp (Routing.lowUnion G _ S T j k full ((low _ _).mpr a)
      ((low _ _).mpr b) (by simpa using small))
  · intro S j h small
    obtain ⟨I, B, best, _, greatest⟩ :=
      Routing.largest G _ S j full ((low _ _).mpr h) (by simpa using small)
    simp only [Routing.Least, enc] at best greatest
    exact ⟨I, B, best, greatest⟩
  intro S I B v free small greatest out
  have fresh : v ∉ S := fun h ↦ out (greatest.1.1.2.1 h)
  refine ⟨(low _ _).mp (Routing.selfLow full ?_), ?_⟩
  · simpa [Set.ncard_insert_of_notMem fresh] using small
  intro X Y h
  rw [Set.ncard_insert_of_notMem fresh]
  by_contra! less
  obtain ⟨hv, sub⟩ := Set.insert_subset_iff.mp h.2.1
  exact out (greatest.2 X Y ⟨⟨h.1, sub, h.2.2⟩, fun A D he ↦
    (Nat.le_of_lt_succ less).trans (free.2 A D he)⟩ hv)

section
variable {V : Type} [Fintype V]

omit [Fintype V] in
private theorem parityCells_aux_support (Y : Set V) :
    support (Y.indicator (fun _ ↦ (1 : 𝔽₂))) = Y := by
  ext i
  by_cases h : i ∈ Y <;> simp [mem_support,h]

private theorem parityCells_aux_assign (H : SimpleGraph V) (T : Set V)
    (bound : FourNeighbors H T) (Y : Set V) (large : 4 ≤ Y.ncard) :
    let z := Y.indicator (fun _ ↦ (1 : 𝔽₂))
    ∃ g : V → V, (∀ v ∈ T, g v = v) ∧ (∀ v, g v ∈ T) ∧
      3 ≤ (support (Relations.collapse g z)).ncard ∧
      ∀ B : BinarySpace V, (∀ u v, H.Adj u v → g u = g v → pair u v ∈ B) →
        ∀ u, pair u (g u) ∈ B := by
  intro z
  obtain ⟨J,sub,size⟩ := Set.exists_subset_card_eq (show 3 ≤ Y.ncard by omega)
  let N := fun u ↦ {v | (v = u ∨ H.Adj u v) ∧ v ∉ J}
  have board : Terminal.Board Tᶜ T J N z := by
    refine ⟨disjoint_compl_left, by rwa [show support z = Y from parityCells_aux_support Y],
      by simp, fun _ _ _ hv ↦ ⟨by simp,hv.2⟩, fun _ _ h ↦ ⟨.inl rfl,h⟩, ?_⟩
    intro S hs ne
    let F := {v | v ∉ S ∧ ∃ u ∈ S, H.Adj u v}
    have cover : S ∪ F ⊆ Terminal.hood N S ∪ J := by
      intro v hv
      by_cases mark : v ∈ J
      · exact .inr mark
      rcases hv with hv|⟨_,u,hu,h⟩
      · exact .inl ⟨v,hv,.inl rfl,mark⟩
      · exact .inl ⟨u,hu,.inr h,mark⟩
    have le := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_union_eq (show Disjoint S F from
      Set.disjoint_left.mpr fun _ h k ↦ k.1 h)] at le
    have : 4 ≤ F.ncard := bound S hs ne
    omega
  obtain ⟨g,p⟩ := Terminal.parityCells _ _ _ _ _ board
  refine ⟨g,p.fixes,?_,size.symm.trans_le p.odd,?_⟩
  · intro v
    by_cases h : v ∈ T
    · rwa [p.fixes v h]
    exact p.sends v h
  intro B edges u
  have le : Terminal.Bonds Tᶜ N g ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,⟨rfl|adj,_⟩,eq,rfl⟩
    · rw [Relations.self_pair]
      exact B.zero_mem
    · exact edges a b adj eq
  by_cases h : u ∈ T
  · rw [p.fixes u h]
    exact (show Relations.pair u u ∈ B by rw [Relations.self_pair]; exact B.zero_mem)
  exact le (p.paths u h)

private theorem parityCells_aux_connected (H : SimpleGraph V) (g : V → V)
    (paths : ∀ B : BinarySpace V, (∀ u v, H.Adj u v → g u = g v → pair u v ∈ B) →
      ∀ u, pair u (g u) ∈ B) (t : V) (fix : g t = t) :
    (H.induce (Block.fiber g t)).Connected := by
  let C := Block.fiber g t
  let root : C := ⟨t,fix⟩
  let G := H.induce C
  -- Every edge inside a fiber has even intersection with the reachable part.
  let S : Set V := {u | ∃ h : u ∈ C, G.Reachable root ⟨u,h⟩}
  have step {u v} (e : H.Adj u v) (eq : g u = g v) (h : u ∈ S) : v ∈ S := by
    obtain ⟨hu,r⟩ := h
    have hv : v ∈ C := eq.symm.trans (show g u = t from hu)
    exact ⟨hv,r.trans (SimpleGraph.Adj.reachable
      (show G.Adj ⟨u,hu⟩ ⟨v,hv⟩ from e))⟩
  have le : ∀ u, pair u (g u) ∈ LinearMap.ker (Relations.parity S) := by
    apply paths
    intro u v e eq
    exact LinearMap.mem_ker.mpr (Relations.parity_pair_zero.mpr
      ⟨step e eq, step e.symm eq.symm⟩)
  have hit (v : C) : G.Reachable root v := by
    have iff := Relations.parity_pair_zero.mp (LinearMap.mem_ker.mp (le v))
    have h : v.val ∈ S := iff.mpr (by
      rw [show g v = t from v.property]
      exact ⟨fix,SimpleGraph.Reachable.refl root⟩)
    obtain ⟨_,r⟩ := h
    exact r
  let _ : Nonempty C := ⟨root⟩
  exact ⟨fun u v ↦ (hit u).symm.trans (hit v)⟩

private theorem parityCells_aux_odd (g : V → V) (Y : Set V) (u : V) :
    Odd ((Block.fiber g u ∩ Y).ncard) ↔
      u ∈ support (Relations.collapse g (Y.indicator (fun _ ↦ (1 : 𝔽₂)))) := by
  rw [mem_support, Relations.collapse_apply, ← ZMod.natCast_ne_zero_iff_odd]
  have eq : (Block.fiber g u ∩ Y).toFinset =
      (Block.fiber g u).toFinset.filter (· ∈ Y) := by ext; simp
  simp only [Set.indicator, Finset.sum_boole, Set.ncard_eq_toFinset_card' (Block.fiber g u ∩ Y), eq]

private theorem parityCells_aux_even (g : V → V) (Y : Set V) (heven : Even Y.ncard) :
    Even (support (Relations.collapse g (Y.indicator (fun _ ↦ (1 : 𝔽₂))))).ncard := by
  let z := Y.indicator (fun _ ↦ (1 : 𝔽₂))
  have mem : z ∈ evenOn Set.univ :=
    starPlanes_aux_even.mpr ⟨Set.subset_univ _, by rwa [show support z = Y from
      parityCells_aux_support _]⟩
  have delta : z + Relations.collapse g z ∈ evenOn Set.univ := by
    apply Terminal.send_delta
    intro i _
    apply starPlanes_aux_even.mpr
    refine ⟨Set.subset_univ _, ?_⟩
    by_cases h : i = g i
    · rw [← h, Relations.self_pair]
      simp
    rw [Relations.support_pair h, Set.ncard_pair h]
    decide
  have h := (evenOn Set.univ).sub_mem delta mem
  rw [add_sub_cancel_left] at h
  exact (starPlanes_aux_even.mp h).2

private theorem parityCells_aux_obstruct (H : SimpleGraph V) (T : Set V)
    (g : V → V) (fixes : ∀ v ∈ T, g v = v)
    (paths : ∀ B : BinarySpace V, (∀ u v, H.Adj u v → g u = g v → pair u v ∈ B) →
      ∀ u, pair u (g u) ∈ B)
    (z : V → 𝔽₂) (mem : Relations.collapse g z ∈ evenOn T)
    (large : 4 ≤ (support (Relations.collapse g z)).ncard)
    {I : Type} (x : I → V → 𝔽₂) (edges : ∀ u v, H.Adj u v → pair u v ∈ Set.range x)
    (extra : z ∈ Set.range x) (modular : Modular x (evenOn T) LinearMap.id) : False := by
  let π := Relations.collapse g
  -- These columns include all internal edges. Adjoining z exposes the line through π z.
  let A := {w | w ∈ Set.range x ∧ π w = 0}
  let B := Submodule.span 𝔽₂ A
  have le : B ≤ LinearMap.ker π := Submodule.span_le.mpr fun _ h ↦ LinearMap.mem_ker.mpr h.2
  have delta : z + π z ∈ B := by
    apply Terminal.send_delta
    intro u _
    apply paths B _ u
    intro a b e eq
    apply Submodule.subset_span
    exact ⟨edges a b e, by
      change Relations.collapse g (Relations.pair a b) = 0
      rw [Relations.collapse_pair,eq,Relations.self_pair]⟩
  let U := Submodule.span 𝔽₂ (insert z A) ⊓ evenOn T
  have lift : π z ∈ U := by
    refine ⟨?_,mem⟩
    have h := Submodule.span_mono (Set.subset_insert z A) delta
    have hz : z ∈ Submodule.span 𝔽₂ (insert z A) := Submodule.subset_span (Set.mem_insert _ _)
    simpa using (Submodule.sub_mem _ h hz)
  have sub : insert z A ⊆ Set.range x := Set.insert_subset extra fun _ h ↦ h.1
  have span : U ≤ Submodule.span 𝔽₂ {w | w ∈ U ∧ (support w).ncard ≤ 2} := by
    have h := modular (x ⁻¹' insert z A)
    rw [Set.image_preimage_eq_of_subset sub, Submodule.map_id] at h
    exact h
  have bot : U ≤ ⊥ := by
    refine span.trans (Submodule.span_le.mpr ?_)
    rintro w ⟨⟨hw,hq⟩,small⟩
    have fixed : π w = w := Terminal.send_same (fun i hi ↦
      fixes i ((starPlanes_aux_even.mp hq).1 hi))
    rw [Submodule.span_insert] at hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add,LinearMap.mem_ker.mp (le hb),add_zero] at fixed
    rcases Terminal.one_point ha with rfl|rfl
    · rw [← fixed, map_zero]
      exact Submodule.zero_mem _
    rw [← fixed] at small
    exact (absurd (large.trans small) (by decide))
  have zero : π z = 0 := bot lift
  change 4 ≤ (support (π z)).ncard at large
  simp [zero] at large

end

/-- Lemma C.5 (Parity cells). A connected graph with the four-neighbor bound
admits a connected partition with one terminal per cell and at least four cells
odd on the prescribed even set of size at least four. Consequently an even set
occurring alongside the graph edges in a list modular at ev(T) has size at most two.
For this consequence we use vertex coordinates. One may restrict the list to the
edges and the extra column, since modularity tests every sublist. -/
theorem parityCells {V : Type} [Fintype V] (H : SimpleGraph V) (hH : H.Connected)
    (T : Set V) (hT : 4 ≤ T.ncard) (hneighbors : FourNeighbors H T)
    (Y : Set V) (heven : Even Y.ncard) :
    (4 ≤ Y.ncard → ParityCells H T Y) ∧
    (∀ {I : Type} [Fintype I] (x : I → V → 𝔽₂),
      (∀ u v, H.Adj u v → pair u v ∈ Set.range x) →
      Y.indicator (fun _ ↦ (1 : 𝔽₂)) ∈ Set.range x →
      Modular x (evenOn T) LinearMap.id → Y.ncard ≤ 2) := by
  by_cases large : 4 ≤ Y.ncard
  case neg =>
    obtain ⟨k,hk⟩ := heven
    exact ⟨fun h ↦ (large h).elim, fun _ _ _ _ ↦ by omega⟩
  let z := Y.indicator (fun _ ↦ (1 : 𝔽₂))
  obtain ⟨g,fixes,sends,many,paths⟩ := parityCells_aux_assign H T hneighbors Y large
  let S := support (Relations.collapse g z)
  have sub : S ⊆ T := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := Terminal.send_support g z hu
    exact sends v
  have evn : Even S.ncard := parityCells_aux_even g Y heven
  have four : 4 ≤ S.ncard := by
    change 3 ≤ S.ncard at many
    obtain ⟨n,hn⟩ := evn
    omega
  refine ⟨fun _ ↦ ?_, ?_⟩
  · refine ⟨fun t ↦ Block.fiber g t.val, ?_, ?_, ?_, ?_⟩
    · exact Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨⟨g u,sends u⟩,rfl⟩
    · intro s t ne
      exact Set.disjoint_left.mpr fun u hu hv ↦ ne (Subtype.ext
        ((show g u = s.val from hu).symm.trans hv))
    · intro t
      refine ⟨parityCells_aux_connected H g paths t (fixes t t.property), ?_⟩
      exact Set.Subset.antisymm (fun u h ↦ (fixes u h.2).symm.trans h.1)
        (Set.singleton_subset_iff.mpr ⟨fixes _ t.property,t.property⟩)
    · have eq : {t : T | Odd ((Block.fiber g t.val ∩ Y).ncard)} =
          {t : T | t.val ∈ S} := Set.ext fun t ↦ parityCells_aux_odd g Y t
      rw [eq,Set.ncard_subtype]
      exact four.trans_eq (congrArg Set.ncard (Set.inter_eq_self_of_subset_left sub)).symm
  intro I _ x edges extra modular
  exact (parityCells_aux_obstruct H T g fixes paths z (starPlanes_aux_even.mpr
    ⟨sub,evn⟩) four x edges extra modular).elim

/-- Lemma C.6 (Triple reduction). Assume Lemma 7.5 in ranks below r. A rank-r
modular list violating (V) still has a graphic representation extending 𝓠 if
each violation with the clique on the second side has order two, first side
of rank three and exactly three distinct columns outside the second span. -/
theorem tripleReduction {I W T : Type} [Fintype I] [AddCommGroup W] [Module 𝔽₂ W]
    [Fintype W] [Fintype T] (r : ℕ) (_ih : GraphicBelow r) (L : ModularList I W T)
    (hr : finrank 𝔽₂ W = r) (_hV : ¬ SpanningSide L.x L.𝓠 L.t)
    (hcuts : L.TripleViolations) : L.Graphic := by
  have pub : Terminal.Public L.𝓠 L.t := by
    refine ⟨L.large, L.identifies, ?_⟩
    rw [L.onto]
    ext z
    simp [ev, evenSpace, Terminal.even, Relations.parity, LinearMap.sum_apply]
  have full : Terminal.whole (Set.range L.x) L.𝓠 = ⊤ := by
    rw [Terminal.whole, Terminal.lin, L.spans, sup_top_eq]
  have traces : Terminal.Traces (Set.range L.x) L.𝓠 L.t := by
    intro A hA
    have h := L.modular (L.x ⁻¹' A)
    rw [Set.image_preimage_eq_of_subset hA] at h
    exact h
  have weak : Terminal.Weak (Set.range L.x) L.𝓠 := by
    intro A B fail
    have h := hcuts (L.x ⁻¹' A)
    unfold columnSpan at h
    rw [Set.image_preimage_eq_of_subset fail.sub, Set.image_compl_preimage, ← fail.rest] at h
    apply h _ _ fail.low
    · intro spans
      have low := fail.low
      unfold Terminal.boundary Terminal.lin at low
      rw [spans, top_inf_eq] at low
      exact (show ¬ (3 : ℕ) ≤ 2 by decide)
        (pub.lower.trans ((Submodule.finrank_mono le_sup_left).trans low))
    · exact fun ht ↦ fail.gap (ht.trans full.symm)
  have rank : Terminal.rk (Terminal.whole (Set.range L.x) L.𝓠)
      ≤ r := by rw [full, Terminal.rk, finrank_top, hr]
  obtain ⟨U, inst, ψ, hinj, fixes, simple⟩ := Terminal.weakDraw r
    (fun S Q t _ ↦ Terminal.ambient S Q t) _ _ _ rank pub traces weak
  rw [full] at hinj
  exact ⟨U, inst, ψ, fun _ _ h ↦ hinj Submodule.mem_top Submodule.mem_top h, fixes,
    fun i ↦ simple _ ⟨i, rfl⟩⟩

/-- Equation (C.2), quotient onto 𝓠 in the proof of Lemma 7.5. Take a simple modular list of
rank at least five satisfying (V), a nonspanning cut (X, Y) of order three with clique side Y,
and a maximum common independent set I₀ in Y. Matroid intersection gives ⟨Y⟩ = 𝓠 + ⟨I₀⟩.
Let π be the quotient by ⟨I₀⟩. For every sublist S ⊆ X, π maps both ⟨S⟩ ∩ ⟨Y⟩ and the
terminal trace ⟨S ∪ I₀⟩ ∩ 𝓠 onto π(⟨S⟩) ∩ π(𝓠). Under the identification of 𝓠 with π(𝓠),
this common space is spanned by pairs in the original terminal coordinates. -/
theorem quotientOntoClique {I W T : Type} [Fintype I] [AddCommGroup W] [Module 𝔽₂ W]
    [Fintype W] [Fintype T] (L : ModularList I W T) (_hr : 5 ≤ finrank 𝔽₂ W)
    (_hV : SpanningSide L.x L.𝓠 L.t) (X Y : Set I) (_hcut : L.ThreeCut X Y)
    (I₀ : Set I) (_hI : I₀ ⊆ Y)
    (_hind : CommonIndependent L.x (columnSpan L.x X ⊓ columnSpan L.x Y) L.𝓠 I₀)
    (_hmax : ∀ J ⊆ Y, CommonIndependent L.x (columnSpan L.x X ⊓ columnSpan L.x Y) L.𝓠 J →
      J.ncard ≤ I₀.ncard) :
    ∀ S ⊆ X,
      let π := (columnSpan L.x I₀).mkQ
      let U := columnSpan L.x (S ∪ I₀) ⊓ L.𝓠
      let P := U.map L.t
      (columnSpan L.x S ⊓ columnSpan L.x Y).map π = (columnSpan L.x S).map π ⊓ L.𝓠.map π ∧
      (columnSpan L.x S).map π ⊓ L.𝓠.map π = U.map π ∧
      P ≤ Submodule.span 𝔽₂ {z | z ∈ P ∧ (support z).ncard ≤ 2} := by
  have hY : columnSpan L.x Y = L.𝓠 ⊔ columnSpan L.x I₀ := by
    obtain ⟨inj, _, rest, pairs, left, right, order⟩ := _hcut
    have pub : Terminal.Public L.𝓠 L.t := by
      refine ⟨L.large, L.identifies, ?_⟩
      rw [L.onto]
      ext z
      simp [ev, evenSpace, Terminal.even, Relations.parity, LinearMap.sum_apply]
    -- The clique pairs span 𝓠 and are already columns on the Y side.
    let C := {q | q ∈ L.𝓠 ∧ (support (L.t q)).ncard = 2}
    have spanC : Submodule.span 𝔽₂ C = L.𝓠 := by
      have sub : Submodule.span 𝔽₂ C ≤ L.𝓠 := Submodule.span_le.mpr fun _ h ↦ h.1
      have : Nonempty T := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) L.large)
      have full : Terminal.even T ≤ (Submodule.span 𝔽₂ C).map L.t := by
        apply Terminal.even_le_of_pairs
        intro a b
        by_cases h : a = b
        · rw [h, Relations.self_pair]
          exact Submodule.zero_mem _
        have mem : Relations.pair a b ∈ L.𝓠.map L.t := by
          rw [pub.full]
          exact LinearMap.mem_ker.mpr (Relations.parity_pair_zero.mpr (by simp))
        obtain ⟨q, hq, eq⟩ := mem
        exact ⟨q, Submodule.subset_span (show q ∈ C from
          ⟨hq, by rw [eq, Relations.support_pair h, Set.ncard_pair h]⟩), eq⟩
      refine le_antisymm sub ?_
      intro q hq
      obtain ⟨w, hw, eq⟩ := full (pub.full.le (show L.t q ∈ L.𝓠.map L.t from ⟨q, hq, rfl⟩))
      exact L.identifies (sub hw) hq eq ▸ hw
    have incl : L.𝓠 ≤ columnSpan L.x Y :=
      spanC.ge.trans (Submodule.span_mono fun q h ↦ pairs q h.1 h.2)
    have wholeY : Terminal.whole (L.x '' Y) L.𝓠 = columnSpan L.x Y := sup_eq_right.mpr incl
    have whole : Terminal.whole (Set.range L.x) L.𝓠 = ⊤ := by
      rw [Terminal.whole, Terminal.lin, L.spans, sup_top_eq]
    -- Apply (V) with all adjoined pairs on the second side. If the first side spans,
    -- the intersection already contains the clique of rank at least three.
    have strong : Terminal.Strong (Set.range L.x) L.𝓠 := by
      intro A hA gap
      by_contra! low
      have h := _hV (L.x ⁻¹' A) ∅ (Set.empty_subset _)
      dsimp only at h
      rw [Submodule.span_empty, bot_sup_eq, Set.sdiff_empty, spanC,
        Set.image_preimage_eq_of_subset hA, Set.image_compl_preimage] at h
      rcases h (Nat.le_of_lt_succ low) with spans | spans
      · unfold Terminal.boundary Terminal.lin at low
        rw [spans, top_inf_eq] at low
        exact (pub.lower.trans (Submodule.finrank_mono le_sup_left)).not_gt low
      · exact gap (spans.trans whole.symm)
    let B := columnSpan L.x X ⊓ columnSpan L.x Y
    have cut : Terminal.Split (Set.range L.x) (L.x '' X) (L.x '' Y) L.𝓠 B := by
      refine ⟨Set.image_subset_range _ _, ?_, ?_, order, ?_, ?_⟩
      · rw [rest, Set.image_compl_eq_range_sdiff_image inj]
      · rw [Terminal.boundary, wholeY]
        rfl
      · rw [whole]
        exact left
      · rw [whole, wholeY]
        exact right
    -- The matroid-intersection bound gives a spanning witness modulo 𝓠.
    -- Choose a basis among its columns so that maximal cardinality applies.
    obtain ⟨D, sub, disjB, disjQ, spans⟩ := Terminal.findLink _ _ _ _ _ cut strong
    obtain ⟨J, hJ, _, gen, ind⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty 𝔽₂ L.x) (Set.empty_subset (L.x ⁻¹' D))
    have inY : J ⊆ Y := by
      simpa only [Set.preimage_image_eq Y inj] using hJ.trans (Set.preimage_mono sub)
    have basis : columnSpan L.x J = Terminal.lin D := by
      rw [Set.image_preimage_eq_of_subset (sub.trans (Set.image_subset_range _ _))] at gen
      exact le_antisymm (Submodule.span_mono (Set.image_subset_iff.mpr hJ))
        (Submodule.span_le.mpr gen)
    have modulo (K : Submodule 𝔽₂ W) (hd : Disjoint (Terminal.lin D) K) :
        LinearIndependent 𝔽₂ (fun i : J ↦ K.mkQ (L.x i)) := by
      have hi : LinearIndependent 𝔽₂ (L.x ∘ (Subtype.val : J → I)) := ind
      apply hi.map (f := K.mkQ)
      rw [Set.range_comp, Subtype.range_coe, Submodule.ker_mkQ]
      exact hd.mono_left basis.le
    have common : CommonIndependent L.x B L.𝓠 J := ⟨modulo B disjB, modulo L.𝓠 disjQ⟩
    have size := _hmax J inY common
    -- For independent columns modulo 𝓠 their number is the rank of their image.
    have dim (A : Set I) (ha : CommonIndependent L.x B L.𝓠 A) :
        finrank 𝔽₂ ((columnSpan L.x A).map L.𝓠.mkQ) = A.ncard := by
      have hi : LinearIndependent 𝔽₂ (L.𝓠.mkQ ∘ L.x ∘ (Subtype.val : A → I)) := ha.2
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← finrank_span_eq_card hi,
        Set.range_comp, Set.range_comp, Subtype.range_coe, columnSpan, Submodule.map_span]
    have covers : L.𝓠 ⊔ columnSpan L.x J = columnSpan L.x Y := by
      rw [basis]
      exact spans.trans wholeY
    have eq : (columnSpan L.x I₀).map L.𝓠.mkQ = (columnSpan L.x Y).map L.𝓠.mkQ := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · exact Submodule.map_mono (Submodule.span_mono (Set.image_mono _hI))
      rw [← covers, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
        dim J common, dim I₀ _hind]
      exact size
    rw [← Submodule.comap_map_mkQ, eq, Submodule.comap_map_mkQ, sup_eq_right.mpr incl]
  intro S hS π U P
  have first : (columnSpan L.x S ⊓ columnSpan L.x Y).map π =
      (columnSpan L.x S).map π ⊓ L.𝓠.map π := by
    rw [Submodule.map_inf_eq_map_inf_comap, Submodule.comap_map_eq, hY, Submodule.ker_mkQ]
  refine ⟨first, ?_, L.modular (S ∪ I₀)⟩
  rw [← first]
  -- Use coordinates of the quotient for the projection identity on terminal traces.
  let e := (Module.finBasis 𝔽₂ (W ⧸ columnSpan L.x I₀)).equivFun
  let u := e.toLinearMap.comp π
  have zero : columnSpan L.x I₀ ≤ LinearMap.ker u := by
    intro w hw
    exact LinearMap.mem_ker.mpr (by simp [u, π, Submodule.Quotient.mk_eq_zero, hw])
  have meet : columnSpan L.x X ⊓ columnSpan L.x Y =
      Terminal.boundary (L.x '' X) (L.x '' I₀) L.𝓠 := by rw [hY]; rfl
  have eq := Terminal.Projection.traces (t := u) meet (fun _ _ ↦ rfl)
    zero (Set.image_mono hS)
  apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  have sub : Terminal.lin (L.x '' S) ≤ columnSpan L.x X :=
    Submodule.span_mono (Set.image_mono hS)
  rw [← inf_assoc, inf_eq_left.mpr sub] at eq
  unfold U columnSpan
  rw [Set.image_union]
  exact eq

end GroupOptimization.DeltaModularIP
