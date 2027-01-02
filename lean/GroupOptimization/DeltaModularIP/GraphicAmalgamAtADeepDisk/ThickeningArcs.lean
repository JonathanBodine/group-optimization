import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ThickeningArcsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

section

local notation "ιₚ" => ((↑) : Plane → Sphere)
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

private theorem thickeningArcs_aux_finite {I : Type} {S : Set I} (fin : S.Finite)
    (T : I → Set Sphere) (cl : ∀ i, thickeningArcs_aux_clear (T i)) :
    thickeningArcs_aux_clear (⋃ i ∈ S, T i) := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    simp only [Set.mem_empty_iff_false,Set.iUnion_of_empty,Set.iUnion_empty]
    refine ⟨isClosed_empty,fun _ _ _ _ ↦ ⟨Set.univ,isOpen_univ,Set.mem_univ _,?_⟩⟩
    simp
  | @insert a S _ _ ih =>
    rw [Set.biUnion_insert]
    exact thickeningArcs_aux_clearUnion (cl a) ih

private theorem thickeningArcs_aux_clearAll {I : Type} [Finite I]
    (T : I → Set Sphere) (cl : ∀ i, thickeningArcs_aux_clear (T i)) :
    thickeningArcs_aux_clear (⋃ i, T i) := by
  simpa using thickeningArcs_aux_finite (Set.finite_univ (α := I)) T cl

private theorem thickeningArcs_aux_subgraph [Fintype V] [Fintype E]
    (δ : Drawing Γ) (W : Set V) (A : Set E) :
    thickeningArcs_aux_clear (δ.subgraph W A) := by
  apply thickeningArcs_aux_clearUnion
  · have he : δ.point '' W = ⋃ i ∈ W, straight (δ.pos i) (δ.pos i) := by
      ext x
      simp [straight,Drawing.point,Set.mem_image,eq_comm]
    rw [he]
    exact thickeningArcs_aux_finite (Set.toFinite W) _ (fun _ ↦ thickeningArcs_aux_clearLine ..)
  apply thickeningArcs_aux_finite (Set.toFinite A)
  intro e
  have h := δ.shape e
  split at h
  · obtain ⟨_,v,_,he,_⟩ := h.1
    rw [he]
    exact thickeningArcs_aux_clearAll _ (fun _ ↦ thickeningArcs_aux_clearLine ..)
  exact (thickeningArcs_aux_stroke h).2.2.2.1

private theorem thickeningArcs_aux_path (δ : Drawing Γ) (P : Γ.Path)
    (pos : 0 < P.length) :
    thickeningArcs_aux_piece (δ.arc P) (δ.point P.first) (δ.point P.last) := by
  let S (i : Fin P.length) := δ.edge (P.edge i)
  have part (i : Fin P.length) := thickeningArcs_aux_edge δ
    (P.vertex.injective.ne Fin.castSucc_lt_succ.ne) (P.follows i)
  have he : δ.arc P = ⋃ i, S i := by
    have eq : δ.edges (range P.edge) = ⋃ i, S i := by
      ext x
      simp [Drawing.edges,S]
    rw [Drawing.arc,eq,Set.insert_eq_of_mem]
    let i : Fin P.length := ⟨0,pos⟩
    exact Set.mem_iUnion.mpr ⟨i,(part i).1.2.1⟩
  rw [he]
  apply thickeningArcs_aux_chain (δ.point ∘ P.vertex) S pos
    (OnePoint.coe_injective.comp (δ.pos.injective.comp P.vertex.injective)) (fun i ↦ (part i).1)
  intro i j ne z hz
  exact ⟨(part i).2.subset (δ.meet _ _ (P.edge.injective.ne ne) hz),
    (part j).2.subset (δ.meet _ _ (P.edge.injective.ne ne.symm) ⟨hz.2,hz.1⟩)⟩

private theorem thickeningArcs_aux_apart (δ : Drawing Γ) (P Q : Γ.Path)
    (apart : Disjoint (range P.vertex) (range Q.vertex)) :
    Disjoint (δ.arc P) (δ.arc Q) := by
  have ends (R : Γ.Path) {e : E} (he : e ∈ range R.edge) :
      Γ.left e ∈ range R.vertex ∧ Γ.right e ∈ range R.vertex := by
    obtain ⟨i,rfl⟩ := he
    exact thickeningArcs_aux_pathEnds R i
  have vertex (R : Γ.Path) {u : V} (hu : δ.point u ∈ δ.arc R) : u ∈ range R.vertex := by
    rcases hu with e | h
    · have eq : u = R.first := δ.pos.injective (OnePoint.coe_injective e)
      rw [eq]
      exact ⟨0,rfl⟩
    obtain ⟨e,he,hit⟩ := Set.mem_iUnion₂.mp h
    rcases (δ.vertices u e).mp hit with rfl | rfl
    · exact (ends R he).1
    exact (ends R he).2
  have same (z : Sphere) (h : z ∈ δ.arc P) (h' : z ∈ δ.arc Q) (u : V)
      (he : z = δ.point u) : False :=
    Set.disjoint_left.mp apart (vertex P (he ▸ h)) (vertex Q (he ▸ h'))
  apply Set.disjoint_left.mpr
  intro z h h'
  have no := same z h h'
  rcases h with e | h
  · exact no P.first e
  rcases h' with e | h'
  · exact no Q.first e
  obtain ⟨e,he,hz⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨f,hf,hz'⟩ := Set.mem_iUnion₂.mp h'
  have ne : e ≠ f := fun e ↦ Set.disjoint_left.mp apart (ends P he).1 (ends Q (e.symm ▸ hf)).1
  rcases δ.meet _ _ ne ⟨hz,hz'⟩ with eq | eq
  · exact no (Γ.left e) eq
  exact no (Γ.right e) eq

private theorem thickeningArcs_aux_many {I : Type} [Finite I] {D K N : Set Sphere}
    (hd : PolygonalDisk D) (hk : thickeningArcs_aux_clear K) (old : D ∩ K ⊆ frontier D)
    (S : I → Set Sphere) (p q : I → Sphere)
    (pieces : ∀ i, thickeningArcs_aux_piece (S i) (p i) (q i))
    (apart : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (cross : ∀ i, S i ∩ D = {p i} ∧ p i ∉ K ∧ S i ∩ K = {q i})
    (nb : D ∪ ⋃ i, S i ⊆ interior N) (J : Set I) :
    ∃ H, PolygonalDisk H ∧ D ⊆ H ∧ (∀ i ∈ J, S i ⊆ H) ∧ H ⊆ interior N ∧
      H ∩ K = D ∩ K ∪ q '' J ∧ H ∩ K ⊆ frontier H ∧ ∀ i ∉ J, S i ∩ H ⊆ {p i} := by
  have fin := Set.toFinite J
  induction J, fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨D,hd,Set.Subset.rfl,by simp,Set.subset_union_left.trans nb,by simp,old,?_⟩
    exact fun i _ ↦ (cross i).1.subset
  | @insert i J fresh _ ih =>
    obtain ⟨D',hd',sub,haveJ,small,hit,front,remain⟩ := ih
    let R := ⋃ j ∈ (insert i J)ᶜ, S j
    have cl : IsClosed R := (thickeningArcs_aux_finite (Set.toFinite _) S
      (fun j ↦ (pieces j).2.2.2.1)).1
    have ok : S i ⊆ interior N ∩ Rᶜ := by
      intro z hz
      refine ⟨nb (.inr (Set.mem_iUnion.mpr ⟨i,hz⟩)),?_⟩
      intro h
      obtain ⟨j,hj,hz'⟩ := Set.mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (apart (show i ≠ j from
        fun e ↦ hj (Or.inl e.symm))) hz hz'
    have pi : p i ∈ D := ((cross i).1.symm.subset (Set.mem_singleton _)).2
    have qi : q i ∈ K := ((cross i).2.2.symm.subset (Set.mem_singleton _)).2
    obtain ⟨H,d,le,b,touch,f⟩ := (pieces i).2.2.2.2.1 D' K _ hd' hk
      (isOpen_interior.inter cl.isOpen_compl) ok (sub pi) (remain _ fresh)
      (cross i).2.1 (cross i).2.2.subset front
    have l : D' ⊆ H := Set.subset_union_left.trans le
    have r : S i ⊆ H := Set.subset_union_right.trans le
    refine ⟨H,d,sub.trans l,?_,b.trans (Set.union_subset small Set.inter_subset_left),?_,f,?_⟩
    · rintro j (rfl | hj)
      · exact r
      exact (haveJ j hj).trans l
    · have eq : H ∩ K = D' ∩ K ∪ {q i} := Set.Subset.antisymm touch
        (Set.union_subset (fun _ h ↦ ⟨l h.1,h.2⟩) (Set.singleton_subset_iff.mpr
          ⟨r (pieces i).2.2.1,qi⟩))
      rw [eq,hit,Set.image_insert_eq]
      ext z
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    intro j hj z hz
    rcases b hz.2 with h | h
    · exact remain j (fun h ↦ hj (Or.inr h)) ⟨hz.1,h⟩
    exact (h.2 (Set.mem_iUnion₂.mpr ⟨j,hj,hz.1⟩)).elim

/-- Lemma D.56 (Thickening arcs). A disk can be enlarged along disjoint paths
inside any given neighborhood. Its intersection with the subgraph consists
precisely of the old contacts and the path tips, all on the new boundary. -/
theorem thickeningArcs [Fintype V] [Fintype E] (Γ : Multigraph V E) (δ : Drawing Γ)
    (Dplus : Set Sphere) (hD : PolygonalDisk Dplus)
    (W : Set V) (A : Set E) (hsub : Γ.ends A ⊆ W)
    (Y₀ : Set V) (hcontact : Dplus ∩ δ.subgraph W A = δ.point '' Y₀)
    (hboundary : δ.point '' Y₀ ⊆ frontier Dplus)
    (ℓ : ℕ) (P : Fin ℓ → Γ.Path)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex))
    (hpaths : ∀ i, Disjoint (range (P i).edge) A ∧
      δ.arc (P i) ∩ Dplus = {δ.point (P i).first} ∧ δ.point (P i).first ∉ δ.subgraph W A ∧
      δ.arc (P i) ∩ δ.subgraph W A = {δ.point (P i).last})
    (Nb : Set Sphere) (hNb : (Dplus ∪ ⋃ i, δ.arc (P i)) ⊆ interior Nb) :
    ∃ D, PolygonalDisk D ∧ (Dplus ∪ ⋃ i, δ.arc (P i)) ⊆ D ∧ D ⊆ Nb ∧
      D ∩ δ.subgraph W A = δ.point '' Y₀ ∪ range (fun i ↦ δ.point (P i).last) ∧
      (δ.point '' Y₀ ∪ range (fun i ↦ δ.point (P i).last)) ⊆ frontier D := by
  have tip (i) : δ.point (P i).last ∈ δ.point '' W := by
    have hit : δ.point (P i).last ∈ δ.subgraph W A :=
      ((hpaths i).2.2.2.symm.subset (Set.mem_singleton _)).2
    rcases hit with mem | mem
    · exact mem
    obtain ⟨e,he,inc⟩ := Set.mem_iUnion₂.mp mem
    apply Set.mem_image_of_mem
    apply hsub
    rcases (δ.vertices _ e).mp inc with l | r
    · exact Or.inl ⟨e,he,l.symm⟩
    exact Or.inr ⟨e,he,r.symm⟩
  have pos (i) : 0 < (P i).length := by
    by_contra! zero
    have eq : (P i).first = (P i).last := congrArg (P i).vertex (Fin.ext (by simp; omega))
    exact (hpaths i).2.2.1 (Or.inl (eq.symm ▸ tip i))
  obtain ⟨D,hd,sub,arcs,small,hit,front,_⟩ := thickeningArcs_aux_many hD
    (thickeningArcs_aux_subgraph δ W A) (hcontact.subset.trans hboundary)
    (fun i ↦ δ.arc (P i)) (fun i ↦ δ.point (P i).first) (fun i ↦ δ.point (P i).last)
    (fun i ↦ thickeningArcs_aux_path δ _ (pos i))
    (fun i j ne ↦ thickeningArcs_aux_apart δ _ _ (hdisjoint ne)) (fun i ↦ (hpaths i).2)
    hNb Set.univ
  rw [hcontact,Set.image_univ] at hit
  exact ⟨D,hd,Set.union_subset sub (Set.iUnion_subset (fun i ↦ arcs i (Set.mem_univ _))),
    small.trans interior_subset,hit,hit.symm.subset.trans front⟩

end
end GroupOptimization.DeltaModularIP.DiskAmalgam
end
