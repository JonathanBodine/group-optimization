module

public import GroupOptimization.WallBridge.Sets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Intersecting brambles from arbitrary returns

Each flexible cluster transmits a large side with loss at most the
separator size. For a fixed linkage we lose at most one more copy
of that size. This estimate is restarted at each cluster. It works
even if every return path intersects every cluster and connector.
-/

@[expose] public section

namespace GroupOptimization.WallBridge

open DirectedPaths BrambleWall RootedWall Finset
open scoped Classical

variable {V : Type*}

theorem spoilt {ι : Type*} [Fintype ι] (S : ι → Set V)
    (h : Pairwise fun i j ↦ Disjoint (S i) (S j)) (X : Finset V) :
    (univ.filter fun i ↦ ∃ v ∈ X, v ∈ S i).card ≤ X.card := by
  let fiber (v : V) := univ.filter fun i ↦ v ∈ S i
  have one (v : V) : (fiber v).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    by_contra ne
    exact Set.disjoint_left.mp (h ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  apply (card_le_card (t := X.biUnion fiber) ?_).trans
    (by simpa using card_biUnion_le_card_mul X fiber 1 (fun v _ ↦ one v))
  intro i hi
  obtain ⟨v,hv,hs⟩ := (mem_filter.mp hi).2
  exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hs⟩⟩

theorem survive {ι : Type*} [Fintype ι] (S : ι → Set V)
    (h : Pairwise fun i j ↦ Disjoint (S i) (S j)) {X : Finset V}
    {Y : Finset ι} (hx : X.card < Y.card) :
    ∃ i ∈ Y, ∀ v ∈ S i, v ∉ X := by
  by_contra! bad
  have hs : Y ⊆ univ.filter fun i ↦ ∃ v ∈ X, v ∈ S i := by
    intro i hi
    obtain ⟨v,hv,hm⟩ := bad i hi
    exact mem_filter.mpr ⟨mem_univ _,v,hm,hv⟩
  exact hx.not_ge ((card_le_card hs).trans (spoilt S h X))

variable [Fintype V] [DecidableEq V] {D H : Digraph V} {A B : Finset V}
    {p w r : ℕ}

/-- Propagation across a fixed pairing of terminals. -/
theorem crossing (sep : DirectedSeparation D A B) (L : Linkage D r) :
    (L.ends ∩ B).card ≤ (L.starts ∩ B).card + (A ∩ B).card := by
  let X := A ∩ B
  let S (i : Fin r) : Set V := {v | v ∈ (L.paths i).verts}
  let P := univ.filter fun i ↦ (L.paths i).start ∈ B
  let F := univ.filter fun i ↦ ∃ v ∈ X, v ∈ S i
  have hd : Pairwise fun i j ↦ Disjoint (S i) (S j) :=
    fun _ _ ne ↦ Set.disjoint_left.mpr (fun _ hv hw ↦ L.disjoint ne hv hw)
  have hn : Function.Injective (fun i ↦ (L.paths i).start) := by
    intro i j he
    by_contra ne
    have hh : (L.paths i).start ∈ (L.paths j).verts :=
      by rw [show (L.paths i).start = (L.paths j).start from he]; exact List.head_mem _
    exact L.disjoint ne (List.head_mem _) hh
  have hp : P.card ≤ (L.starts ∩ B).card := by
    rw [← card_image_of_injective P hn]
    apply card_le_card
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),(mem_filter.mp hi).2⟩
  have hs : L.ends ∩ B ⊆ (P ∪ F).image fun i ↦ (L.paths i).finish := by
    intro y hy
    obtain ⟨hy,hb⟩ := mem_inter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine mem_image_of_mem _ (mem_union.mpr (or_iff_not_imp_left.mpr ?_))
    intro ha
    have hu : (L.paths i).start ∈ A ∪ B := sep.1.symm ▸ mem_univ _
    have hl := (mem_union.mp hu).resolve_right (fun h ↦ ha (mem_filter.mpr ⟨mem_univ _,h⟩))
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra hn
    exact blocked sep hl hb ⟨(L.paths i).toDirWalk,rfl,rfl,
      fun v hv hx ↦ hn ⟨v,hx,hv⟩⟩
  exact (card_le_card hs).trans (card_image_le.trans
    ((card_union_le ..).trans (Nat.add_le_add hp (by simpa only [F,X] using spoilt S hd X))))

theorem cluster_cut (C : VertexCluster D w) (sub : C.graph ≤ H)
    (sep : DirectedSeparation H A B)
    (hin : (A ∩ B).card < (C.inputs ∩ A).card) :
    (C.outputs ∩ B).card ≤ (A ∩ B).card := by
  refine (flexible (I := C.inputs) (O := C.outputs) sep ?_).resolve_left hin.not_ge
  intro I O hi ho hc
  obtain ⟨L,hl,hr⟩ := C.linked _ _ hi ho hc
  obtain ⟨U,hu,hv⟩ := transport L ((arcs _).trans sub)
  exact ⟨U,hu.trans hl,hv.trans hr⟩

theorem path_cut (P : Chain D w p) (hp : 0 < p)
    (L : Linkage D r) (hr : Returns P hp L)
    (sep : DirectedSeparation (P.graph ⊔ L.arcGraph) A B)
    (hw : 3*(A ∩ B).card < w) :
    (L.ends ∩ A).card ≤ (A ∩ B).card ∨ (L.ends ∩ B).card ≤ 2*(A ∩ B).card := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let H := P.graph ⊔ L.arcGraph
  have sub (i) : (P.cluster i).graph ≤ H :=
    fun _ _ he ↦ Or.inl (Or.inl ⟨i,he⟩)
  apply or_iff_not_imp_left.mpr
  intro ha
  have out (i : Fin (p+1)) : ((P.cluster i).outputs ∩ B).card ≤ (A ∩ B).card := by
    apply cluster_cut _ (sub i) sep
    induction i using Fin.induction with
    | zero =>
      exact lt_of_lt_of_le (not_le.mp ha)
        (card_le_card (inter_subset_inter hr.2 Subset.rfl))
    | succ j ih =>
      let i := j.castSucc
      have he : after i = j.succ :=
        Fin.ext (Nat.mod_eq_of_lt j.succ.isLt)
      have hc : i.val+1 < p+1 := j.succ.isLt
      let F := P.link i (Or.inr hc)
      have hf : F.arcGraph ≤ H := fun _ _ h ↦ Or.inl (Or.inr ⟨i,_,h⟩)
      obtain ⟨U,hu,hv⟩ := transport F hf
      have hs := crossing sep U
      rw [hu,hv,show F.starts = _ from P.from_out i _,show F.ends = _ from P.to_in i _,he] at hs
      have hm := cluster_cut _ (sub i) sep ih
      let I := (P.cluster j.succ).inputs
      have hu' : I ⊆ (I ∩ A) ∪ (I ∩ B) := by
        intro v hv
        have h : v ∈ A ∪ B := sep.1.symm ▸ mem_univ _
        exact mem_union.mpr ((mem_union.mp h).imp
          (fun a ↦ mem_inter.mpr ⟨hv,a⟩) (fun b ↦ mem_inter.mpr ⟨hv,b⟩))
      have hq := (card_le_card hu').trans (card_union_le ..)
      have ht : I.card = w := (P.cluster _).left
      change (A ∩ B).card < (I ∩ A).card
      change (I ∩ B).card ≤ ((P.cluster i).outputs ∩ B).card + (A ∩ B).card at hs
      omega
  obtain ⟨U,hu,hv⟩ := transport L (show L.arcGraph ≤ H from le_sup_right)
  have hs := crossing sep U
  rw [hu,hv] at hs
  have hm := (card_le_card (inter_subset_inter hr.1 (Subset.rfl (s := B)))).trans (out _)
  omega

theorem closing_bramble (P : Chain D w p) (hp : 0 < p) (L : Linkage D r)
    (hr : Returns P hp L) {t : ℕ} (ht : 8*t ≤ r) (hw : r ≤ w) :
    ∃ ℬ, SimpleIsIntersectingBramble (P.graph ⊔ L.arcGraph) ℬ ∧ SimpleHittingNumberGe ℬ t ∧
      ∀ B ∈ ℬ, (L.ends ∩ B).Nonempty := by
  refine majority (g := (2*·)) (by intro n hn; rw [Linkage.card_ends]; omega) ?_
  intro A B sep h
  exact (path_cut P hp L hr sep (by omega)).imp_left (fun h₁ ↦ h₁.trans (Nat.le_mul_of_pos_left _ (by decide)))

end GroupOptimization.WallBridge
