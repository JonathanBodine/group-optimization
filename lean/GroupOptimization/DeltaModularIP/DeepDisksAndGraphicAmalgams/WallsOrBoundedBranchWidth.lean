import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Halve
import Mathlib.Order.Interval.Set.Nat

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Shared.Subdivision (Nodes source target)
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (col wallPoints wallSteps)

-- Translate the two descriptions of the trimmed wall using its coordinates.
private theorem wallsOrBoundedBranchWidth_aux_sites (r : ℕ) :
    ∃ (v : Point r ↪ Site r) (e : WallEdge r ↪ Link r),
      ∀ i, lo r (e i) = v i.val.1 ∧ hi r (e i) = v i.val.2 := by
  have points (p : Point r) : ∃ P : Site r,
      col P = p.val.1 ∧ Shared.Tracks.row P = p.val.2 := by
    apply (wallPoints r).2.1
    obtain ⟨a,b,c,d,h,k⟩ := p.property
    simp only [Nat.even_iff] at k
    exact ⟨a,b,c,d,fun e ↦ h (Prod.ext e.1 e.2),fun e ↦ k (Prod.ext e.2 e.1)⟩
  choose f hf using points
  have inj : Injective f := by
    intro p q eq
    exact Subtype.ext (Prod.ext ((hf p).1.symm.trans ((congrArg col eq).trans (hf q).1))
      ((hf p).2.symm.trans ((congrArg Shared.Tracks.row eq).trans (hf q).2)))
  have edges (i : WallEdge r) : ∃ j, lo r j = f i.val.1 ∧ hi r j = f i.val.2 := by
    apply (wallSteps r _ _).mpr
    rw [(hf _).1, (hf _).2, (hf _).1, (hf _).2]
    rcases i.property with eq | ⟨eq, odd⟩
    · rw [eq]
      exact Or.inl ⟨rfl,rfl⟩
    · rw [eq]
      exact Or.inr ⟨rfl,rfl,Nat.odd_iff.mp odd⟩
  choose g hg using edges
  refine ⟨⟨f,inj⟩,⟨g,?_⟩,hg⟩
  intro i j eq
  exact Subtype.ext (Prod.ext (inj ((hg i).1.symm.trans
    ((congrArg (lo r) eq).trans (hg j).1))) (inj ((hg i).2.symm.trans
    ((congrArg (hi r) eq).trans (hg j).2))))

private theorem wallsOrBoundedBranchWidth_aux_paths
    (M : Shared.WallGraph.Mapping G.tail G.head Set.univ (lo r) (hi r))
    (i : Link r) :
    ∃ P : Path G, P.between (M.nodes (.inl (lo r i))) (M.nodes (.inl (hi r i))) ∧
      (∀ u ∈ P.internal, ∃ j, u = M.nodes (.inr ⟨i,j⟩)) ∧
      ∀ e ∈ Set.range P.e, ∃ j, e = M.steps ⟨i,j⟩ := by
  let d := M.d i
  let f : Fin (d+1+1) → Nodes (Site r) M.d :=
    Fin.cases (.inl (lo r i)) (fun j ↦ target (hi r) M.d ⟨i,j⟩)
  have last : f (Fin.last (d+1)) = .inl (hi r i) := by
    rw [← Fin.succ_last]
    simp only [f,Fin.cases_succ,target]
    exact Fin.lastCases_last
  have step (j : Fin (d+1)) : f j.castSucc = source (lo r) M.d ⟨i,j⟩ := by
    cases j using Fin.cases
    · rfl
    · simp only [f, Fin.castSucc_succ, Fin.cases_succ, source, target, Fin.lastCases_castSucc]
  have ne : lo r i ≠ hi r i := (Shared.WallGraph.simpleWall r).1.1 i
  have inj : Injective f := by
    intro j k eq
    cases j using Fin.lastCases <;> cases k using Fin.lastCases
    · rfl
    · rw [last,step] at eq
      rename_i k
      cases k using Fin.cases <;> simp [source,ne.symm] at eq
    · rw [last,step] at eq
      rename_i j
      cases j using Fin.cases <;> simp [source,ne] at eq
    · rw [step,step] at eq
      rename_i j k
      cases j using Fin.cases <;> cases k using Fin.cases <;> simp [source] at eq ⊢
      exact eq
  let P : Path G :=
    { len := d+1
      v := ⟨M.nodes ∘ f, M.vertices.comp inj⟩
      e := ⟨fun j ↦ M.steps ⟨i,j⟩, fun _ _ eq ↦ eq_of_heq (Sigma.mk.inj (M.edges eq)).2⟩
      step := by
        intro j
        simp only [Embedding.coeFn_mk,comp_apply,step]
        exact M.reads ⟨i,j⟩ }
  refine ⟨P, ⟨rfl,congrArg M.nodes last⟩,?_,?_⟩
  · rintro _ ⟨⟨j,rfl⟩,hn⟩
    change Fin (d+1+1) at j
    cases j using Fin.lastCases
    · exact (hn (.inr rfl)).elim
    rename_i j
    cases j using Fin.cases
    · exact (hn (.inl rfl)).elim
    rename_i j
    refine ⟨j,congrArg M.nodes ?_⟩
    rw [step]
    rfl
  · rintro _ ⟨j,rfl⟩
    exact ⟨j,rfl⟩

private theorem wallsOrBoundedBranchWidth_aux_wall (hr : 2 ≤ r)
    (M : Shared.WallGraph.Mapping G.tail G.head Set.univ (lo r) (hi r)) :
    ∃ H : Wall G r, H.omitted = ∅ := by
  obtain ⟨v,e,ends⟩ := wallsOrBoundedBranchWidth_aux_sites r
  choose P hp fresh used using wallsOrBoundedBranchWidth_aux_paths M
  let V : Point r ↪ U :=
    ⟨fun p ↦ M.nodes (.inl (v p)), fun _ _ h ↦ v.injective (Sum.inl.inj (M.vertices h))⟩
  refine ⟨⟨hr,V,∅,fun i ↦ P (e i.val),?_,?_,?_,?_⟩,rfl⟩
  · intro i
    have h := hp (e i.val)
    rw [(ends _).1,(ends _).2] at h
    exact h
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ h ⟨p,rfl⟩
    obtain ⟨j,hj⟩ := fresh _ _ h
    exact Sum.inl_ne_inr (M.vertices hj)
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro u h k
    obtain ⟨s,hs⟩ := fresh _ _ h
    obtain ⟨t,ht⟩ := fresh _ _ k
    exact ne (Subtype.ext (e.injective
      (Sigma.mk.inj (Sum.inr.inj (M.vertices (hs.symm.trans ht)))).1))
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro u h k
    obtain ⟨s,hs⟩ := used _ _ h
    obtain ⟨t,ht⟩ := used _ _ k
    exact ne (Subtype.ext (e.injective (Sigma.mk.inj (M.edges (hs.symm.trans ht))).1))

end

section

variable {S X Y : Set E} {Z : Set U} {w c : ℕ}

private def wallsOrBoundedBranchWidth_aux_inc (G : Graph U E) (e : E) (v : U) :=
  G.tail e = v ∨ G.head e = v

private def wallsOrBoundedBranchWidth_aux_touch (G : Graph U E) (S X : Set E) : Set U :=
  {v | ∃ e ∈ S, e ∈ X ∧ wallsOrBoundedBranchWidth_aux_inc G e v}

private def wallsOrBoundedBranchWidth_aux_split (G : Graph U E) (S X : Set E) (v : U) :=
  v ∈ wallsOrBoundedBranchWidth_aux_touch G S X ∧ v ∈ wallsOrBoundedBranchWidth_aux_touch G S Xᶜ

-- The cut order counts independent obstructions to extending a potential
-- by zero on the opposite shore. Pick the obstructions from vertex stars.
private theorem wallsOrBoundedBranchWidth_aux_stars [Fintype U] [Fintype E] (G : Graph U E) (X : Set E) :
    ∃ Z : Set U, Z.ncard ≤ Shared.Binary.cutOrder G.cut X ∧
      ∀ v : U, ∃ a b : Bits U, G.gradient (ZMod 2) a = X.indicator (G.gradient (ZMod 2) b) ∧
        ∀ u ∉ Z, b u = if u = v then 1 else 0 := by
  let V := G.cut
  let C := Shared.Binary.cutSum X (proj V X) (proj V Xᶜ)
  let D := G.gradient (ZMod 2)
  let f : Bits U →ₗ[ZMod 2] Bits E :=
    { toFun := fun x ↦ X.indicator (D x)
      map_add' := by
        intro x y
        ext e
        by_cases h : e ∈ X <;> simp [h]
      map_smul' := by
        intro a x
        ext e
        by_cases h : e ∈ X <;> simp [h] }
  have mem (x : Bits U) : f x ∈ C := by
    apply Shared.Binary.mem_cutSum.mpr
    constructor
    · refine ⟨D x,⟨x,rfl⟩,?_⟩
      funext e
      exact (Set.indicator_of_mem e.property (D x)).symm
    · refine ⟨0,V.zero_mem,?_⟩
      funext e
      exact (Set.indicator_of_notMem (show e.val ∉ X from e.property) (D x)).symm
  let g := V.mkQ.comp f
  let star := fun v : U ↦ g (Pi.single v 1)
  obtain ⟨I, j, inj, span, li⟩ := exists_linearIndependent' (ZMod 2) star
  let _ : Finite I := Finite.of_injective j inj
  let _ := Fintype.ofFinite I
  refine ⟨Set.range j,?_,?_⟩
  · have sub : Submodule.span (ZMod 2) (Set.range star) ≤ C.map V.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      exact ⟨_,mem _,rfl⟩
    have le : V ≤ C := Shared.Binary.le_cutSum_project V X
    have eq := Shared.Binary.finrank_map_add_finrank_inf_ker C V.mkQ
    rw [Submodule.ker_mkQ, inf_eq_right.mpr le] at eq
    have dim : finrank (ZMod 2) C = Shared.Binary.cutOrder V X +
        finrank (ZMod 2) V := by
      rw [Shared.Binary.cutOrder_add_finrank]
      exact Shared.Binary.finrank_cutSum _ _ _
    rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card,
      ← finrank_span_eq_card li, span]
    refine (Submodule.finrank_mono sub).trans ?_
    exact (Nat.add_right_cancel (eq.trans dim)).le
  intro v
  have hv : star v ∈ Submodule.span (ZMod 2) (Set.range (star ∘ j)) := by
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
  let b : Bits U := Pi.single v 1 - ∑ i, d i • (Pi.single (j i) 1 : Bits U)
  have zero : g b = 0 := by
    rw [show g b = _ from map_sub g _ _, map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hd.symm
  have hb : f b ∈ V := by
    rw [← Submodule.ker_mkQ V]
    exact LinearMap.mem_ker.mpr zero
  obtain ⟨a, ha⟩ := hb
  refine ⟨a,b,ha,?_⟩
  intro u hu
  have ne (i : I) : u ≠ j i := fun h ↦ hu ⟨i,h.symm⟩
  simp [b,Finset.sum_apply, Pi.single_apply, ne]

-- Away from the chosen stars the two colors of edges incident at v can
-- be separated using only Z and v.
private theorem wallsOrBoundedBranchWidth_aux_separator [Fintype U] [Fintype E] (G : Graph U E) (S X : Set E) :
    ∃ Z : Set U, Z.ncard ≤ Shared.Binary.cutOrder G.cut X ∧
      ∀ v ∉ Z, ∃ Y : Set E,
        (∀ u, wallsOrBoundedBranchWidth_aux_split G S Y u → u ∈ insert v Z) ∧
        ∀ e, wallsOrBoundedBranchWidth_aux_inc G e v → (e ∈ Y ↔ e ∈ X) := by
  obtain ⟨Z, size, stars⟩ := wallsOrBoundedBranchWidth_aux_stars G X
  refine ⟨Z,size,?_⟩
  intro v hv
  obtain ⟨a,b,eq,hb⟩ := stars v
  let d := fun (e : E) (u : U) ↦ a u - if e ∈ X then b u else 0
  have same (e : E) : d e (G.tail e) = d e (G.head e) := by
    have h : a (G.head e) - a (G.tail e) =
        X.indicator (G.gradient (ZMod 2) b) e := congrFun eq e
    by_cases he : e ∈ X
    · rw [Set.indicator_of_mem he] at h
      change _ = b (G.head e) - b (G.tail e) at h
      simp only [d,ite_eq_left he]
      linear_combination -h
    · rw [Set.indicator_of_notMem he] at h
      simp [d,he,(sub_eq_zero.mp h)]
  let Y := {e | d e (G.tail e) ≠ a v}
  have atEnd {u : U} {e : E} (h : wallsOrBoundedBranchWidth_aux_inc G e u) : e ∈ Y ↔ d e u ≠ a v := by
    rcases h with rfl | rfl
    · rfl
    · exact iff_of_eq (congrArg (· ≠ a v) (same e))
  refine ⟨Y,?_,?_⟩
  · rintro u ⟨⟨e,_,he,ie⟩,⟨f,_,hf,jf⟩⟩
    by_contra hn
    have zero : b u = 0 := by
      rw [hb u (fun h ↦ hn (.inr h)),ite_eq_right (fun h ↦ hn (.inl h))]
    apply hf
    rw [atEnd jf, show d f u = d e u by simp [d,zero]]
    exact (atEnd ie).mp he
  · intro e he
    rw [atEnd he]
    simp [d,hb v hv]

end

section

variable {S X Y : Set E} {Z : Set U} {w c : ℕ} {u v : U}

private theorem wallsOrBoundedBranchWidth_aux_boundary (G : Graph U E) (S : Set E) (v : U) :
    v ∈ middle G S ↔ wallsOrBoundedBranchWidth_aux_split G Set.univ S v := by
  have eq (X : Set E) : v ∈ G.tail '' X ∪ G.head '' X ↔ v ∈ wallsOrBoundedBranchWidth_aux_touch G Set.univ X := by
    simp only [Set.mem_union,Set.mem_image,wallsOrBoundedBranchWidth_aux_touch,Set.mem_ofPred_eq,Set.mem_univ,
      true_and,wallsOrBoundedBranchWidth_aux_inc,and_or_left,exists_or]
  exact and_congr (eq _) (eq _)

private theorem wallsOrBoundedBranchWidth_aux_flip (G : Graph U E) (S X : Set E) (v : U) :
    wallsOrBoundedBranchWidth_aux_split G S Xᶜ v ↔ wallsOrBoundedBranchWidth_aux_split G S X v := by
  rw [wallsOrBoundedBranchWidth_aux_split,compl_compl,and_comm]
  rfl

-- A minimal set that cannot be split into a tree has many boundary
-- vertices, and no small separation balances these vertices.
private def wallsOrBoundedBranchWidth_aux_small (G : Graph U E) (S : Set E) (c : ℕ) (X : Set E) :=
  (middle G S ∩ wallsOrBoundedBranchWidth_aux_touch G S X).ncard ≤ c

private def wallsOrBoundedBranchWidth_aux_dense (G : Graph U E) (S : Set E) (c : ℕ) :=
  3*c < (middle G S).ncard ∧
  ∀ (X : Set E) (Z : Set U), Z.ncard ≤ c → (∀ v, wallsOrBoundedBranchWidth_aux_split G S X v → v ∈ Z) →
    wallsOrBoundedBranchWidth_aux_small G S c X ∨ wallsOrBoundedBranchWidth_aux_small G S c Xᶜ

private theorem wallsOrBoundedBranchWidth_aux_shore [Fintype U] (G : Graph U E) (S X : Set E) (Z : Set U)
    (sep : ∀ v, wallsOrBoundedBranchWidth_aux_split G S X v → v ∈ Z) :
    (middle G (S ∩ X)).ncard + (middle G S ∩ wallsOrBoundedBranchWidth_aux_touch G S Xᶜ).ncard ≤
      (middle G S).ncard + Z.ncard := by
  have sub : middle G (S ∩ X) ⊆ (middle G S \ wallsOrBoundedBranchWidth_aux_touch G S Xᶜ) ∪ Z := by
    intro v hv
    obtain ⟨⟨e,_,⟨es,ex⟩,ie⟩,⟨f,_,fn,jf⟩⟩ := (wallsOrBoundedBranchWidth_aux_boundary _ _ _).mp hv
    have h : v ∈ wallsOrBoundedBranchWidth_aux_touch G S X := ⟨e,es,ex,ie⟩
    by_cases hm : v ∈ wallsOrBoundedBranchWidth_aux_touch G S Xᶜ
    · exact .inr (sep v ⟨h,hm⟩)
    have fs : f ∉ S := fun k ↦ hm ⟨f,k,fun l ↦ fn ⟨k,l⟩,jf⟩
    exact .inl ⟨(wallsOrBoundedBranchWidth_aux_boundary _ _ _).mpr
      ⟨⟨e,trivial,es,ie⟩,⟨f,trivial,fs,jf⟩⟩,hm⟩
  have bound := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (middle G S) (wallsOrBoundedBranchWidth_aux_touch G S Xᶜ)
  omega

private theorem wallsOrBoundedBranchWidth_aux_minimal [Fintype U] [Fintype E] (G : Graph U E)
    (ne : (Set.univ : Set E).Nonempty) (c : ℕ)
    (bad : ¬ BranchTree G (3*c+3) Set.univ) :
    ∃ S : Set E, wallsOrBoundedBranchWidth_aux_dense G S c := by
  let m := 3*c+3
  let F := {S : Set E | S.Nonempty ∧ (middle G S).ncard ≤ m ∧ ¬ BranchTree G m S}
  obtain ⟨S,⟨hs,width,no⟩,least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨Set.univ,ne,by simp [middle],bad⟩
  have tree (T : Set E) (sub : T ⊂ S) (non : T.Nonempty) (b : (middle G T).ncard ≤ m) :
      BranchTree G m T :=
    by_contra fun h ↦ (Set.ncard_lt_ncard sub).not_ge (least T ⟨non,b,h⟩)
  have divide (X : Set E) (a : (S ∩ X).Nonempty) (b : (S ∩ Xᶜ).Nonempty)
      (l : (middle G (S ∩ X)).ncard ≤ m) (r : (middle G (S ∩ Xᶜ)).ncard ≤ m) :
      False := by
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    have left := tree _ ⟨Set.inter_subset_left (t := X),fun h ↦ hy.2 (h hy.1).2⟩ ⟨x,hx⟩ l
    have right := tree _ ⟨Set.inter_subset_left (t := Xᶜ),fun h ↦ (h hx.1).2 hx.2⟩ ⟨y,hy⟩ r
    have eq : (S ∩ X) ∪ (S ∩ Xᶜ) = S := by rw [← Set.inter_union_distrib_left]; simp
    have dis : Disjoint (S ∩ X) (S ∩ Xᶜ) := Set.disjoint_left.mpr fun _ i j ↦ j.2 i.2
    apply no
    exact eq ▸ (BranchTree.fork dis left right (by rw [eq]; exact width))
  refine ⟨S,?_,?_⟩
  · obtain ⟨e,he⟩ := hs
    have rest : (S ∩ ({e} : Set E)ᶜ).Nonempty := by
      by_contra h
      have eq : S = {e} := Set.Subset.antisymm (fun x hx ↦
        by_contra fun hn ↦ h ⟨x,hx,hn⟩) (Set.singleton_subset_iff.mpr he)
      rw [eq] at no width
      exact no (.leaf _ width)
    let Z : Set U := {G.tail e,G.head e}
    have size : Z.ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    have sep : ∀ v, wallsOrBoundedBranchWidth_aux_split G S {e} v → v ∈ Z := by
      rintro v ⟨⟨_,_,rfl,h⟩,_⟩
      exact h.imp Eq.symm Eq.symm
    have L := wallsOrBoundedBranchWidth_aux_shore G S {e} Z sep
    have R := wallsOrBoundedBranchWidth_aux_shore G S {e}ᶜ Z (fun v h ↦ sep v ((wallsOrBoundedBranchWidth_aux_flip _ _ _ _).mp h))
    by_contra! low
    exact divide {e} ⟨e,he,rfl⟩ rest (by unfold m; omega) (by unfold m; omega)
  · intro X Z hz sep
    by_contra! fail
    have active (T : Set E) (h : ¬ wallsOrBoundedBranchWidth_aux_small G S c T) : (S ∩ T).Nonempty := by
      obtain ⟨v,_,e,es,et,_⟩ := (Set.ncard_pos (middle G S ∩ wallsOrBoundedBranchWidth_aux_touch G S T).toFinite).mp
        (lt_of_le_of_lt (Nat.zero_le c) (lt_of_not_ge h))
      exact ⟨e,es,et⟩
    have L := wallsOrBoundedBranchWidth_aux_shore G S X Z sep
    have R := wallsOrBoundedBranchWidth_aux_shore G S Xᶜ Z (fun v h ↦ sep v ((wallsOrBoundedBranchWidth_aux_flip _ _ _ _).mp h))
    rw [compl_compl] at R
    apply divide X (active _ fail.1) (active _ fail.2)
    all_goals unfold wallsOrBoundedBranchWidth_aux_small at fail; omega

end

section

variable {S X Y : Set E} {Z Z' : Set U} {w c : ℕ} {v : U}

-- Retain edges which cannot be covered by a small shore attached at
-- a single vertex outside Z. Enlarging Z can only shrink this set.
private def wallsOrBoundedBranchWidth_aux_core (G : Graph U E) (S : Set E) (c : ℕ) (Z : Set U) : Set E :=
  {e ∈ S | ∀ X : Set E, wallsOrBoundedBranchWidth_aux_small G S c X →
    ∀ v, (∀ u, wallsOrBoundedBranchWidth_aux_split G S X u → u ∈ insert v Z) → e ∉ X}

private theorem wallsOrBoundedBranchWidth_aux_anti (sub : Z ⊆ Z') :
    wallsOrBoundedBranchWidth_aux_core G S c Z' ⊆ wallsOrBoundedBranchWidth_aux_core G S c Z := by
  rintro e ⟨he,avoid⟩
  exact ⟨he,fun X h v sep ↦ avoid X h v fun u k ↦ Set.insert_subset_insert sub (sep u k)⟩

private theorem wallsOrBoundedBranchWidth_aux_union [Fintype U] (dense : wallsOrBoundedBranchWidth_aux_dense G S c)
    (smallX : wallsOrBoundedBranchWidth_aux_small G S c X) (smallY : wallsOrBoundedBranchWidth_aux_small G S c Y)
    (size : Z.ncard ≤ c) (sep : ∀ u, wallsOrBoundedBranchWidth_aux_split G S (X ∪ Y) u → u ∈ Z) :
    wallsOrBoundedBranchWidth_aux_small G S c (X ∪ Y) := by
  rcases dense.2 _ _ size sep with h | h
  · exact h
  let W := middle G S
  let A := fun T ↦ W ∩ wallsOrBoundedBranchWidth_aux_touch G S T
  have sub : W ⊆ A X ∪ A Y ∪ A (X ∪ Y)ᶜ := by
    intro u hu
    obtain ⟨e,_,es,inc⟩ := ((wallsOrBoundedBranchWidth_aux_boundary G S u).mp hu).1
    by_cases he : e ∈ X ∪ Y
    · rcases he with a | b
      · exact .inl (.inl ⟨hu,e,es,a,inc⟩)
      · exact .inl (.inr ⟨hu,e,es,b,inc⟩)
    · exact .inr ⟨hu,e,es,he,inc⟩
  have le : W.ncard ≤ c+c+c :=
    (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add smallX smallY)) h))
  exact (dense.1.not_ge (le.trans (by omega))).elim

private theorem wallsOrBoundedBranchWidth_aux_core_nonempty [Fintype U] [Fintype E]
    (dense : wallsOrBoundedBranchWidth_aux_dense G S c) (size : Z.ncard + 1 ≤ c) :
    (wallsOrBoundedBranchWidth_aux_core G S c Z).Nonempty := by
  have big := dense.1
  obtain ⟨v,hv⟩ := (Set.ncard_pos (middle G S).toFinite).mp (by omega)
  let F := {X : Set E | wallsOrBoundedBranchWidth_aux_small G S c X ∧
    ∃ a, ∀ u, wallsOrBoundedBranchWidth_aux_split G S X u → u ∈ insert a Z}
  have empty : ∅ ∈ F := by
    refine ⟨by simp [wallsOrBoundedBranchWidth_aux_small,wallsOrBoundedBranchWidth_aux_touch],v,?_⟩
    rintro _ ⟨⟨_,_,h,_⟩,_⟩
    exact h.elim
  obtain ⟨X,⟨small,a,sep⟩,best⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨∅,empty⟩
  have chooseEdge : ∃ e ∈ S, e ∉ X ∧
      ∀ u, wallsOrBoundedBranchWidth_aux_split G S X u → u ∉ Z → wallsOrBoundedBranchWidth_aux_inc G e u := by
    by_cases h : wallsOrBoundedBranchWidth_aux_split G S X a
    · obtain ⟨e,he,hx,inc⟩ := h.2
      refine ⟨e,he,hx,fun u hu hz ↦ ?_⟩
      rwa [(sep u hu).resolve_right hz]
    have out : ¬ S ⊆ X := by
      intro sub
      have le : middle G S ⊆ middle G S ∩ wallsOrBoundedBranchWidth_aux_touch G S X := by
        intro u hu
        obtain ⟨e,_,he,ie⟩ := ((wallsOrBoundedBranchWidth_aux_boundary G S u).mp hu).1
        exact ⟨hu,e,he,sub he,ie⟩
      exact big.not_ge (((Set.ncard_le_ncard le).trans small).trans (by omega))
    obtain ⟨e,es,ex⟩ := Set.not_subset.mp out
    exact ⟨e,es,ex,fun u hu hz ↦ (h (((sep u hu).resolve_right hz) ▸ hu)).elim⟩
  obtain ⟨e,es,ex,inc⟩ := chooseEdge
  refine ⟨e,es,?_⟩
  intro Y sy b boundary ey
  have newSep : ∀ u, wallsOrBoundedBranchWidth_aux_split G S (X ∪ Y) u → u ∈ insert b Z := by
    rintro u ⟨⟨i,hi,h,ii⟩,⟨j,hj,nj,ij⟩⟩
    have off : u ∈ wallsOrBoundedBranchWidth_aux_touch G S Yᶜ := ⟨j,hj,fun k ↦ nj (.inr k),ij⟩
    rcases h with ix | iy
    · by_cases hz : u ∈ Z
      · exact .inr hz
      have split : wallsOrBoundedBranchWidth_aux_split G S X u :=
        ⟨⟨i,hi,ix,ii⟩,⟨j,hj,fun k ↦ nj (.inl k),ij⟩⟩
      exact boundary u ⟨⟨e,es,ey,inc u split hz⟩,off⟩
    · exact boundary u ⟨⟨i,hi,iy,ii⟩,off⟩
  have sy' := wallsOrBoundedBranchWidth_aux_union dense small sy ((Set.ncard_insert_le b Z).trans size) newSep
  have lt : X ⊂ X ∪ Y := ⟨Set.subset_union_left, fun h ↦ ex (h (.inr ey))⟩
  exact (Set.ncard_lt_ncard lt).not_ge (best _ ⟨sy',b,newSep⟩)

end

section

variable {S X Y : Set E} {Z : Set U} {w c : ℕ}

-- Recolor the small shores one at a time. A change on a shore attached
-- at v cannot create a new split at a different vertex outside Z.
private theorem wallsOrBoundedBranchWidth_aux_recolor [Fintype U] [Fintype E]
    (dense : wallsOrBoundedBranchWidth_aux_dense G S c) (size : Z.ncard + 1 ≤ c)
    (sep : ∀ v ∉ Z, ∃ Y : Set E, (∀ u, wallsOrBoundedBranchWidth_aux_split G S Y u → u ∈ insert v Z) ∧
      ∀ e, wallsOrBoundedBranchWidth_aux_inc G e v → (e ∈ Y ↔ e ∈ X)) :
    ∃ T : Set E, (∀ e ∈ wallsOrBoundedBranchWidth_aux_core G S c Z, e ∈ T ↔ e ∈ X) ∧
      ∀ u, wallsOrBoundedBranchWidth_aux_split G S T u → u ∈ Z := by
  let split := fun T ↦ {u | wallsOrBoundedBranchWidth_aux_split G S T u ∧ u ∉ Z}
  let F := {T : Set E | (∀ e ∈ wallsOrBoundedBranchWidth_aux_core G S c Z, e ∈ T ↔ e ∈ X) ∧
    ∀ u ∈ split T, ∀ e ∈ S, wallsOrBoundedBranchWidth_aux_inc G e u → (e ∈ T ↔ e ∈ X)}
  obtain ⟨T,⟨core,unchanged⟩,least⟩ := Set.exists_min_image F
    (fun T ↦ (split T).ncard) F.toFinite
    ⟨X,fun _ _ ↦ Iff.rfl,fun _ _ _ _ _ ↦ Iff.rfl⟩
  refine ⟨T,core,?_⟩
  intro v hv
  by_contra vz
  obtain ⟨Y,boundary,atV⟩ := sep v vz
  have choice : ∃ (A : Set E) (p : Prop), wallsOrBoundedBranchWidth_aux_small G S c A ∧
      (∀ u, wallsOrBoundedBranchWidth_aux_split G S A u → u ∈ insert v Z) ∧
      ∀ e ∈ S, wallsOrBoundedBranchWidth_aux_inc G e v → e ∉ A → (e ∈ T ↔ p) := by
    rcases dense.2 Y _ ((Set.ncard_insert_le v Z).trans size) boundary with h | h
    · refine ⟨Y,False,h,boundary,?_⟩
      intro e es ie ey
      rw [unchanged v ⟨hv,vz⟩ e es ie, ← atV e ie]
      exact iff_false_intro ey
    · refine ⟨Yᶜ,True,h,fun u hu ↦ boundary _ ((wallsOrBoundedBranchWidth_aux_flip _ _ _ _).mp hu),?_⟩
      intro e es ie ey
      rw [unchanged v ⟨hv,vz⟩ e es ie, ← atV e ie]
      exact iff_true_intro (not_not.mp ey)
  obtain ⟨A,p,small,cut,agree⟩ := choice
  let B := {e | if e ∈ A then p else e ∈ T}
  have atRoot (e : E) (es : e ∈ S) (ie : wallsOrBoundedBranchWidth_aux_inc G e v) : e ∈ B ↔ p := by
    by_cases he : e ∈ A
    · simp [B,he]
    · simpa only [B,Set.mem_ofPred,ite_eq_right he] using agree e es ie he
  have clear : v ∉ split B := by
    rintro ⟨⟨⟨e,es,eb,ie⟩,⟨f,fs,fb,jf⟩⟩,_⟩
    exact fb ((atRoot f fs jf).mpr ((atRoot e es ie).mp eb))
  have away (u : U) (hu : u ∈ split B) (e : E) (es : e ∈ S) (ie : wallsOrBoundedBranchWidth_aux_inc G e u) :
      e ∈ B ↔ e ∈ T := by
    have off : e ∉ A := by
      intro he
      have all (f : E) (fs : f ∈ S) (jf : wallsOrBoundedBranchWidth_aux_inc G f u) : f ∈ A := by
        by_contra hf
        have eq : u = v :=
          (cut u ⟨⟨e,es,he,ie⟩,⟨f,fs,hf,jf⟩⟩).resolve_right hu.2
        exact clear (eq ▸ hu)
      obtain ⟨⟨i,is',ib,ii⟩,⟨j,js,jb,ij⟩⟩ := hu.1
      have pi : p := by simpa [B,all i is' ii] using ib
      exact jb (by simp [B,all j js ij,pi])
    simp [B,off]
  have sub : split B ⊆ split T := by
    intro u hu
    obtain ⟨⟨i,is',ib,ii⟩,⟨j,js,jb,ij⟩⟩ := hu.1
    exact ⟨⟨⟨i,is',(away u hu i is' ii).mp ib,ii⟩,
      ⟨j,js,fun k ↦ jb ((away u hu j js ij).mpr k),ij⟩⟩,hu.2⟩
  have mem : B ∈ F := by
    constructor
    · intro e he
      have ne := he.2 _ small v cut
      simpa [B,ne] using core e he
    · intro u hu e es ie
      exact (away u hu e es ie).trans (unchanged _ (sub hu) e es ie)
  have lt : split B ⊂ split T := ⟨sub,fun h ↦ clear (h ⟨hv,vz⟩)⟩
  exact (Set.ncard_lt_ncard lt).not_ge (least B mem)

private theorem wallsOrBoundedBranchWidth_aux_monochrome [Fintype U] [Fintype E]
    (dense : wallsOrBoundedBranchWidth_aux_dense G S c) (hc : w+1 ≤ c)
    (low : Shared.Binary.cutOrder G.cut X ≤ w) :
    ∃ Z : Set U, Z.ncard ≤ w ∧
      (wallsOrBoundedBranchWidth_aux_core G S c Z ⊆ Xᶜ ∨ wallsOrBoundedBranchWidth_aux_core G S c Z ⊆ X) := by
  obtain ⟨Z,sz,sep⟩ := wallsOrBoundedBranchWidth_aux_separator G S X
  have size := sz.trans low
  obtain ⟨T,eq,cut⟩ := wallsOrBoundedBranchWidth_aux_recolor dense (by omega : Z.ncard + 1 ≤ c) sep
  refine ⟨Z,size,?_⟩
  rcases dense.2 T Z (by omega) cut with small | small
  · left
    intro e he hx
    exact he.2 T small (G.tail e) (fun u hu ↦ .inr (cut u hu)) ((eq e he).mpr hx)
  · right
    intro e he
    apply (eq e he).mp
    exact not_not.mp (he.2 Tᶜ small (G.tail e) fun u hu ↦
      .inr (cut u ((wallsOrBoundedBranchWidth_aux_flip _ _ _ _).mp hu)))

-- Three deletion sets suffice at a fork, one for each of its incident cuts.
private theorem wallsOrBoundedBranchWidth_aux_layout [Fintype U] [Fintype E]
    (dense : wallsOrBoundedBranchWidth_aux_dense G S (3*w+4)) (layout : Shared.Binary.Layout G.cut w X) :
    ∃ Z : Set U, Z.ncard ≤ w+1 ∧ wallsOrBoundedBranchWidth_aux_core G S (3*w+4) Z ⊆ Xᶜ := by
  induction layout with
  | @leaf T card _ =>
    rw [Nat.card_coe_set_eq] at card
    rcases (Set.ncard_le_one_iff_eq T.toFinite).mp card with rfl | ⟨e,rfl⟩
    · exact ⟨∅,by simp,by simp⟩
    refine ⟨{G.tail e}, by simp, ?_⟩
    intro f hf
    have hit : wallsOrBoundedBranchWidth_aux_touch G S {e} ⊆ {G.head e,G.tail e} := by
      rintro u ⟨_,_,rfl,i⟩
      exact Or.imp Eq.symm Eq.symm (Or.symm i)
    have small : wallsOrBoundedBranchWidth_aux_small G S (3*w+4) {e} :=
      (Set.ncard_le_ncard (Set.inter_subset_right.trans hit)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    exact hf.2 _ small (G.head e) (fun _ h ↦ hit h.1)
  | @fork L R _ _ _ low left right =>
    obtain ⟨A,a,la⟩ := left
    obtain ⟨B,b,rb⟩ := right
    obtain ⟨Z,z,h|h⟩ := wallsOrBoundedBranchWidth_aux_monochrome dense (by omega) low
    · exact ⟨Z,by omega,h⟩
    have size : (A ∪ B ∪ Z).ncard + 1 ≤ 3*w+4 := by
      have := Set.ncard_union_le A B
      have := Set.ncard_union_le (A ∪ B) Z
      omega
    obtain ⟨e,he⟩ := wallsOrBoundedBranchWidth_aux_core_nonempty dense size
    rcases h (wallsOrBoundedBranchWidth_aux_anti Set.subset_union_right he) with hl|hr
    · exact (la (wallsOrBoundedBranchWidth_aux_anti (Set.subset_union_left.trans Set.subset_union_left) he) hl).elim
    · exact (rb (wallsOrBoundedBranchWidth_aux_anti (Set.subset_union_right.trans Set.subset_union_left) he) hr).elim

private theorem wallsOrBoundedBranchWidth_aux_tree [Fintype U] [Fintype E] (G : Graph U E)
    (ne : (Set.univ : Set E).Nonempty) (small : Shared.Binary.branchWidth G.cut ≤ w) :
    BranchTree G (3*(3*w+4)+3) Set.univ := by
  by_contra bad
  obtain ⟨S, dense⟩ := wallsOrBoundedBranchWidth_aux_minimal G ne (3*w+4) bad
  obtain ⟨Z,size,h⟩ := wallsOrBoundedBranchWidth_aux_layout dense ((Shared.Binary.branchWidth_le_iff _ _).mp small)
  obtain ⟨e,he⟩ := wallsOrBoundedBranchWidth_aux_core_nonempty dense (by omega : Z.ncard + 1 ≤ 3*w+4)
  exact h he trivial

end

-- For the large-width case, WallGraph.extract supplies the wall conclusion
-- obtained from Graph Minors X (5.1), Quickly excluding a planar graph (1.6)
-- and Graph Minors XIII (7.1)–(7.2). The small-width case above constructs
-- a branch tree on the original edges, including loops and parallel edges.
/-- Theorem 8.8 (Walls or bounded branch-width). Either the graph contains an
h-wall or it has a bounded branch decomposition and its cut space has bounded
branch-width. With at most one edge that width is zero. -/
theorem wallsOrBoundedBranchWidth (h : ℕ) (hh : 2 ≤ h) (he : Even h) :
    ∃ w : ℕ, ∀ {U E : Type} [Fintype U] [Fintype E] (Γ : Graph U E),
      (2 ≤ Fintype.card E → (∃ H : Wall Γ (h+1), fullWall H) ∨
        (BranchTree Γ w Set.univ ∧ branchWidth Γ.cut ≤ w)) ∧
      (Fintype.card E ≤ 1 → branchWidth Γ.cut = 0 ∧ 0 ≤ w) := by
  obtain ⟨k,wide⟩ := Shared.WallGraph.extract (h+1)
  refine ⟨3*(3*k+4)+3,?_⟩
  intro U E _ _ Γ
  rw [branchWidth_eq]
  constructor
  · intro many
    rcases le_or_gt (Shared.Binary.branchWidth Γ.cut) k with low | high
    · have ne : Nonempty E := Fintype.card_pos_iff.mp (by omega)
      exact .inr ⟨wallsOrBoundedBranchWidth_aux_tree Γ Set.univ_nonempty low,by omega⟩
    have eq : Γ.cut = Shared.WallGraph.graph Γ.tail Γ.head := by
      have grad : Γ.gradient (ZMod 2) = Shared.Clique.cuts Γ.tail Γ.head := by
        apply LinearMap.ext
        intro a
        funext e
        change a (Γ.head e) - a (Γ.tail e) = a (Γ.tail e) + a (Γ.head e)
        rw [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
      exact congrArg LinearMap.range grad
    have width : Shared.Binary.branchWidth
        (Shared.Binary.project (Shared.WallGraph.graph Γ.tail Γ.head) Set.univ) =
        Shared.Binary.branchWidth Γ.cut := by
      rw [← eq]
      exact Shared.Binary.branchWidth_equiv (Equiv.Set.univ E) Γ.cut
    obtain ⟨M⟩ := wide Γ.tail Γ.head Set.univ (width.symm ▸ high)
    obtain ⟨H,all⟩ := wallsOrBoundedBranchWidth_aux_wall (by omega) M
    exact .inl ⟨H,hh,he,all⟩
  · intro few
    refine ⟨Nat.eq_zero_of_le_zero (Shared.Binary.branchWidth_le_of_layout
      (.leaf ?_ ?_)),Nat.zero_le _⟩
    · rwa [Nat.card_congr (Equiv.Set.univ E), Nat.card_eq_fintype_card]
    · rw [← Shared.Binary.cutOrder_compl,Set.compl_univ]
      simp

end GroupOptimization.DeltaModularIP.Disk
end
