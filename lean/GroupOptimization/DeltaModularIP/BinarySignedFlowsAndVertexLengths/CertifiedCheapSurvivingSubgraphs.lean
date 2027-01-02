import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.CertifiedCheapSurvivingSubgraphsHelpers
import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.IntegralPaths
import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.NoTwoHeavySublists

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow
open VertexLengths

section

variable {V E G : Type} [AddCommGroup G] {Γ : GainMultidigraph V E G}

private theorem certifiedCheapSurvivingSubgraphs_aux_union [DecidableEq E] (w : E → ℝ) (hw : 0 ≤ w)
    (A B : Finset E) : ∑ a ∈ A ∪ B, w a ≤ (∑ a ∈ A, w a) + ∑ a ∈ B, w a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hw i)

private theorem certifiedCheapSurvivingSubgraphs_aux_list (w : E → ℝ) (hw : 0 ≤ w)
    (l : List E) : ∑ a ∈ l.toFinset, w a ≤ (l.map w).sum := by
  have h := ((List.dedup_sublist l).map w).sum_le_sum (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hw a)
  rwa [← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup] at h

omit [AddCommGroup G] in
private theorem certifiedCheapSurvivingSubgraphs_aux_at {x y z : V} {l : List E}
    (h : Follows Γ x l y) (hz : z ∈ l.map Γ.tail) :
    ∃ a b, l = a ++ b ∧ Follows Γ x a z ∧ Follows Γ z b y ∧ b ≠ [] := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
  obtain ⟨u,hu,hb⟩ := (follows_append _ _).mp h
  rw [hb.1]
  exact ⟨_,_,rfl,hu,hb,List.cons_ne_nil _ _⟩

private theorem certifiedCheapSurvivingSubgraphs_aux_erase {D : GainMultidigraph V E Unit}
    {x y : V} {l : List E} (h : Follows D x l y) :
    ∃ P : ArcPath D, P.start = x ∧ P.finish = y ∧ P.arcs.Sublist l := by
  by_cases hd : RationalWalks.Repeats D.tail l
  · obtain ⟨P,hs,hf,hp⟩ := certifiedCheapSurvivingSubgraphs_aux_erase (hd.bypass h)
    exact ⟨P,hs,hf,hp.trans hd.remainder⟩
  by_cases hy : y ∈ l.map D.tail
  · obtain ⟨a,b,rfl,ha,_,hb⟩ := certifiedCheapSurvivingSubgraphs_aux_at h hy
    obtain ⟨P,hs,hf,hp⟩ := certifiedCheapSurvivingSubgraphs_aux_erase ha
    exact ⟨P,hs,hf,hp.trans (List.sublist_append_left ..)⟩
  have hn : (l.map D.tail).Nodup := not_not.mp (mt RationalWalks.repeats_iff.mpr hd)
  refine ⟨⟨⟨x,y,l,h⟩,?_⟩,rfl,rfl,List.Sublist.refl _⟩
  rw [walk_verts_eq,List.nodup_append_comm,List.singleton_append,List.nodup_cons]
  exact ⟨hy,hn⟩
termination_by l.length
decreasing_by
  · exact hd.shorter
  · have := List.length_pos_iff.mpr hb
    simp_all only [List.length_append]; omega

/-- A linkage survives every deletion of fewer vertices than its size. Project
the arcs before charging their weight, so repeated projections are paid once. -/
private theorem certifiedCheapSurvivingSubgraphs_aux_link {I E' : Type}
    [Fintype V] [Fintype E'] (D : GainMultidigraph V E' Unit) (π : E' → E)
    (w : E → ℝ) (hw : 0 ≤ w) (A B : Finset V) (hAB : Disjoint A B)
    (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (S : Finset I) (θ : I → ℝ)
    (pos : ∀ i ∈ S, 0 < θ i) (mass : (k : ℝ) ≤ ∑ i ∈ S, θ i)
    (uses : I → V → Prop) [∀ i v, Decidable (uses i v)]
    (load : ∀ v, ∑ i ∈ S with uses i v, θ i ≤ 1)
    (paths : ∀ i ∈ S, ∃ (x y : V) (l : List E'), x ∈ A ∧ y ∈ B ∧ Follows D x l y ∧
      (l.map (w ∘ π)).sum < b ∧ (∀ e ∈ l, uses i (D.tail e)) ∧ uses i y) :
    ∃ F : Finset E, (∑ j ∈ F, w j) < k * b ∧
      ∀ X : Finset V, X.card < k → ∃ (x y : V) (l : List E'), x ∈ A ∧ y ∈ B ∧
        Follows D x l y ∧ ∀ j ∈ l, π j ∈ F ∧ D.tail j ∉ X := by
  have route (i : S) : ∃ P : ArcPath D, FromTo A B P ∧ (P.arcs.map (w ∘ π)).sum < b ∧
      ∀ v ∈ P.toWalk.verts, uses i v := by
    obtain ⟨x,y,l,hx,hy,h,lt,ht,hf⟩ := paths i i.property
    obtain ⟨P,ps,pf,hp⟩ := certifiedCheapSurvivingSubgraphs_aux_erase h
    refine ⟨P,⟨ps.symm ▸ hx,pf.symm ▸ hy⟩,lt_of_le_of_lt ?_ lt,?_⟩
    · exact (hp.map _).sum_le_sum fun z hz ↦ by
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
        exact hw _
    · intro v hv
      rw [walk_verts_eq,List.mem_append,List.mem_singleton,pf] at hv
      rcases hv with hv|rfl
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
        exact ht _ (hp.subset hj)
      exact hf
  choose P hp cheap mem using route
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have eq (u : I → ℝ) : ∑ i, u (f i) = ∑ i ∈ S, u i := by
    rw [sum_subtype S (p := fun i ↦ i ∈ S) (F := inferInstanceAs (Fintype S)) (fun i ↦ Iff.rfl)]
    exact Fintype.sum_equiv f _ _ fun _ ↦ rfl
  have cap (v) : ∑ i with v ∈ (P (f i)).toWalk.verts, θ (f i) ≤ 1 := by
    refine le_trans ?_ (load v)
    rw [sum_filter,sum_filter,← eq]
    refine sum_le_sum fun i _ ↦ ?_
    split
    · rw [ite_eq_left (mem _ _ ‹_›)]
    · split <;> [exact (pos _ (f i).property).le; exact le_rfl]
  obtain ⟨U,hu,hc⟩ := integralPaths D (w ∘ π) (fun j ↦ hw _) A B hAB k hk b
    (fun i ↦ P (f i)) (fun i ↦ θ (f i)) (fun _ ↦ hp _) (fun i ↦ pos _ (f i).property)
    ((eq θ).symm ▸ mass) cap (fun i ↦ cheap _)
  let F i := ((U.path i).arcs.map π).toFinset
  refine ⟨univ.biUnion F,?_,fun X hX ↦ ?_⟩
  · have total (s : Finset (Fin k)) :
        (∑ j ∈ s.biUnion F,w j) ≤ ∑ i ∈ s, ((U.path i).arcs.map (w ∘ π)).sum := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [biUnion_insert,sum_insert hi]
        refine (certifiedCheapSurvivingSubgraphs_aux_union w hw _ _).trans (add_le_add ?_ ih)
        simpa [F] using certifiedCheapSurvivingSubgraphs_aux_list w hw ((U.path i).arcs.map π)
    exact (total univ).trans_lt hc
  · have ok : ∃ i, ∀ v ∈ (U.path i).toWalk.verts, v ∉ X := by
      by_contra! h
      choose v hv hXv using h
      let a : Fin k → X := fun i ↦ ⟨v i,hXv i⟩
      have inj : Function.Injective a := by
        intro i j he
        have h : v i = v j := congrArg Subtype.val he
        by_contra ne
        exact U.disjoint ne (hv i) (h.symm ▸ hv j)
      exact hX.not_ge (by simpa using Fintype.card_le_of_injective a inj)
    obtain ⟨i,hi⟩ := ok
    refine ⟨_,_,_,(hu i).1,(hu i).2,(U.path i).follows,fun j hj ↦ ⟨?_,hi _ (tail_mem_verts _ hj)⟩⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr (List.mem_map_of_mem hj)⟩

private def certifiedCheapSurvivingSubgraphs_aux_no (L : CycleList Γ) (p : ℝ) :=
  ¬ ∃ A B : CycleList Γ, A.Sublist L ∧ B.Sublist L ∧ Disjoint A.vertices B.vertices ∧
    p ≤ (∑ i, A.mass i) ∧ p ≤ ∑ i, B.mass i

private theorem certifiedCheapSurvivingSubgraphs_aux_sub (L : CycleList Γ)
    (A : Finset (Fin L.count)) (x : Fin L.count → ℝ) (hx : 0 ≤ x) (h : x ≤ L.mass) :
    ∃ T : CycleList Γ, T.Sublist L ∧ (∑ i, T.mass i) = ∑ i ∈ A, x i ∧
      ∀ v ∈ T.vertices, ∃ i ∈ A, 0 < x i ∧ v ∈ (L.C i).verts := by
  let S := A.filter fun i ↦ 0 < x i
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let T : CycleList Γ := ⟨S.card,fun i ↦ L.C (f i),fun _ ↦ L.nonzero _,fun i ↦ x (f i),
    fun i ↦ (mem_filter.mp (f i).property).2⟩
  refine ⟨T,⟨f.toEmbedding.trans (Function.Embedding.subtype _),fun i ↦ ⟨rfl,h _⟩⟩,?_,?_⟩
  · calc
      _ = ∑ i : S, x i := Fintype.sum_equiv f _ _ fun _ ↦ rfl
      _ = ∑ i ∈ S, x i := (sum_attach S x).trans rfl
      _ = _ := sum_subset (filter_subset _ _) fun i hi hn ↦ le_antisymm
        (not_lt.mp fun ht ↦ hn (mem_filter.mpr ⟨hi,ht⟩)) (hx i)
  · rintro v ⟨i,hi⟩
    exact ⟨_,(mem_filter.mp (f i).property).1,(mem_filter.mp (f i).property).2,hi⟩

/-- Greedily match intersecting occurrences until one side has lost the
required mass. The load estimate holds for every nonnegative vertex toll. -/
private theorem certifiedCheapSurvivingSubgraphs_aux_pair (L : CycleList Γ)
    (A B : Finset (Fin L.count)) (dis : Disjoint A B) (p : ℝ)
    (no : certifiedCheapSurvivingSubgraphs_aux_no L p)
    (r : ℝ) (x : Fin L.count → ℝ) (hx : 0 ≤ x) (h : x ≤ L.mass)
    (ha : p + r ≤ ∑ i ∈ A, x i) (hb : p + r ≤ ∑ i ∈ B, x i) :
    ∃ μ : Fin L.count × Fin L.count → ℝ, 0 ≤ μ ∧ r ≤ ∑ a, μ a ∧
      (∀ a, 0 < μ a → a.1 ∈ A ∧ a.2 ∈ B ∧ ¬ Disjoint (L.C a.1).verts (L.C a.2).verts) ∧
      ∀ u : Fin L.count → ℝ, 0 ≤ u → ∑ a, μ a * (u a.1 + u a.2) ≤ ∑ i, x i * u i := by
  by_cases hr : r ≤ 0
  · refine ⟨0,le_rfl,by simpa using hr,by simp,fun u hu ↦ ?_⟩
    simpa using sum_nonneg (s := univ) (fun i _ ↦ mul_nonneg (hx i) (hu i))
  have meet : ∃ i ∈ A, ∃ j ∈ B, 0 < x i ∧ 0 < x j ∧
      ¬ Disjoint (L.C i).verts (L.C j).verts := by
    by_contra! bad
    obtain ⟨U,hu,eu,vu⟩ := certifiedCheapSurvivingSubgraphs_aux_sub L A x hx h
    obtain ⟨W,hw,ew,vw⟩ := certifiedCheapSurvivingSubgraphs_aux_sub L B x hx h
    apply no
    refine ⟨U,W,hu,hw,Set.disjoint_left.mpr ?_,by linarith,by linarith⟩
    intro v hv hv'
    obtain ⟨i,hi,pi,vi⟩ := vu _ hv
    obtain ⟨j,hj,pj,vj⟩ := vw _ hv'
    exact disjoint_left.mp (bad i hi j hj pi pj) vi vj
  obtain ⟨i,hi,j,hj,pi,pj,hij⟩ := meet
  have ni := disjoint_left.mp dis hi
  have nj := disjoint_right.mp dis hj
  have ne : i ≠ j := fun e ↦ nj (e ▸ hi)
  let d := min (x i) (x j)
  have dp : 0 < d := lt_min pi pj
  let y := fun a ↦ x a - (if i = a then d else 0) - (if j = a then d else 0)
  have lo : 0 ≤ y := by
    intro a
    change 0 ≤ y a
    by_cases ia : i = a
    · subst a; simp [y,ne.symm,d]
    by_cases ja : j = a
    · subst a; simp [y,ne,d]
    simp [y,ia,ja,show 0 ≤ x a from hx a]
  have le : y ≤ x := by
    intro a
    unfold y
    split_ifs <;> linarith
  have ya : p + (r-d) ≤ ∑ i ∈ A, y i := by
    simp [y,sum_sub_distrib,hi,nj]; linarith
  have yb : p + (r-d) ≤ ∑ i ∈ B, y i := by
    simp [y,sum_sub_distrib,hj,ni]; linarith
  obtain ⟨μ,hμ,hm,supp,load⟩ := certifiedCheapSurvivingSubgraphs_aux_pair L A B dis p no
    (r-d) y lo (le.trans h) ya yb
  refine ⟨fun a ↦ μ a + if (i,j) = a then d else 0, fun a ↦ add_nonneg (hμ a)
    (by split <;> linarith),?_,fun a hpos ↦ ?_,fun u hu ↦ ?_⟩
  · simp [sum_add_distrib]; linarith
  · by_cases e : (i,j) = a
    · subst a; exact ⟨hi,hj,hij⟩
    exact supp _ (by simpa [e] using hpos)
  · have l := load u hu
    simp [y,sub_mul,ite_mul,sum_sub_distrib] at l
    simp [add_mul,ite_mul,sum_add_distrib]
    linarith
termination_by (univ.filter fun i ↦ 0 < x i).card
decreasing_by
  apply card_lt_card
  have sub : (univ.filter fun i ↦ 0 < y i) ⊆ univ.filter fun i ↦ 0 < x i :=
    fun a ha ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans_le (le a)⟩
  apply (ssubset_iff_of_subset sub).mpr
  rcases le_total (x i) (x j) with e|e
  · exact ⟨i,by simp [pi],by simp [y,d,min_eq_left e,ne.symm]⟩
  · exact ⟨j,by simp [pj],by simp [y,d,min_eq_right e,ne]⟩

omit [AddCommGroup G] in
private theorem certifiedCheapSurvivingSubgraphs_aux_rotate (C : SimpleCycle Γ)
    {v : V} (hv : v ∈ C.verts) :
    ∃ l, Follows Γ v l v ∧ l.Perm C.arcs := by
  have h : Follows Γ C.start C.arcs C.start := C.closed ▸ C.follows
  obtain ⟨a,b,eq,ha,hb,_⟩ := certifiedCheapSurvivingSubgraphs_aux_at h
    (List.mem_toFinset.mp hv)
  exact ⟨b ++ a,(follows_append _ _).mpr ⟨_,hb,ha⟩,by rw [eq]; exact List.perm_append_comm⟩

omit [AddCommGroup G] in
private theorem certifiedCheapSurvivingSubgraphs_aux_piece (C : SimpleCycle Γ)
    {x y : V} (hx : x ∈ C.verts) (hy : y ∈ C.verts) (w : E → ℝ) (hw : 0 ≤ w) :
    ∃ l, Follows Γ x l y ∧ (l.map w).sum ≤ (C.arcs.map w).sum ∧
      ∀ e ∈ l, Γ.tail e ∈ C.verts := by
  obtain ⟨l,h,perm⟩ := certifiedCheapSurvivingSubgraphs_aux_rotate C hx
  obtain ⟨a,b,eq,ha,_,_⟩ := certifiedCheapSurvivingSubgraphs_aux_at h
    ((perm.map Γ.tail).mem_iff.mpr (List.mem_toFinset.mp hy))
  refine ⟨a,ha,?_,fun e he ↦ List.mem_toFinset.mpr
    ((perm.map _).mem_iff.mp (List.mem_map_of_mem (by rw [eq]; exact List.mem_append_left _ he)))⟩
  rw [← (perm.map w).sum_eq,eq,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right (List.sum_nonneg fun u hu ↦ by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hu
    exact hw _)

private def certifiedCheapSurvivingSubgraphs_aux_part (L : CycleList Γ)
    (loc : Fin L.count → V) (S : Finset V) := univ.filter fun i ↦ loc i ∈ S

variable [Fintype V] [Fintype E]

private theorem certifiedCheapSurvivingSubgraphs_aux_middle [Fintype G] (L : CycleList Γ)
    (w : E → ℝ) (hw : 0 ≤ w) (b : ℝ) (cheap : ∀ i, ((L.C i).arcs.map w).sum < b)
    (load : ∀ v, L.load v ≤ 1) (loc : Fin L.count → V) (hloc : ∀ i, loc i ∈ (L.C i).verts)
    (B : Finset V) (φ : V → G) (k : ℕ) (hk : 1 ≤ k)
    (mass : (k : ℝ) ≤ ∑ i ∈ certifiedCheapSurvivingSubgraphs_aux_part L loc B, L.mass i) :
    ∃ F : Finset E, (∑ j ∈ F, w j) < k * b ∧
      ∀ X : Finset V, X.card * Fintype.card G < k → ∃ (x y : V) (l : List E),
        x ∈ B ∧ y ∈ B ∧ Follows Γ x l y ∧ φ x + (l.map Γ.gain).sum ≠ φ y ∧
        ∀ j ∈ l, j ∈ F ∧ Γ.tail j ∉ X := by
  let A' := univ.filter fun t : V × G ↦ t.1 ∈ B ∧ t.2 = φ t.1
  let B' := univ.filter fun t : V × G ↦ t.1 ∈ B ∧ t.2 ≠ φ t.1
  have hd : Disjoint A' B' := disjoint_left.mpr fun _ h h' ↦
    (mem_filter.mp h').2.2 (mem_filter.mp h).2.2
  let S := certifiedCheapSurvivingSubgraphs_aux_part L loc B
  have cap (v : V × G) :
      ∑ i ∈ S with v.1 ∈ (L.C i).verts, L.mass i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ S))
      (fun i _ _ ↦ (L.positive i).le)).trans (load _)
  have route (i) (hi : i ∈ S) : ∃ (x y : V × G) (l : List (E × G)),
      x ∈ A' ∧ y ∈ B' ∧ Follows (cover Γ) x l y ∧ (l.map (w ∘ Prod.fst)).sum < b ∧
      (∀ e ∈ l, ((cover Γ).tail e).1 ∈ (L.C i).verts) ∧ y.1 ∈ (L.C i).verts := by
    obtain ⟨l,h,perm⟩ := certifiedCheapSurvivingSubgraphs_aux_rotate (L.C i) (hloc i)
    obtain ⟨q,hq,eq⟩ := certifiedCheapSurvivingSubgraphs_aux_lift h (φ (loc i))
    have hb := (mem_filter.mp hi).2
    refine ⟨_,_,q,mem_filter.mpr ⟨mem_univ _,hb,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,hb,?_⟩,hq,?_,fun e he ↦ ?_,hloc i⟩
    · change φ (loc i) + (l.map Γ.gain).sum ≠ φ (loc i)
      rw [(perm.map Γ.gain).sum_eq,ne_eq,add_eq_left]
      exact L.nonzero _
    · rw [← List.map_map,eq,(perm.map w).sum_eq]; exact cheap _
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := Γ.tail)
        (perm.subset (eq ▸ List.mem_map_of_mem (f := Prod.fst) he)))
  obtain ⟨F,hf,ok⟩ := certifiedCheapSurvivingSubgraphs_aux_link (cover Γ) Prod.fst w hw
    A' B' hd k hk b S L.mass (fun i _ ↦ L.positive i) mass
    (fun i v ↦ v.1 ∈ (L.C i).verts) cap route
  refine ⟨F,hf,fun X hX ↦ ?_⟩
  obtain ⟨x,y,l,hx,hy,hl,hmem⟩ := ok (X ×ˢ univ) (by simpa using hX)
  obtain ⟨follow,eq⟩ := certifiedCheapSurvivingSubgraphs_aux_proj hl
  obtain ⟨xB,ex⟩ := (mem_filter.mp hx).2
  obtain ⟨yB,ey⟩ := (mem_filter.mp hy).2
  refine ⟨_,_,_,xB,yB,follow,by rwa [← ex,← eq],?_⟩
  intro j hj
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
  exact ⟨(hmem _ ha).1,fun h ↦ (hmem _ ha).2 (mem_product.mpr ⟨h,mem_univ _⟩)⟩

private theorem certifiedCheapSurvivingSubgraphs_aux_return (L : CycleList Γ)
    (w : E → ℝ) (hw : 0 ≤ w) (b : ℝ) (cheap : ∀ i, ((L.C i).arcs.map w).sum < b)
    (load : ∀ v, L.load v ≤ 1) (loc : Fin L.count → V) (hloc : ∀ i, loc i ∈ (L.C i).verts)
    (C A : Finset V) (dis : Disjoint C A) (k : ℕ) (hk : 1 ≤ k)
    (p : ℝ) (no : certifiedCheapSurvivingSubgraphs_aux_no L p)
    (mc : p + k ≤ ∑ i ∈ certifiedCheapSurvivingSubgraphs_aux_part L loc C, L.mass i)
    (ma : p + k ≤ ∑ i ∈ certifiedCheapSurvivingSubgraphs_aux_part L loc A, L.mass i) :
    ∃ F : Finset E, (∑ j ∈ F, w j) < k * (2*b) ∧
      ∀ X : Finset V, X.card < k → ∃ (x y : V) (l : List E), x ∈ C ∧ y ∈ A ∧
        Follows Γ x l y ∧ ∀ j ∈ l, j ∈ F ∧ Γ.tail j ∉ X := by
  let U := certifiedCheapSurvivingSubgraphs_aux_part L loc C
  let W := certifiedCheapSurvivingSubgraphs_aux_part L loc A
  have hd : Disjoint U W := disjoint_left.mpr fun i hi hj ↦
    disjoint_left.mp dis (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨μ,hμ,mass,supp,cost⟩ := certifiedCheapSurvivingSubgraphs_aux_pair L U W hd p no
    k L.mass (fun i ↦ (L.positive i).le) le_rfl mc ma
  let S := univ.filter fun a ↦ 0 < μ a
  let uses := fun a : Fin L.count × Fin L.count ↦ fun v ↦
    v ∈ (L.C a.1).verts ∨ v ∈ (L.C a.2).verts
  have cap (v : V) : ∑ a ∈ S with uses a v, μ a ≤ 1 := by
    let u := fun i ↦ if v ∈ (L.C i).verts then (1 : ℝ) else 0
    have hu : 0 ≤ u := fun i ↦ by simp [u]; split <;> norm_num
    refine le_trans ?_ ((cost u hu).trans ?_)
    · rw [sum_filter]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        fun a _ _ ↦ mul_nonneg (hμ a) (add_nonneg (hu _) (hu _)))
      refine sum_le_sum fun a _ ↦ ?_
      split
      · apply le_mul_of_one_le_right (hμ a)
        rcases (show uses a v from ‹_›) with h|h
        · exact le_add_of_le_of_nonneg (by simp [u,h]) (hu _)
        · exact le_add_of_nonneg_of_le (hu _) (by simp [u,h])
      · exact mul_nonneg (hμ a) (add_nonneg (hu _) (hu _))
    · simpa only [CycleList.load,u,mul_ite,mul_one,mul_zero,sum_filter] using load v
  let D : GainMultidigraph V E Unit := ⟨Γ.toArcEndpoints,fun _ ↦ ()⟩
  have forget {l : List E} {x y} (h : Follows Γ x l y) : Follows D x l y := by
    induction l generalizing x with
    | nil => exact h
    | cons i l ih => exact ⟨h.1,ih h.2⟩
  have back {l : List E} {x y} (h : Follows D x l y) : Follows Γ x l y := by
    induction l generalizing x with
    | nil => exact h
    | cons i l ih => exact ⟨h.1,ih h.2⟩
  have ms : (k : ℝ) ≤ ∑ a ∈ S, μ a := by
    refine mass.trans (le_of_eq (sum_subset (subset_univ S) ?_).symm)
    intro i _ hi
    exact le_antisymm (not_lt.mp fun hp ↦ hi (mem_filter.mpr ⟨mem_univ _,hp⟩)) (hμ i)
  suffices link : ∃ F : Finset E, (∑ j ∈ F, w j) < k * (2*b) ∧
      ∀ X : Finset V, X.card < k → ∃ (x y : V) (l : List E), x ∈ C ∧ y ∈ A ∧
        Follows D x l y ∧ ∀ j ∈ l, j ∈ F ∧ D.tail j ∉ X by
    obtain ⟨F,hF,t⟩ := link
    refine ⟨F,hF,fun X hx ↦ ?_⟩
    obtain ⟨x,y,l,hx,hy,hf,h⟩ := t X hx
    exact ⟨x,y,l,hx,hy,back hf,h⟩
  refine certifiedCheapSurvivingSubgraphs_aux_link D id w hw C A dis k hk (2*b)
    S μ (fun i hi ↦ (mem_filter.mp hi).2) ms uses cap ?_
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj,meet⟩ := supp _ (mem_filter.mp h).2
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp meet
  obtain ⟨l,hl,wl,vl⟩ := certifiedCheapSurvivingSubgraphs_aux_piece (L.C i) (hloc i) hz w hw
  obtain ⟨r,hr,wr,vr⟩ := certifiedCheapSurvivingSubgraphs_aux_piece (L.C j) hz' (hloc j) w hw
  refine ⟨_,_,l ++ r,(mem_filter.mp hi).2,(mem_filter.mp hj).2,
    forget ((follows_append _ _).mpr ⟨_,hl,hr⟩),?_,?_,Or.inr (hloc j)⟩
  · simp only [Function.comp_id,List.map_append,List.sum_append]
    linarith [cheap i,cheap j]
  · intro e he
    exact (List.mem_append.mp he).imp (vl e) (vr e)

private def certifiedCheapSurvivingSubgraphs_aux_tails (Γ : GainMultidigraph V E G)
    (l : List E) := (l.map Γ.tail).toFinset

private def certifiedCheapSurvivingSubgraphs_aux_wt (L : CycleList Γ)
    (loc : Fin L.count → V) (l : List E) :=
  ∑ i ∈ certifiedCheapSurvivingSubgraphs_aux_part L loc
    (certifiedCheapSurvivingSubgraphs_aux_tails Γ l), L.mass i

omit [Fintype V] [Fintype E] in
private theorem certifiedCheapSurvivingSubgraphs_aux_append (L : CycleList Γ)
    (loc : Fin L.count → V) (l r : List E) :
    certifiedCheapSurvivingSubgraphs_aux_wt L loc (l ++ r) ≤
      certifiedCheapSurvivingSubgraphs_aux_wt L loc l +
        certifiedCheapSurvivingSubgraphs_aux_wt L loc r := by
  let f := fun l ↦ certifiedCheapSurvivingSubgraphs_aux_part L loc
    (certifiedCheapSurvivingSubgraphs_aux_tails Γ l)
  have h : f (l ++ r) = f l ∪ f r := by
    ext
    simp [f,certifiedCheapSurvivingSubgraphs_aux_part,certifiedCheapSurvivingSubgraphs_aux_tails,or_and_right,exists_or]
  change ∑ i ∈ f (l ++ r), L.mass i ≤ _
  rw [h]
  exact certifiedCheapSurvivingSubgraphs_aux_union _ (fun i ↦ (L.positive i).le) _ _

omit [Fintype V] [Fintype E] in
private theorem certifiedCheapSurvivingSubgraphs_aux_split (L : CycleList Γ)
    (loc : Fin L.count → V) (hloc : ∀ i, loc i ∈ (L.C i).verts) (load : ∀ v, L.load v ≤ 1)
    (t : ℝ) (ht : 0 < t) (l : List E) (h : t ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc l) :
    ∃ a b, l = a ++ b ∧ t ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc a ∧
      certifiedCheapSurvivingSubgraphs_aux_wt L loc a < t+1 := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [certifiedCheapSurvivingSubgraphs_aux_wt,certifiedCheapSurvivingSubgraphs_aux_tails,
      certifiedCheapSurvivingSubgraphs_aux_part] at h
    exact (ht.not_ge h).elim
  | append_singleton l e ih =>
    by_cases he : t ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc l
    · obtain ⟨a,b,rfl,h1,h2⟩ := ih he
      exact ⟨a,b ++ [e],List.append_assoc ..,h1,h2⟩
    refine ⟨_,[],(List.append_nil _).symm,h,?_⟩
    apply (certifiedCheapSurvivingSubgraphs_aux_append L loc l [e]).trans_lt
    apply add_lt_add_of_lt_of_le (lt_of_not_ge he)
    refine le_trans ?_ (load (Γ.tail e))
    refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ (L.positive i).le)
    have eq : loc i = Γ.tail e := by
      simpa [certifiedCheapSurvivingSubgraphs_aux_part,certifiedCheapSurvivingSubgraphs_aux_tails] using hi
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ hloc i⟩

omit [Fintype V] [Fintype E] in
private theorem certifiedCheapSurvivingSubgraphs_aux_heavy (L : CycleList Γ)
    (s : ℕ) (hs : 1 ≤ s) (no : ¬ L.ContainsDisjoint s)
    (t : ℝ) (ht : 0 ≤ t) (mass : ((s-1 : ℕ) : ℝ)*t < ∑ i, L.mass i) :
    ∃ (Q : SimpleCycle Γ) (loc : Fin L.count → V),
      (∃ i, Q = L.C i) ∧ (∀ i, loc i ∈ (L.C i).verts) ∧
      t < certifiedCheapSurvivingSubgraphs_aux_wt L loc Q.arcs := by
  let good := fun S : Finset (Fin L.count) ↦
    (S : Set (Fin L.count)).Pairwise fun i j ↦ Disjoint (L.C i).verts (L.C j).verts
  obtain ⟨S,hs',max⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨∅,by simp [good]⟩
  have pair := (mem_filter.mp hs').2
  have small : S.card ≤ s - 1 := by
    by_contra! h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s) (β := S) (by simp; omega)
    let j := f.trans (Function.Embedding.subtype (fun i ↦ i ∈ S))
    exact no ⟨j,fun i i' ne ↦ pair (f i).property (f i').property (j.injective.ne ne)⟩
  have hit (i : Fin L.count) : ∃ j ∈ S, ¬ Disjoint (L.C i).verts (L.C j).verts := by
    by_contra! bad
    have hi : i ∉ S := by
      intro a
      have emp := (disjoint_self_iff_empty _).mp (bad i a)
      exact (L.C i).nonempty (by simpa [SimpleCycle.verts] using emp)
    have ok : good (insert i S) := by
      intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · contradiction
      · exact bad _ hb'
      · exact (bad _ ha').symm
      · exact pair ha' hb' ne
    have := max _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
    rw [card_insert_of_notMem hi] at this
    omega
  choose j hj using fun i ↦ show ∃ j : S, ¬ Disjoint (L.C i).verts (L.C j).verts by
    obtain ⟨j,hj,h⟩ := hit i
    exact ⟨⟨j,hj⟩,h⟩
  choose loc hl hv using fun i ↦ not_disjoint_iff.mp (hj i)
  by_contra! bad
  apply mass.not_ge
  calc
    _ = ∑ a : S, ∑ i with j i = a, L.mass i := (sum_fiberwise _ j _).symm
    _ ≤ ∑ _a : S, t := by
      refine sum_le_sum fun a _ ↦ le_trans ?_ (bad (L.C a) loc ⟨a,rfl⟩ hl)
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ (L.positive i).le)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2 ▸ hv i⟩
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) ht

private def certifiedCheapSurvivingSubgraphs_aux_safe (Γ : GainMultidigraph V E G)
    (X : Finset V) (F : Finset E) :=
  ∃ C : SimpleCycle Γ, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ e ∈ C.arcs, e ∈ F

omit [Fintype V] [Fintype E] in
private theorem certifiedCheapSurvivingSubgraphs_aux_witness {x : V} {l : List E}
    (h : Follows Γ x l x) (hn : (l.map Γ.gain).sum ≠ 0)
    (X : Finset V) (F : Finset E) (hm : ∀ e ∈ l, e ∈ F ∧ Γ.tail e ∉ X) :
    certifiedCheapSurvivingSubgraphs_aux_safe Γ X F := by
  obtain ⟨C,_,hc,hs⟩ := RationalWalks.extract_correct
    (show RationalWalks.Outside Γ ⊥ l from ⟨⟨x,h⟩,hn⟩)
  refine ⟨C,hc,disjoint_left.mpr ?_,fun e he ↦ (hm _ (hs.subset he)).1⟩
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact (hm e (hs.subset he)).2

private theorem certifiedCheapSurvivingSubgraphs_aux_triple [Fintype G] (L : CycleList Γ)
    (w : E → ℝ) (hw : 0 ≤ w) (b : ℝ) (cheap : ∀ i, ((L.C i).arcs.map w).sum < b)
    (load : ∀ v, L.load v ≤ 1) (loc : Fin L.count → V) (hloc : ∀ i, loc i ∈ (L.C i).verts)
    (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p)
    (no : certifiedCheapSurvivingSubgraphs_aux_no L p)
    (a d c : List E) {v₀ v₁ v₂ v₃ : V}
    (ha : Follows Γ v₀ a v₁) (hd : Follows Γ v₁ d v₂) (hc : Follows Γ v₂ c v₃)
    (nd : ((a ++ d ++ c).map Γ.tail).Nodup)
    (ma : p + k ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc a)
    (md : p + k ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc d)
    (mc : p + k ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc c) :
    ∃ F : Finset E, (∑ j ∈ F, w j) ≤ 3*k*b ∧
      ∀ X : Finset V, X.card < k → X.card * Fintype.card G < k →
        Disjoint (certifiedCheapSurvivingSubgraphs_aux_tails Γ (a ++ d ++ c)) X →
        certifiedCheapSurvivingSubgraphs_aux_safe Γ X ((a ++ d ++ c).toFinset ∪ F) := by
  let A := certifiedCheapSurvivingSubgraphs_aux_tails Γ a
  let B := certifiedCheapSurvivingSubgraphs_aux_tails Γ d
  let C := certifiedCheapSurvivingSubgraphs_aux_tails Γ c
  have dis : Disjoint C A := by
    rw [List.map_append,List.map_append,List.nodup_append] at nd
    exact disjoint_left.mpr fun v hv hv' ↦ nd.2.2 v
      (List.mem_append_left _ (List.mem_toFinset.mp hv')) v (List.mem_toFinset.mp hv) rfl
  obtain ⟨R,wr,ret⟩ := certifiedCheapSurvivingSubgraphs_aux_return L w hw b cheap load
    loc hloc C A dis k hk p no mc ma
  have split (u : V) : ∃ l r, u ∈ B → d = l ++ r ∧ Follows Γ v₁ l u ∧ Follows Γ u r v₂ := by
    by_cases h : u ∈ B
    · obtain ⟨l,r,e,h1,h2,_⟩ := certifiedCheapSurvivingSubgraphs_aux_at hd (List.mem_toFinset.mp h)
      exact ⟨l,r,fun _ ↦ ⟨e,h1,h2⟩⟩
    exact ⟨[],[],fun hu ↦ (h hu).elim⟩
  choose l r seg using split
  let φ := fun u ↦ ((l u).map Γ.gain).sum
  obtain ⟨M,wm,mid⟩ := certifiedCheapSurvivingSubgraphs_aux_middle L w hw b cheap load
    loc hloc B φ k hk ((le_add_of_nonneg_left hp).trans md)
  refine ⟨M ∪ R,(certifiedCheapSurvivingSubgraphs_aux_union _ hw _ _).trans (by linarith),
    fun X hX hX' miss ↦ ?_⟩
  obtain ⟨x₃,x₁,q,h₃,h₁,hq,oq⟩ := ret X hX
  obtain ⟨u,v,z,hu,hv,hz,ne,oz⟩ := mid X hX'
  obtain ⟨_,a',ea,_,fa,_⟩ := certifiedCheapSurvivingSubgraphs_aux_at ha (List.mem_toFinset.mp h₁)
  obtain ⟨c',_,ec,fc,_,_⟩ := certifiedCheapSurvivingSubgraphs_aux_at hc (List.mem_toFinset.mp h₃)
  obtain ⟨eu,fu,_⟩ := seg u hu
  obtain ⟨ev,_,fv⟩ := seg v hv
  let S := (a ++ d ++ c).toFinset ∪ (M ∪ R)
  let ok := fun e ↦ e ∈ S ∧ Γ.tail e ∉ X
  have zero (t : List E) (ft : Follows Γ v₁ t v₂) (ot : ∀ e ∈ t, ok e)
      (bad : ¬ certifiedCheapSurvivingSubgraphs_aux_safe Γ X S) :
      ((a' ++ t ++ c' ++ q).map Γ.gain).sum = 0 := by
    by_contra nh
    refine bad (certifiedCheapSurvivingSubgraphs_aux_witness (x := x₁) ?_ nh X S ?_)
    · exact (follows_append _ _).mpr ⟨_,(follows_append _ _).mpr
        ⟨_,(follows_append _ _).mpr ⟨_,fa,ft⟩,fc⟩,hq⟩
    · intro e he
      have paid (h : e ∈ a ++ d ++ c) : ok e :=
        ⟨mem_union_left _ (List.mem_toFinset.mpr h),
          disjoint_left.mp miss (List.mem_toFinset.mpr (List.mem_map_of_mem h))⟩
      simp only [List.mem_append] at he
      rcases he with ((h|h)|h)|h
      · exact paid (by simp [ea,h])
      · exact ot e h
      · exact paid (by simp [ec,h])
      exact ⟨mem_union_right _ (mem_union_right _ (oq e h).1),(oq e h).2⟩
  have paid (e) (h : e ∈ d) : ok e := by
    have h' : e ∈ a ++ d ++ c := by simp [h]
    exact ⟨mem_union_left _ (List.mem_toFinset.mpr h'),
      disjoint_left.mp miss (List.mem_toFinset.mpr (List.mem_map_of_mem h'))⟩
  by_contra bad
  have z₁ := zero d hd paid bad
  have z₂ := zero (l u ++ z ++ r v) ((follows_append _ _).mpr
    ⟨_,(follows_append _ _).mpr ⟨_,fu,hz⟩,fv⟩) (by
      intro e he
      simp only [List.mem_append] at he
      rcases he with (h|h)|h
      · exact paid _ (by rw [eu]; exact List.mem_append_left _ h)
      · exact ⟨mem_union_right _ (mem_union_left _ (oz e h).1),(oz e h).2⟩
      exact paid _ (by rw [ev]; exact List.mem_append_right _ h)) bad
  rw [ev] at z₁
  simp only [List.map_append,List.sum_append] at z₁ z₂
  apply ne
  unfold φ
  exact add_right_cancel (add_left_cancel (add_right_cancel (add_right_cancel
    (z₂.trans z₁.symm))))

private theorem certifiedCheapSurvivingSubgraphs_aux_groups [Fintype G] (L : CycleList Γ)
    (w : E → ℝ) (hw : 0 ≤ w) (b : ℝ) (cheap : ∀ i, ((L.C i).arcs.map w).sum < b)
    (load : ∀ v, L.load v ≤ 1) (loc : Fin L.count → V) (hloc : ∀ i, loc i ∈ (L.C i).verts)
    (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p)
    (no : certifiedCheapSurvivingSubgraphs_aux_no L p)
    (N : ℕ) (l : List E) {x y : V} (fl : Follows Γ x l y) (nd : (l.map Γ.tail).Nodup)
    (mass : 3 * (N : ℝ) * (p + k + 1) ≤ certifiedCheapSurvivingSubgraphs_aux_wt L loc l) :
    ∃ F : Finset E, (∑ j ∈ F, w j) ≤ N*(3*k*b) ∧
      ∀ X : Finset V, X.card < k → X.card * Fintype.card G < k →
        (X ∩ certifiedCheapSurvivingSubgraphs_aux_tails Γ l).card < N →
        certifiedCheapSurvivingSubgraphs_aux_safe Γ X (l.toFinset ∪ F) := by
  induction N generalizing x l with
  | zero => exact ⟨∅,by simp,fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    have ht : 0 < p + k := by positivity
    have sk : 0 ≤ 3 * (N : ℝ) * (p + k + 1) := by positivity
    rw [Nat.cast_succ] at mass
    obtain ⟨a,l₁,rfl,ma,wa⟩ := certifiedCheapSurvivingSubgraphs_aux_split L loc hloc load
      _ ht l (by linarith)
    have w₁ := certifiedCheapSurvivingSubgraphs_aux_append L loc a l₁
    obtain ⟨d,l₂,rfl,md,wd⟩ := certifiedCheapSurvivingSubgraphs_aux_split L loc hloc load
      _ ht l₁ (by linarith)
    have w₂ := certifiedCheapSurvivingSubgraphs_aux_append L loc d l₂
    obtain ⟨c,r,rfl,mc,wc⟩ := certifiedCheapSurvivingSubgraphs_aux_split L loc hloc load
      _ ht l₂ (by linarith)
    have w₃ := certifiedCheapSurvivingSubgraphs_aux_append L loc c r
    obtain ⟨v₁,ha,fl⟩ := (follows_append _ _).mp fl
    obtain ⟨v₂,hd,fl⟩ := (follows_append _ _).mp fl
    obtain ⟨v₃,hc,fr⟩ := (follows_append _ _).mp fl
    let t := a ++ d ++ c
    rw [← List.append_assoc,← List.append_assoc] at nd ⊢
    rw [List.map_append,List.nodup_append] at nd
    obtain ⟨F,hF,first⟩ := certifiedCheapSurvivingSubgraphs_aux_triple L w hw b cheap load
      loc hloc k hk p hp no a d c ha hd hc nd.1 ma md mc
    obtain ⟨R,hR,rest⟩ := ih r fr nd.2.1 (by linarith)
    refine ⟨F ∪ R,(certifiedCheapSurvivingSubgraphs_aux_union w hw _ _).trans ?_,
      fun X hX hX' num ↦ ?_⟩
    · rw [Nat.cast_succ]; linarith
    let T := certifiedCheapSurvivingSubgraphs_aux_tails Γ t
    let U := certifiedCheapSurvivingSubgraphs_aux_tails Γ r
    have eq : certifiedCheapSurvivingSubgraphs_aux_tails Γ (t ++ r) = T ∪ U := by
      simp only [certifiedCheapSurvivingSubgraphs_aux_tails,T,U,List.map_append,List.toFinset_append]
    change (X ∩ certifiedCheapSurvivingSubgraphs_aux_tails Γ (t ++ r)).card < N+1 at num
    rw [eq] at num
    by_cases miss : Disjoint T X
    · obtain ⟨C,hg,hv,he⟩ := first X hX hX' miss
      refine ⟨C,hg,hv,fun e h ↦ ?_⟩
      rcases mem_union.mp (he e h) with h|h
      · exact mem_union_left _ (List.mem_toFinset.mpr
          (List.mem_append_left _ (List.mem_toFinset.mp h)))
      exact mem_union_right _ (mem_union_left _ h)
    · obtain ⟨v,hv,vx⟩ := not_disjoint_iff.mp miss
      have lt : X ∩ U ⊂ X ∩ (T ∪ U) := by
        refine (ssubset_iff_of_subset (inter_subset_inter (Subset.refl X) subset_union_right)).mpr
          ⟨v,mem_inter.mpr ⟨vx,mem_union_left _ hv⟩,fun h ↦ ?_⟩
        exact nd.2.2 v (List.mem_toFinset.mp hv) v (List.mem_toFinset.mp (mem_inter.mp h).2) rfl
      obtain ⟨C,hg,hv,he⟩ := rest X hX hX' ((card_lt_card lt).trans_le (Nat.le_of_lt_succ num))
      refine ⟨C,hg,hv,fun e h ↦ ?_⟩
      rcases mem_union.mp (he e h) with h|h
      · exact mem_union_left _ (List.mem_toFinset.mpr
          (List.mem_append_right _ (List.mem_toFinset.mp h)))
      exact mem_union_right _ (mem_union_right _ h)

private theorem certifiedCheapSurvivingSubgraphs_aux_threshold (g cdl j : ℕ) :
    P g cdl (j+2) = 1 + 3*(j+1)*(cdl+1)*(P g cdl (j+1)+2*cTol g cdl+1) := by
  simp [P]

omit [Fintype V] [Fintype E] in
private theorem certifiedCheapSurvivingSubgraphs_aux_load (L S : CycleList Γ)
    (h : S.Sublist L) (v : V) : S.load v ≤ L.load v := by
  obtain ⟨f,hf⟩ := h
  let I := univ.filter fun i ↦ v ∈ (S.C i).verts
  calc
    _ ≤ ∑ i ∈ I, L.mass (f i) := sum_le_sum fun i _ ↦ (hf i).2
    _ = ∑ i ∈ I.image f, L.mass i := (sum_image f.injective.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ (L.positive i).le)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(hf j).1 ▸ (mem_filter.mp hj).2⟩

end

/-- Lemma M.7 (Certified cheap surviving subgraphs). For 1 ≤ s ≤ cdl + 1 a
list of mass at least Pₛ and load at most one, with each cycle cheaper than a₀,
contains s disjoint cycles or certifies a subgraph of weight at most F₀a₀ with
a nonzero-label cycle surviving any cdl vertex deletions. -/
theorem certifiedCheapSurvivingSubgraphs {V E G : Type} [Fintype V] [Fintype E]
    [AddCommGroup G] [Fintype G] (Γ : GainMultidigraph V E G) (hΓ : Γ.Loopless)
    (g cdl : ℕ) (hg : 2 ≤ g) (hG : Fintype.card G ≤ g) (hdl : 1 ≤ cdl)
    (w : E → ℝ) (hw : 0 ≤ w) (a₀ : ℝ) (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ cdl + 1)
    (L : CycleList Γ) (hcheap : ∀ i, ((L.C i).arcs.map w).sum < a₀)
    (hmass : (P g cdl s : ℝ) ≤ ∑ i, L.mass i) (hload : ∀ v, L.load v ≤ 1) :
    L.ContainsDisjoint s ∨ SurvivingSubgraph Γ w a₀ g cdl := by
  induction s using Nat.strong_induction_on generalizing L with
  | ind s ih =>
    obtain _|j := s
    · omega
    by_cases base : j = 0
    · subst j
      have h : (univ : Finset (Fin L.count)).Nonempty := by
        by_contra! h
        rw [h,sum_empty] at hmass
        norm_num [P] at hmass
      obtain ⟨i,_⟩ := h
      exact .inl ⟨⟨fun _ ↦ i,fun _ _ _ ↦ Fin.ext (by omega)⟩,
        fun _ _ ne ↦ (ne (Fin.ext (by omega))).elim⟩
    have step (S : CycleList Γ) (sub : S.Sublist L)
        (hm : (P g cdl j : ℝ) ≤ ∑ i, S.mass i) :
        S.ContainsDisjoint j ∨ SurvivingSubgraph Γ w a₀ g cdl := by
      apply ih j (by omega) (by omega) (by omega) S _ hm
        (fun v ↦ (certifiedCheapSurvivingSubgraphs_aux_load L S sub v).trans (hload v))
      obtain ⟨f,hf⟩ := sub
      exact fun i ↦ by rw [(hf i).1]; exact hcheap _
    rcases noTwoHeavySublists Γ hΓ g cdl hg hG hdl w hw a₀ (j+1) (by omega) hs'
      L hcheap hmass hload step with done|no
    · exact done
    by_cases pack : L.ContainsDisjoint (j+1)
    · exact .inl pack
    right
    let k := cTol g cdl
    let p := (P g cdl j : ℝ)
    have hk : 1 ≤ k := Nat.succ_pos _
    have hp : 0 ≤ p := Nat.cast_nonneg _
    let t := 3 * ((cdl : ℝ)+1) * (p+k+1)
    have ht : 0 ≤ t := by unfold t; positivity
    have big : (((j+1-1 : ℕ) : ℝ))*t < ∑ i, L.mass i := by
      apply lt_of_lt_of_le _ hmass
      have h : P g cdl (j+1) = 1+3*j*(cdl+1)*(P g cdl j+2*k+1) := by
        obtain _|a := j
        · contradiction
        exact certifiedCheapSurvivingSubgraphs_aux_threshold _ _ _
      rw [h,Nat.add_sub_cancel]
      push_cast
      unfold t p
      linarith [show 0 ≤ (j:ℝ)*cdl*k by positivity, show 0 ≤ (j:ℝ)*k by positivity]
    obtain ⟨Q,loc,⟨i,rfl⟩,hloc,large⟩ :=
      certifiedCheapSurvivingSubgraphs_aux_heavy L _ hs pack t ht big
    obtain ⟨F,hF,ok⟩ := certifiedCheapSurvivingSubgraphs_aux_groups L w hw a₀ hcheap hload
      loc hloc k hk p hp no (cdl+1) _ (L.C i).follows (L.C i).nodupVerts
      (by simpa only [t,Nat.cast_add,Nat.cast_one] using large.le)
    refine ⟨(L.C i).arcs.toFinset ∪ F,?_,fun X hX ↦ ok X ?_ ?_ ?_⟩
    · apply (certifiedCheapSurvivingSubgraphs_aux_union w hw _ _).trans
      have q := (certifiedCheapSurvivingSubgraphs_aux_list w hw _).trans_lt (hcheap i)
      unfold F₀
      change _ ≤ ((1 + 3*k*(cdl+1) : ℕ) : ℝ) * a₀
      push_cast at hF ⊢
      linarith
    · exact Nat.lt_succ_of_le (hX.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < g)))
    · rw [Nat.mul_comm]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul hG hX)
    · exact Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hX)

end GroupOptimization.DeltaModularIP
end
