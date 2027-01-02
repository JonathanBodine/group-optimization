import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.AnchoredFenceFromDenseContactsHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.RoundingHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

/-! ## K.8. Mate orbits of strong components -/

omit [Fintype V] [Fintype E] in
lemma mateOrbits_aux_symm {x y : State V} (h : Communicate Ψ x y) :
    Communicate Ψ y x := ⟨h.2,h.1⟩

omit [Fintype V] [Fintype E] in
private lemma mateOrbits_aux_trans {x y z : State V}
    (h : Communicate Ψ x y) (g : Communicate Ψ y z) : Communicate Ψ x z :=
  ⟨linkingMarks_aux_trans (Ψ := Ψ) (x := x) (y := y) (z := z) h.1 g.1,
    linkingMarks_aux_trans (Ψ := Ψ) (x := z) (y := y) (z := x) g.2 h.2⟩

lemma mateOrbits_aux_class {U : Set (State V)} (h : StrongComponent Ψ U)
    {x : State V} (hx : x ∈ U) (y : State V) : y ∈ U ↔ Communicate Ψ x y := by
  obtain ⟨z,_,rfl⟩ := h
  exact ⟨fun a ↦ mateOrbits_aux_trans (mateOrbits_aux_symm hx) a,
    fun a ↦ mateOrbits_aux_trans hx a⟩

omit [Fintype V] [Fintype E] in
lemma mateOrbits_aux_subset {U : Set (State V)} (h : StrongComponent Ψ U) :
    U ⊆ Ψ.states := by
  obtain ⟨x,_,rfl⟩ := h
  intro y hy
  obtain ⟨W,hw,_,rfl⟩ := (show Communicate Ψ x y from hy).1
  exact hw.1 (Set.mem_range_self _)

lemma mateOrbits_aux_between {U : Set (State V)} (h : StrongComponent Ψ U)
    (L : DirectedPaths.DirWalk (linkingMarks_aux_graph Ψ)) (hs : ∀ z ∈ L.verts, z ∈ Ψ.states)
    (hx : L.start ∈ U) (hy : L.finish ∈ U) : ∀ z ∈ L.verts, z ∈ U := by
  intro z hz
  obtain ⟨a,b,he⟩ := List.append_of_mem hz
  have sub : a ++ [z] <+: L.verts := ⟨b,by simp [he]⟩
  have suf : z :: b <:+ L.verts := ⟨a,he.symm⟩
  let P : DirectedPaths.DirWalk (linkingMarks_aux_graph Ψ) :=
    ⟨a ++ [z],by simp,L.chain.prefix sub⟩
  let Q : DirectedPaths.DirWalk (linkingMarks_aux_graph Ψ) :=
    ⟨z::b,by simp,L.chain.suffix suf⟩
  have p : P.start = L.start := by
    simp [P,DirectedPaths.DirWalk.start,he, List.head_append]
  have q : Q.finish = L.finish := by
    simp [Q,DirectedPaths.DirWalk.finish,he]
  obtain ⟨W,hw,fw,lw,_⟩ := linkingMarks_aux_walk P (fun w hw ↦ hs _ (sub.subset hw))
  obtain ⟨T,ht,ft,lt,_⟩ := linkingMarks_aux_walk Q (fun w hw ↦ hs _ (suf.subset hw))
  have h1 : linkingMarks_aux_reach Ψ L.start z :=
    ⟨W,hw,fw.trans p,lw.trans (by simp [P,DirectedPaths.DirWalk.finish])⟩
  have h2 : linkingMarks_aux_reach Ψ z L.finish := ⟨T,ht,ft,lt.trans q⟩
  have h3 : linkingMarks_aux_reach Ψ L.finish L.start := ((mateOrbits_aux_class h hx _).mp hy).2
  exact (mateOrbits_aux_class h hx _).mpr ⟨h1, linkingMarks_aux_trans h2 h3⟩

lemma mateOrbits_aux_path {U : Set (State V)} (h : StrongComponent Ψ U)
    {x y : State V} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ P : Path Ψ, P.states ⊆ U ∧ P.first = x ∧ P.last = y := by
  obtain ⟨L,hl,hr,hs⟩ := linkingMarks_aux_list
    (show linkingMarks_aux_reach Ψ x y from ((mateOrbits_aux_class h hx _).mp hy).1)
  have sub := mateOrbits_aux_between h L hs (hl ▸ hx) (hr ▸ hy)
  obtain ⟨P,hp,hq,ha⟩ := DirectedPaths.walkAvoiding_simple
    (D := linkingMarks_aux_graph Ψ) (s := x) (t := y) (X := Uᶜ.toFinset)
    ⟨L,hl,hr,fun w hw a ↦ (Set.mem_toFinset.mp a) (sub _ hw)⟩
  have inside (w) (hw : w ∈ P.verts) : w ∈ U :=
    Classical.byContradiction fun hn ↦ ha w hw (Set.mem_toFinset.mpr hn)
  obtain ⟨T,ht,hu,hv⟩ := linkingMarks_aux_path P (fun w hw ↦ mateOrbits_aux_subset h (inside w hw))
  exact ⟨T, fun w hw ↦ inside w ((hv w).mp hw), ht.trans hp,hu.trans hq⟩

omit [Fintype V] [Fintype E] in
lemma mateOrbits_aux_refl (H : SignedGraph V E) (x : State V) :
    Communicate (cover H) x x := by
  have h : linkingMarks_aux_reach (cover H) x x :=
    ⟨⟨0,fun _ ↦ x,Fin.elim0⟩,⟨Set.subset_univ _,fun i ↦ Fin.elim0 i⟩,rfl,rfl⟩
  exact ⟨h,h⟩

omit [Fintype V] [Fintype E] in
lemma mateOrbits_aux_root (H : SignedGraph V E) (x : State V) :
    StrongComponent (cover H) {z | Communicate (cover H) x z} :=
  ⟨x,mateOrbits_aux_refl H x,rfl⟩

omit [Fintype E] [Fintype V] in
private lemma mateOrbits_aux_flip {x y} (h : linkingMarks_aux_reach (cover H) x y) :
    linkingMarks_aux_reach (cover H) (mate y) (mate x) := by
  obtain ⟨W,hw,rfl,rfl⟩ := h
  let T : Walk (State V) E :=
    ⟨W.length,fun i ↦ mate (W.vertex i.rev),fun i ↦ W.edge i.rev⟩
  refine ⟨T,⟨Set.subset_univ _,?_⟩,?_,?_⟩
  · intro j
    simp only [T,Fin.rev_castSucc,Fin.rev_succ]
    exact simultaneousRepresentatives_aux_flip (H := H) (hw.2 j.rev)
  · simp [T,Walk.first,Walk.last]
  · simp [T,Walk.first,Walk.last]

omit [Fintype E] in
lemma mateOrbits_aux_mcomm {x y} (h : Communicate (cover H) x y) :
    Communicate (cover H) (mate x) (mate y) :=
  ⟨mateOrbits_aux_flip (x := y) (y := x) (H := H) h.2,
    mateOrbits_aux_flip (x := x) (y := y) (H := H) h.1⟩

omit [Fintype V] in
lemma mateOrbits_aux_mates (U : Set (State V)) : mates (mates U) = U := by
  simp [mates,Set.image_image,signsAlongTheDoubleCover_aux_mate]

omit [Fintype E] in
lemma mateOrbits_aux_comp {U : Set (State V)} (h : StrongComponent (cover H) U) :
    StrongComponent (cover H) (mates U) := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨mate x,⟨_,hx,rfl⟩,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact mateOrbits_aux_mcomm hz
  · intro he
    have a := mateOrbits_aux_mcomm (show Communicate (cover H) (mate x) y from he)
    rw [signsAlongTheDoubleCover_aux_mate] at a
    exact ⟨mate y,a,signsAlongTheDoubleCover_aux_mate y⟩

lemma mateOrbits_aux_eq {U W : Set (State V)} (h : StrongComponent Ψ U)
    (k : StrongComponent Ψ W) {x} (a : x ∈ U) (b : x ∈ W) : U = W := by
  ext y
  exact (mateOrbits_aux_class h a y).trans (mateOrbits_aux_class k b y).symm

omit [Fintype E] in
lemma mateOrbits_aux_mem {O : Set (Set (State V))} :
    O ∈ orbits H ∅ ↔ ∃ U, StrongComponent (cover H) U ∧ orbit U = O := by
  have eq : delete H ∅ = cover H := by simp [delete,cover]
  unfold orbits
  rw [Set.mem_toFinset,eq]
  rfl

lemma mateOrbits_aux_one {O : Set (Set (State V))} (h : O ∈ orbits H ∅)
    {U} (hu : U ∈ O) : StrongComponent (cover H) U ∧ O = orbit U := by
  obtain ⟨W,hw,rfl⟩ := mateOrbits_aux_mem.mp h
  rcases (show U = W ∨ U = mates W from hu) with rfl | rfl
  · exact ⟨hw,rfl⟩
  · exact ⟨mateOrbits_aux_comp hw,by simp [orbit,mateOrbits_aux_mates,Set.pair_comm]⟩

lemma mateOrbits_aux_all {O : Set (Set (State V))} (h : O ∈ orbits H ∅)
    (x : State V) (hx : x.1 ∈ orbitVertices O) : x ∈ ⋃₀ O := by
  obtain ⟨y,hy,he⟩ := hx
  rcases mateOrbits_aux_pair he.symm with rfl | rfl
  · exact hy
  obtain ⟨U,hu,hy⟩ := Set.mem_sUnion.mp hy
  rw [(mateOrbits_aux_one h hu).2]
  exact Set.mem_sUnion.mpr ⟨mates U,Or.inr rfl,⟨y,hy,rfl⟩⟩

lemma mateOrbits_aux_dis {O O' : Set (Set (State V))} (h : O ∈ orbits H ∅)
    (h' : O' ∈ orbits H ∅) (ne : O ≠ O') :
    Disjoint (orbitVertices O) (orbitVertices O') := by
  apply Set.disjoint_left.mpr
  intro v a b
  obtain ⟨U,hu,hx⟩ := Set.mem_sUnion.mp (mateOrbits_aux_all h (v,1) a)
  obtain ⟨W,hw,hy⟩ := Set.mem_sUnion.mp (mateOrbits_aux_all h' (v,1) b)
  obtain ⟨u,e⟩ := mateOrbits_aux_one h hu
  obtain ⟨w,f⟩ := mateOrbits_aux_one h' hw
  exact ne (by rw [e,f,mateOrbits_aux_eq u w hx hy])

lemma mateOrbits_aux_cycle (C : DirectedCycle H) :
    ∃ U, StrongComponent (cover H) U ∧ C.states ⊆ U := by
  let v := fun i : Fin (C.length+1) ↦ C.state ⟨i.val % C.length, Nat.mod_lt _ C.positive⟩
  let L : DirectedPaths.DirWalk (linkingMarks_aux_graph (cover H)) :=
    ⟨List.ofFn v,by simp,by
      apply List.isChain_ofFn.mpr
      intro i hi
      let j : Fin C.length := ⟨i,by omega⟩
      have e : v j.castSucc = C.state j := by simp [v,Nat.mod_eq_of_lt j.isLt]
      exact ⟨C.edge j,show H.CoverArc _ (v j.castSucc) (v j.succ) by
        rw [e]; exact C.follows j⟩⟩
  have cl : L.finish = L.start := by
    rw [show L.finish = v (Fin.last _) from List.getLast_ofFn L.nonempty,
      show L.start = v 0 from List.head_ofFn L.nonempty]
    simp [v]
  have h := mateOrbits_aux_root H L.start
  refine ⟨_,h,?_⟩
  rintro _ ⟨j,rfl⟩
  apply mateOrbits_aux_between h L (fun _ _ ↦ Set.mem_univ _) (mateOrbits_aux_refl _ _)
    (by rw [cl]; exact mateOrbits_aux_refl _ _)
  exact List.mem_ofFn.mpr ⟨j.castSucc,by simp [v,Nat.mod_eq_of_lt j.isLt]⟩

omit [Fintype V] [Fintype E] in
lemma mateOrbits_aux_edges {U : Set (State V)} {O : Set (Set (State V))}
    (hu : U ∈ O) (C : DirectedCycle H) (hc : C.states ⊆ U) :
    Set.range C.edge ⊆ orbitEdges H O := by
  rintro _ ⟨i,rfl⟩
  exact ⟨U,hu,_,hc (Set.mem_range_self i),_,hc (Set.mem_range_self _),C.follows i⟩

omit [Fintype V] [Fintype E] in
lemma mateOrbits_aux_ends {O : Set (Set (State V))} {e} (he : e ∈ orbitEdges H O) :
    H.left e ∈ orbitVertices O ∧ H.right e ∈ orbitVertices O := by
  obtain ⟨U,hu,x,hx,y,hy,a⟩ := he
  have l : x.1 ∈ orbitVertices O := ⟨x,Set.mem_sUnion.mpr ⟨U,hu,hx⟩,rfl⟩
  have r : y.1 ∈ orbitVertices O := ⟨y,Set.mem_sUnion.mpr ⟨U,hu,hy⟩,rfl⟩
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨l,r⟩
  · exact ⟨r,l⟩

omit [Fintype V] [Fintype E] in
lemma pairedOrbits_aux_vals (hH : Loopless H) (e : E) (v : V) :
    Flow.Values (rounding_aux_dart hH) e v = H.incidence v e := by
  rcases Int.units_eq_one_or (H.ε e) with h | h <;>
    rcases Int.units_eq_one_or (H.ε' e) with h' | h' <;>
    norm_num [Flow.Values, rounding_aux_dart, Flow.Dart.val, Flow.atom, Flow.sgn,
      rounding_aux_code, mate, incidence, h, h'] <;> split_ifs <;> ring

omit [Fintype E] [Fintype G] [Fintype V] in
lemma mateOrbits_aux_gain (hH : Loopless H) (γ : E → G)
    (C : GainGraphs.SimpleCycle (Flow.gainLift (rounding_aux_dart hH) γ)) :
    C.gain ∈ 𝓗 H γ Set.univ := by
  let D := Flow.gainLift (rounding_aux_dart hH) γ
  let L := C.arcs
  have pos : 0 < L.length := List.length_pos_iff.mpr C.nonempty
  let v := fun i : Fin L.length ↦ rounding_aux_code.symm (D.tail (L.get i))
  have inj : Function.Injective v := by
    intro i j h
    have e := rounding_aux_code.symm.injective h
    exact List.nodup_iff_injective_get.mp (List.Nodup.of_map _ C.nodupVerts)
      (List.inj_on_of_nodup_map C.nodupVerts (List.get_mem _ _) (List.get_mem _ _) e)
  have a (i : Fin L.length) : D.head (L.get i) = D.tail (L.get (SignedGraph.next i)) := by
    have spec := WalkIndices.endpoints C.follows
    by_cases lt : i.val + 1 < L.length
    · exact (spec i).2.1 _ (Nat.mod_eq_of_lt lt).symm
    have eq : i.val + 1 = L.length := by omega
    exact ((spec i).2.2 eq).trans (C.closed.trans
      ((spec (SignedGraph.next i)).1 (by simp [SignedGraph.next,eq,L])).symm)
  let f := fun i : Fin L.length ↦ (L.get i).1
  have step (i) : H.CoverArc (f i) (v i) (v (SignedGraph.next i)) := by
    unfold v
    rw [← a]
    exact (rounding_aux_goes hH _ _ _).mp (Flow.Equality.reading _ γ (L.get i))
  apply AddSubgroup.subset_closure
  refine ⟨⟨L.length,pos,⟨v,inj⟩,f,step⟩,Set.subset_univ _,?_⟩
  change (∑ i, D.gain (L.get i)) = (L.map D.gain).sum
  rw [← List.sum_ofFn]
  exact congrArg List.sum ((List.map_ofFn (f := L.get) (g := D.gain)).symm.trans
    (congrArg (List.map D.gain) (List.ofFn_get L)))

omit [Fintype G] in
lemma mateOrbits_aux_word (hH : Loopless H) (γ : E → G) (F : Finset E)
    (hw : H.Word F) : (∑ e ∈ F, γ e) ∈ 𝓗 H γ Set.univ := by
  have hr : Flow.Equality.Realized (rounding_aux_dart hH) γ Finset.univ (∑ e ∈ F, γ e) := by
    refine ⟨F,?_,rfl,fun _ _ ↦ ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩
    ext v
    simpa only [Finset.sum_apply,pairedOrbits_aux_vals,Pi.zero_apply] using hw.2 v
  have le : Flow.Equality.gains (rounding_aux_dart hH) γ Finset.univ ≤ 𝓗 H γ Set.univ := by
    rw [Flow.Equality.gains, AddSubgroup.closure_le]
    rintro _ ⟨C,_,rfl⟩
    exact mateOrbits_aux_gain hH γ C
  exact le hr.gain_mem

private lemma mateOrbits_aux_support (hH : Loopless H) {F : Finset E} (hw : H.Word F)
    {e : E} (he : e ∈ F) : ∃ O ∈ orbits H ∅, e ∈ orbitEdges H O := by
  by_contra! hn
  let γ : E → ZMod 2 := fun a ↦ if a = e then 1 else 0
  have le : 𝓗 H γ Set.univ ≤ ⊥ := by
    rw [𝓗,AddSubgroup.closure_le]
    rintro _ ⟨C,_,rfl⟩
    obtain ⟨U,hu,sub⟩ := mateOrbits_aux_cycle C
    have ho : orbit U ∈ orbits H ∅ := mateOrbits_aux_mem.mpr ⟨U,hu,rfl⟩
    apply AddSubgroup.mem_bot.mpr
    apply Finset.sum_eq_zero
    intro i _
    have h := mateOrbits_aux_edges (O := orbit U) (Or.inl rfl) C sub (Set.mem_range_self i)
    exact ite_eq_right (fun eq : C.edge i = e ↦ hn _ ho (eq ▸ h))
  have eq := AddSubgroup.mem_bot.mp (le (mateOrbits_aux_word hH γ F hw))
  simp [γ,he] at eq

omit [Fintype V] [Fintype E] [Fintype G] in
private lemma mateOrbits_aux_labels (H : SignedGraph V E) (γ : E → G) (D : Set E) (g : G) :
    g ∈ 𝓢 H γ D ↔ ∃ F : Finset E, (F : Set E) ⊆ D ∧
      (∀ v, ∑ e ∈ F, H.incidence v e = 0) ∧ ∑ e ∈ F, γ e = g := by
  constructor
  · rintro (rfl | ⟨F,hf,hw,rfl⟩)
    · exact ⟨∅,by simp⟩
    · exact ⟨F,hf,hw.2,rfl⟩
  · rintro ⟨F,hf,hw,rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hn
    · exact Or.inl (by simp)
    · exact Or.inr ⟨F,hf,⟨hn,hw⟩,rfl⟩

private lemma mateOrbits_aux_separate {D : Set E} {B : Set (Set (State V)) → Finset E}
    (hB : ∀ O ∈ orbits H ∅, (B O : Set E) ⊆ orbitEdges H O ∩ D) :
    (orbits H ∅ : Set (Set (Set (State V)))).PairwiseDisjoint B := by
  intro O ho U hu ne
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Set.disjoint_left.mp (mateOrbits_aux_dis ho hu ne)
    (mateOrbits_aux_ends (hB O ho he).1).1 (mateOrbits_aux_ends (hB U hu hf).1).1

open scoped Pointwise in
omit [Fintype G] in
lemma mateOrbits_aux_words (hH : Loopless H) (γ : E → G) (D : Set E) :
    𝓢 H γ D = ∑ O ∈ orbits H ∅, 𝓢 H γ (orbitEdges H O ∩ D) := by
  ext g
  rw [mateOrbits_aux_labels, Set.mem_finsetSum]
  constructor
  · rintro ⟨F,sub,bal,rfl⟩
    let B := fun O ↦ F.filter fun e ↦ e ∈ orbitEdges H O
    have hb (O) (_ : O ∈ orbits H ∅) : (B O : Set E) ⊆ orbitEdges H O ∩ D :=
      fun _ h ↦ ⟨(Finset.mem_filter.mp h).2,sub (Finset.mem_filter.mp h).1⟩
    have eq : (orbits H ∅).biUnion B = F := by
      ext e
      simp only [Finset.mem_biUnion,B,Finset.mem_filter]
      constructor
      · exact fun ⟨_,_,h,_⟩ ↦ h
      intro he
      obtain ⟨O,ho,a⟩ := mateOrbits_aux_support hH (F := F) ⟨⟨e,he⟩,bal⟩ he
      exact ⟨O,ho,he,a⟩
    refine ⟨fun O ↦ ∑ e ∈ B O, γ e,?_,?_⟩
    · intro O ho
      apply (mateOrbits_aux_labels _ _ _ _).mpr
      refine ⟨B O,hb O ho,fun v ↦ ?_,rfl⟩
      by_cases hv : v ∈ orbitVertices O
      · rw [← bal v]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e he hn
        obtain ⟨U,hu,a⟩ := mateOrbits_aux_support hH (F := F) ⟨⟨e,he⟩,bal⟩ he
        have ne : O ≠ U := by
          rintro rfl
          exact hn (Finset.mem_filter.mpr ⟨he,a⟩)
        have av := Set.disjoint_left.mp (mateOrbits_aux_dis ho hu ne) hv
        obtain ⟨l,r⟩ := mateOrbits_aux_ends a
        simp [incidence,show v ≠ H.left e from fun e ↦ av (e ▸ l),
          show v ≠ H.right e from fun e ↦ av (e ▸ r)]
      · apply Finset.sum_eq_zero
        intro e he
        obtain ⟨l,r⟩ := mateOrbits_aux_ends (hb O ho he).1
        simp [incidence,show v ≠ H.left e from fun e ↦ hv (e ▸ l),
          show v ≠ H.right e from fun e ↦ hv (e ▸ r)]
    · rw [← Finset.sum_biUnion (mateOrbits_aux_separate hb),eq]
  · rintro ⟨f,hf,rfl⟩
    choose! B sub bal val using fun O (ho : O ∈ orbits H ∅) ↦
      (mateOrbits_aux_labels _ _ _ _).mp (hf ho)
    have hd := mateOrbits_aux_separate sub
    refine ⟨(orbits H ∅).biUnion B,?_,fun v ↦ ?_,?_⟩
    · intro e he
      obtain ⟨O,ho,a⟩ := Finset.mem_biUnion.mp he
      exact (sub O ho a).2
    · rw [Finset.sum_biUnion hd]
      exact Finset.sum_eq_zero fun O ho ↦ bal O ho v
    · rw [Finset.sum_biUnion hd]
      exact Finset.sum_congr rfl val

open scoped Pointwise in
omit [Fintype G] in
lemma mateOrbits_aux_groups (H : SignedGraph V E) (γ : E → G) (D : Set E) :
    (𝓗 H γ D : Set G) =
      ∑ O ∈ orbits H ∅, (𝓗 H γ (orbitEdges H O ∩ D) : Set G) := by
  let A := orbits H ∅
  let K := fun O ↦ 𝓗 H γ (orbitEdges H O ∩ D)
  let R := ∑ O ∈ A, (K O : Set G)
  have zero : (0 : G) ∈ R :=
    (Set.mem_finsetSum _ _ _).mpr ⟨fun _ ↦ 0,fun {i} _ ↦ (K i).zero_mem,by simp⟩
  let L : AddSubgroup G := {
    carrier := R
    zero_mem' := zero
    add_mem' := by
      intro x y hx hy
      obtain ⟨a,ha,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
      obtain ⟨b,hb,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hy
      exact (Set.mem_finsetSum _ _ _).mpr ⟨fun i ↦ a i + b i,
        fun {i} hi ↦ (K i).add_mem (ha hi) (hb hi), Finset.sum_add_distrib⟩
    neg_mem' := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
      exact (Set.mem_finsetSum _ _ _).mpr ⟨fun i ↦ -a i,
        fun {i} hi ↦ (K i).neg_mem (ha hi), Finset.sum_neg_distrib a⟩ }
  apply Set.Subset.antisymm
  · change 𝓗 H γ D ≤ L
    rw [𝓗,AddSubgroup.closure_le]
    rintro _ ⟨C,hc,rfl⟩
    obtain ⟨U,hu,h⟩ := mateOrbits_aux_cycle C
    have ho : orbit U ∈ A := mateOrbits_aux_mem.mpr ⟨U,hu,rfl⟩
    have mem : C.label γ ∈ K (orbit U) := AddSubgroup.subset_closure
      ⟨C,Set.subset_inter (mateOrbits_aux_edges (Or.inl rfl) C h) hc,rfl⟩
    change C.label γ ∈ R
    refine (Set.mem_finsetSum _ _ _).mpr ⟨fun i ↦ if i = orbit U then C.label γ else 0,?_,
      by simp [ho]⟩
    intro i _
    dsimp only
    split
    · subst i; exact mem
    · exact (K i).zero_mem
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hg
    apply AddSubgroup.sum_mem
    intro O ho
    have le : K O ≤ 𝓗 H γ D := AddSubgroup.closure_mono fun _ ⟨C,h,e⟩ ↦
      ⟨C,fun _ x ↦ (h x).2,e⟩
    exact le (hf ho)

end
end GroupOptimization.DeltaModularIP.Words
end
