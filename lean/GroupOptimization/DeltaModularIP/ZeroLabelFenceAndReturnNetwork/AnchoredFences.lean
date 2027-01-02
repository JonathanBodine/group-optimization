import GroupOptimization.DeltaModularIP.DirectedGridAndRootedWalls
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.AnchoredFencesHelpers
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ZeroLabelFenceFromRootedWall

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private theorem anchoredFences_aux_shrink {B : Set V} (h : Reaches H Y x y) (sub : B ⊆ Y) :
    Reaches H B x y := by
  obtain ⟨M,rfl,rfl,h⟩ := h
  exact ⟨M,rfl,rfl,fun z hz h' ↦ h z hz (sub h')⟩

private theorem anchoredFences_aux_comm (a : Communicate H Y x y) (b : Communicate H Y y z) :
    Communicate H Y x z :=
  ⟨zeroLabelFenceFromRootedWall_aux_join a.1 b.1,zeroLabelFenceFromRootedWall_aux_join b.2 a.2⟩

private theorem anchoredFences_aux_pass (L : Walk (cover H)) (h : Survives L Y)
    (hz : z ∈ L.verts) : Reaches H Y L.start z ∧ Reaches H Y z L.finish :=
  zeroLabelFenceFromRootedWall_aux_slice L.follows h hz

omit [Fintype G] in
private theorem anchoredFences_aux_mem {γ : E → G} {l : ℕ} (gen : Generating H γ l Ω)
    {X : Finset V} (size : X.card ≤ l) (h : WithComponent H Ω X x) : x ∈ Ω X := by
  obtain ⟨v,hv,e⟩ := (gen X size).1
  exact (e _).mpr ⟨(h v hv).2,(h v hv).1⟩

private def anchoredFences_aux_digraph (Ξ : OneState H) :
    GainMultidigraph (State V) Ξ.arcs Unit where
  tail a := (cover H).tail a.val
  head a := (cover H).head a.val
  gain _ := ()

private theorem anchoredFences_aux_project {x y : State V} {l : List Ξ.arcs}
    (h : Follows (anchoredFences_aux_digraph Ξ) x l y) :
    Follows (cover H) x (l.map Subtype.val) y := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih => exact ⟨h.1,ih h.2⟩

private def anchoredFences_aux_path (P : ArcPath (anchoredFences_aux_digraph Ξ)) : ArcPath (cover H) where
  start := P.start
  finish := P.finish
  arcs := P.arcs.map Subtype.val
  follows := anchoredFences_aux_project P.follows
  simple := by
    have := P.simple
    simpa [Walk.verts,List.map_map,Function.comp_def,anchoredFences_aux_digraph] using this

private theorem anchoredFences_aux_sites (P : ArcPath (anchoredFences_aux_digraph Ξ)) :
    ∀ u, u ∈ sites (anchoredFences_aux_path P) ↔ u ∈ P.toWalk.verts := by
  simp [sites,anchoredFences_aux_path,Walk.verts,List.map_map,Function.comp_def,anchoredFences_aux_digraph]

private theorem anchoredFences_aux_sheet (P : ArcPath (anchoredFences_aux_digraph Ξ)) (h : P.arcs ≠ []) :
    InSheet Ξ (anchoredFences_aux_path P) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp ((anchoredFences_aux_sites P x).mp hx) with rfl|h'
    · have hf := P.follows
      cases e : P.arcs with
      | nil => exact (h e).elim
      | cons a l =>
        rw [e,Follows] at hf
        rw [← hf.1]
        exact (Ξ.ends _ a.property).1
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h'
      exact (Ξ.ends _ a.property).2
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact b.property

private theorem anchoredFences_aux_lift (full : ∀ a, (cover H).tail a ∈ Ξ.states →
    (cover H).head a ∈ Ξ.states → a ∈ Ξ.arcs)
    (M : Walk (cover H)) (h : {u | u ∈ M.verts} ⊆ Ξ.states) :
    ∃ P : Walk (anchoredFences_aux_digraph Ξ), P.start = M.start ∧ P.finish = M.finish ∧
      P.verts = M.verts := by
  rcases M with ⟨s,t,l,hl⟩
  change ∀ ⦃x⦄, x ∈ s :: l.map (cover H).head → x ∈ Ξ.states at h
  change ∃ P : Walk (anchoredFences_aux_digraph Ξ), P.start = s ∧ P.finish = t ∧
    P.verts = s :: l.map (cover H).head
  induction l generalizing s with
  | nil => exact ⟨⟨s,t,[],hl⟩,rfl,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨P,hp,hq,hv⟩ := ih _ hl.2 (fun _ hz ↦ h (List.mem_cons_of_mem _ hz))
    have ha := full a (by rw [hl.1]; exact h List.mem_cons_self)
      (h (List.mem_cons_of_mem _ List.mem_cons_self))
    have f := P.follows
    rw [hp,hq] at f
    refine ⟨⟨s,t,⟨a,ha⟩ :: P.arcs,⟨hl.1,f⟩⟩,rfl,rfl,?_⟩
    simp only [Walk.verts,hp] at hv
    exact congrArg (List.cons s) hv

private theorem anchoredFences_aux_recover (M : Walk (anchoredFences_aux_digraph Ξ)) {X : Finset V}
    (avoid : ∀ z ∈ M.verts, z.1 ∉ X) : Reaches H X M.start M.finish := by
  refine ⟨⟨_,_,_,anchoredFences_aux_project M.follows⟩,rfl,rfl,?_⟩
  simpa [Survives,Walk.verts,List.map_map,Function.comp_def,anchoredFences_aux_digraph] using avoid

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

open SignedCycles (WallSubdivision WallEdges WallEnd WallArc)

private def anchoredFences_aux_nail (u : Cell (2*Q) Q) (b : Bool) : WallEnd Q := (u.2,u.1,b)

private theorem anchoredFences_aux_wall (hQ : 2 ≤ Q) (D : WallSubdivision (anchoredFences_aux_digraph Ξ) Q) :
    ∃ W : Wall Ξ Q, ∀ j, W.states {u | u.2 = j} ⊆ D.ring j := by
  have qpos : 0 < 2*Q := by omega
  have vert (u : Cell (2*Q) Q) :
      ∃ e : WallEdges Q, e.val.1 = anchoredFences_aux_nail u true ∧ e.val.2.1 = u.2 := by
    exact ⟨⟨(anchoredFences_aux_nail u true,(u.2,next u.1,false)),.inl ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩⟩,rfl,rfl⟩
  have nail (u : Cell (2*Q) Q) :
      D.vertex (anchoredFences_aux_nail u true) ∈ Ξ.states ∧ D.vertex (anchoredFences_aux_nail u true) ∈ D.ring u.2 := by
    obtain ⟨e,he,hk⟩ := vert u
    have hs := (D.start e).trans (congrArg D.vertex he)
    rw [← hs]
    exact ⟨(anchoredFences_aux_sheet _ (D.positive e)).1 List.mem_cons_self,
      e,congrArg Prod.fst he,hk,List.mem_cons_self⟩
  have cross (u : Cell (2*Q) Q) : ∃ P : ArcPath (cover H), InSheet Ξ P ∧
      (P.arcs = [] ↔ u.2.val = 0 ∨ u.2.val+1 = Q) ∧
      P.start = D.vertex (anchoredFences_aux_nail u false) ∧ P.finish = D.vertex (anchoredFences_aux_nail u true) ∧
      sites P ⊆ D.ring u.2 ∧
      (∀ a, D.vertex a ∈ sites P → u = (a.2.1,a.1)) ∧
      ∀ z ∈ sites P, z ∉ Set.range D.vertex → ∃ e : WallEdges Q,
        e.val.1 = anchoredFences_aux_nail u false ∧ z ∈ (D.path e).toWalk.verts := by
    by_cases h : u.2.val = 0 ∨ u.2.val+1 = Q
    · have eq : D.vertex (anchoredFences_aux_nail u true) = D.vertex (anchoredFences_aux_nail u false) :=
        (D.distinct _ _).mpr ⟨rfl,rfl,.inr h⟩
      let v := D.vertex (anchoredFences_aux_nail u true)
      let P : ArcPath (cover H) := ⟨⟨v,v,[],rfl⟩,by simp [Walk.verts]⟩
      have mem (z) : z ∈ sites P ↔ z = v := by simp [P,sites,Walk.verts]
      refine ⟨P,⟨fun z hz ↦ (mem z).mp hz |>.symm ▸ (nail u).1,
        fun _ ha ↦ (List.not_mem_nil ha).elim⟩,⟨fun _ ↦ h,fun _ ↦ rfl⟩,eq,rfl,?_,?_,?_⟩
      · intro z hz
        rw [(mem z).mp hz]; exact (nail u).2
      · intro a ha
        have k := (D.distinct _ _).mp ((mem _).mp ha).symm
        exact Prod.ext k.2.1 k.1
      · exact fun z hz hn ↦ (hn ⟨_,((mem _).mp hz).symm⟩).elim
    · let e : WallEdges Q :=
        ⟨(anchoredFences_aux_nail u false,anchoredFences_aux_nail u true),.inr ⟨rfl,rfl,rfl,rfl,by
          change 0 < u.2.val; omega,by change u.2.val+1 < Q; omega⟩⟩
      refine ⟨anchoredFences_aux_path (D.path e),anchoredFences_aux_sheet _ (D.positive e),?_,D.start e,D.finish e,
        fun z hz ↦ ⟨e,rfl,rfl,(anchoredFences_aux_sites _ _).mp hz⟩,?_,
        fun z hz _ ↦ ⟨e,rfl,(anchoredFences_aux_sites _ _).mp hz⟩⟩
      · simp [anchoredFences_aux_path,D.positive e,h]
      · intro a ha
        have k := D.internal e _ ((anchoredFences_aux_sites _ _).mp ha) ⟨a,rfl⟩
        rw [D.start,D.finish] at k
        rcases k with k | k <;>
          have g := (D.distinct _ _).mp k.symm <;> exact Prod.ext g.2.1 g.1
  choose P inside split start finish ringAt uniq sub using cross
  have adj (d : Gap .wall (2*Q) Q) :
      WallArc (anchoredFences_aux_nail d.src true) (anchoredFences_aux_nail d.dst false) := by
    refine .inl ⟨rfl,rfl,?_⟩
    rcases d.follows with h|h
    · right
      refine ⟨h.1,?_⟩
      simp only [anchoredFences_aux_nail,Nat.even_iff]
      have k := h.2
      split_ifs at * <;> omega
    · left
      refine ⟨h.1,Fin.ext ?_⟩
      change d.dst.1.val = (d.src.1.val+1) % (2*Q)
      rcases h.2 with e|⟨_,e,k⟩
      · rw [e,Nat.mod_eq_of_lt d.dst.1.isLt]
      · rw [e,Nat.mod_self,k]
  let g (d : Gap .wall (2*Q) Q) : WallEdges Q := ⟨(anchoredFences_aux_nail d.src true,anchoredFences_aux_nail d.dst false),adj d⟩
  have inj : Function.Injective g := by
    intro d e h
    have k := congrArg Subtype.val h
    simp only [g,anchoredFences_aux_nail,Prod.mk.injEq] at k
    have a := Prod.ext k.1.2.1 k.1.1
    have b := Prod.ext k.2.2.1 k.2.1
    cases d; cases e; rw [Gap.mk.injEq]; exact ⟨a,b⟩
  have inner (d) (z) (hz : z ∈ interior (anchoredFences_aux_path (D.path (g d)))) : z ∉ Set.range D.vertex := by
    intro h
    exact hz.2 (D.internal _ z ((anchoredFences_aux_sites _ _).mp hz.1) h)
  let W : Wall Ξ Q := {
    rows := qpos
    cols := by omega
    dimensions := fun _ ↦ ⟨rfl,hQ⟩
    ξ := P
    gap := fun d ↦ anchoredFences_aux_path (D.path (g d))
    crossings := inside
    split := fun _ ↦ split
    apart := by
      intro u v ne
      apply Set.disjoint_left.mpr
      intro z hu hv
      by_cases h : z ∈ Set.range D.vertex
      · obtain ⟨a,rfl⟩ := h
        exact ne ((uniq u a hu).trans (uniq v a hv).symm)
      obtain ⟨a,ea,ha⟩ := sub u z hu h
      obtain ⟨b,eb,hb⟩ := sub v z hv h
      apply h
      refine D.disjoint a b ?_ z ha hb
      rintro rfl
      have k := ea.symm.trans eb
      exact ne (Prod.ext (congrArg (fun t : WallEnd Q ↦ t.2.1) k) (congrArg Prod.fst k))
    links := by
      intro d
      refine ⟨anchoredFences_aux_sheet _ (D.positive _),?_,?_,?_⟩
      · simp [anchoredFences_aux_path,D.positive]
      · rw [finish]; exact D.start _
      · rw [start]; exact D.finish _
    fresh := by
      intro d u
      apply Set.disjoint_left.mpr
      intro z hz hu
      have h := inner d z hz
      obtain ⟨a,ea,ha⟩ := sub u z hu h
      refine h (D.disjoint (g d) a ?_ _ ((anchoredFences_aux_sites _ _).mp hz.1) ha)
      intro eq
      rw [← eq] at ea
      exact (by decide : true ≠ false) (congrArg (fun t : WallEnd Q ↦ t.2.2) ea)
    separate := by
      intro d e ne
      exact Set.disjoint_left.mpr fun z hz he ↦ inner d z hz (D.disjoint _ _ (inj.ne ne) z
        ((anchoredFences_aux_sites _ _).mp hz.1) ((anchoredFences_aux_sites _ _).mp he.1)) }
  refine ⟨W,?_⟩
  rintro j z (⟨u,h,hu⟩|⟨d,s,t,hd⟩)
  · change u.2 = j at h
    subst j; exact ringAt u hu
  · exact ⟨g d,s,t,(anchoredFences_aux_sites _ _).mp hd⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private theorem anchoredFences_aux_strong [Fintype V] (Ξ : OneState H)
    (full : ∀ a, (cover H).tail a ∈ Ξ.states → (cover H).head a ∈ Ξ.states → a ∈ Ξ.arcs)
    (live : x.1 ∉ Y) (inside : ∀ z, Communicate H Y x z → z ∈ Ξ.states) :
    BrambleWall.IsStronglyConnectedSet (anchoredFences_aux_digraph Ξ)
      ({z | Communicate H Y x z} : Set _).toFinset := by
  have self := zeroLabelFenceFromRootedWall_aux_refl H live
  refine ⟨⟨x,Set.mem_toFinset.mpr ⟨self,self⟩⟩,?_⟩
  intro u hu v hv
  have a : Communicate H Y x u := Set.mem_toFinset.mp hu
  have b : Communicate H Y x v := Set.mem_toFinset.mp hv
  obtain ⟨M,rfl,rfl,hM⟩ := zeroLabelFenceFromRootedWall_aux_join a.2 b.1
  have site (z) (hz : z ∈ M.verts) : Communicate H Y x z :=
    ⟨zeroLabelFenceFromRootedWall_aux_join a.1 (anchoredFences_aux_pass M hM hz).1,zeroLabelFenceFromRootedWall_aux_join (anchoredFences_aux_pass M hM hz).2 b.2⟩
  obtain ⟨P,s,t,_,sub⟩ := thinningToLabelZero_aux_path
    (H := H) (S := {z | Communicate H Y x z}) (A := Set.univ)
    (x := M.start) (y := M.finish) ⟨_,M.follows,fun _ _ ↦ trivial,site⟩
  obtain ⟨N,s',t',e⟩ := anchoredFences_aux_lift full P.toWalk (fun z hz ↦ inside z (sub hz))
  exact ⟨⟨N,by rw [e]; exact P.simple⟩,s'.trans s,t'.trans t,
    fun z hz ↦ Set.mem_toFinset.mpr (sub (by change z ∈ N.verts at hz; rwa [e] at hz))⟩

private theorem anchoredFences_aux_order (p : Parameters G) :
    p.s ≤ p.l ∧ max 1 (p.s-1) * SignedCycles.tow 500 (max 128 p.Q₁) ≤ p.l ∧
      p.s < p.Q₁ ∧ 2 ≤ p.Q₁ := by
  have hs : 3 ≤ p.s := by unfold Parameters.s; omega
  have q : 2*p.s+2*p.cL+1 ≤ p.Q₁ := le_max_left _ _
  rw [max_eq_right (show 1 ≤ p.s - 1 by omega)]
  exact ⟨Nat.le_add_right .., Nat.le_add_left .., by omega, by omega⟩

/-- Use the communicating classes as an intersecting bramble. Apply Lemma 13.2
and project deletions back to the one-state graph to root its rings. -/
private theorem anchoredFences_aux_root [Fintype V] [Fintype E] (p : Parameters G)
    (Ξ : OneState H)
    (full : ∀ a, (cover H).tail a ∈ Ξ.states → (cover H).head a ∈ Ξ.states → a ∈ Ξ.arcs)
    (Y : Set V) (c : Finset V → State V)
    (live : ∀ X : Finset V, X.card ≤ p.l → (c X).1 ∉ Y ∪ (X : Set V))
    (incl : ∀ X : Finset V, X.card ≤ p.l → ∀ z, Communicate H (Y ∪ ↑X) (c X) z → z ∈ Ξ.states)
    (meet : ∀ X : Finset V, X.card ≤ p.l → ∀ Z : Finset V, Z.card ≤ p.l → ∃ z,
      Communicate H (Y ∪ ↑X) (c X) z ∧ Communicate H (Y ∪ ↑Z) (c Z) z)
    {γ : E → G} (gen : Generating H γ (p.s-1) Ω)
    (anchor : ∀ X, X.card < p.s → WithComponent H Ω X (c X)) :
    ∃ W : Wall Ξ p.Q₁, Rooted p W Ω := by
  obtain ⟨sl,limit,qs,q2⟩ := anchoredFences_aux_order p
  let C (X : Finset V) := ({z | Communicate H (Y ∪ ↑X) (c X) z} : Set _).toFinset
  let L := univ.filter (fun X : Finset V ↦ X.card ≤ p.l)
  let ℬ := L.image C
  have mem (X) (h : X.card ≤ p.l) : C X ∈ ℬ :=
    mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have spec (X z) : z ∈ C X ↔ Communicate H (Y ∪ ↑X) (c X) z := Set.mem_toFinset
  have avoid (X z) (h : z ∈ C X) : z.1 ∉ X :=
    fun hz ↦ anchoredFences_aux_fst ((spec _ _).mp h).2 (.inr hz)
  have inter : ∀ U ∈ ℬ, ∀ T ∈ ℬ, (U ∩ T).Nonempty := by
    intro U hu T ht
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨z,a,b⟩ := meet X (mem_filter.mp hx).2 Z (mem_filter.mp hz).2
    exact ⟨z,mem_inter.mpr ⟨(spec _ _).mpr a,(spec _ _).mpr b⟩⟩
  have br : SignedCycles.Bramble (anchoredFences_aux_digraph Ξ) ℬ
      (max 1 (p.s-1) * SignedCycles.tow 500 (max 128 p.Q₁)) := by
    refine ⟨⟨?_,inter⟩,?_⟩
    · intro T ht
      obtain ⟨X,hX,rfl⟩ := mem_image.mp ht
      exact anchoredFences_aux_strong Ξ full (live X (mem_filter.mp hX).2) (incl X (mem_filter.mp hX).2)
    · intro Z hz
      by_contra! small
      obtain ⟨z,hz⟩ := hz _ (mem (Z.image Prod.fst)
        (card_image_le.trans ((small.trans_le limit).le)))
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact avoid _ _ a (mem_image.mpr ⟨z,b,rfl⟩)
  obtain ⟨D,root⟩ := rootedWalls _ p.s qs (by unfold Parameters.s; omega) _ _ br
  obtain ⟨W,ring⟩ := anchoredFences_aux_wall q2 D
  refine ⟨W,?_⟩
  intro X size
  let Z := (X ×ˢ (univ : Finset ℤˣ)).filter (· ∈ Ξ.states)
  have hz (z : State V) (h : z ∈ Ξ.states) : z ∈ Z ↔ z.1 ∈ X := by simp [Z,h,Int.units_eq_one_or z.2]
  have small : Z.card < p.s := by
    refine lt_of_le_of_lt (card_le_card_of_injOn Prod.fst ?_ ?_) size
    · exact fun _ h ↦ (mem_product.mp (mem_filter.mp h).1).1
    · exact Ξ.one.mono fun _ h ↦ (mem_filter.mp h).2
  obtain ⟨j,rj⟩ := root Z small
  refine ⟨j,?_⟩
  intro z h
  obtain ⟨T,hT,free,u,hu,M,N,s,t,a,b,dm,dn⟩ := rj (ring j h)
  have inT : ∀ v ∈ T, v ∈ Ξ.states := by
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hT
    exact fun v hv ↦ incl R (mem_filter.mp hr).2 v ((spec _ _).mp hv)
  have path (P : Walk (anchoredFences_aux_digraph Ξ)) (ok : P.Avoids Z)
      (st : P.start ∈ Ξ.states ∨ P.finish ∈ Ξ.states) :
      Reaches H X P.start P.finish := by
    apply anchoredFences_aux_recover
    intro v hv
    apply mt (hz v ?_).mpr (ok _ hv)
    rcases List.mem_cons.mp hv with rfl | hv
    · have hf := P.follows
      cases e : P.arcs with
      | nil =>
        rw [e,Follows] at hf
        exact st.elim id (fun h ↦ hf.symm ▸ h)
      | cons a l =>
        rw [e,Follows] at hf
        rw [← hf.1]
        exact (Ξ.ends _ a.property).1
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact (Ξ.ends _ a.property).2
  have zu : Communicate H X z u := by
    have l := path M dm (.inr (t.symm ▸ inT u hu))
    have r := path N dn (.inl (a.symm ▸ inT u hu))
    rw [s,t] at l
    rw [a,b] at r
    exact ⟨l,r⟩
  obtain ⟨v,hv⟩ := inter T hT (C X) (mem X (size.le.trans sl))
  obtain ⟨tv,xv⟩ := mem_inter.mp hv
  have uv : Communicate H X u v := by
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hT
    have both := anchoredFences_aux_comm (x := u) (y := c R)
      ⟨((spec _ _).mp hu).2,((spec _ _).mp hu).1⟩ ((spec _ _).mp tv)
    have lift (m n) (hm : m ∈ C R) (hn : n ∈ C R)
        (e : Reaches H (Y ∪ ↑R) m n) : Reaches H X m n := by
      obtain ⟨P,rfl,rfl,hp⟩ := e
      refine ⟨P,rfl,rfl,?_⟩
      intro w hw del
      obtain ⟨l,r⟩ := anchoredFences_aux_pass P hp hw
      have hw' := (spec R w).mpr ⟨zeroLabelFenceFromRootedWall_aux_join ((spec _ _).mp hm).1 l,
        zeroLabelFenceFromRootedWall_aux_join r ((spec _ _).mp hn).2⟩
      exact disjoint_left.mp free hw' ((hz _ (inT _ hw')).mpr del)
    exact ⟨lift _ _ hu tv both.1,lift _ _ tv hu both.2⟩
  have vc := (spec X v).mp xv
  have zc := anchoredFences_aux_comm (anchoredFences_aux_comm zu uv)
    ⟨anchoredFences_aux_shrink vc.2 Set.subset_union_right, anchoredFences_aux_shrink vc.1 Set.subset_union_right⟩
  exact ⟨anchoredFences_aux_fst zu.1,anchoredFences_aux_mem gen (by omega) (fun w hw ↦ anchoredFences_aux_comm zc (anchor X size w hw))⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private def anchoredFences_aux_conclusion (p : Parameters G) (H : SignedGraph V E) (γ : E → G)
    (Ω : Finset V → Set (State V)) :=
  ∃ (φ : State V → G) (Ξ' : OneState H) (r w : ℕ) (F : Alternating Ξ' r w)
    (B : Buffers p r) (O : Fin p.cN → Fence.Box),
    Potential φ ∧ ZeroLabel F (shift H γ φ) ∧ NailProperty F B Ω p.P ∧ UsableBoxes F B O

private theorem anchoredFences_aux_useWall [Fintype V] [Fintype E] (hH : Loopless H) {γ : E → G}
    (gen : Generating H γ (p.s-1) Ω) {W : Wall Ξ p.Q₁} (root : Rooted p W Ω) :
    anchoredFences_aux_conclusion p H γ Ω := by
  have ha : 3*p.cL*p.cN+2*p.cL ≤ 2*p.a₁ := by
    unfold Parameters.a₁
    have e : 3*p.cL*p.cN+2*p.cL = 2 * (3*(50*(p.m+p.jStar+2))*p.cN+p.cL) := by
      unfold Parameters.cL; ring
    rw [e]; omega
  obtain ⟨φ,F,B,h,_,_,_,z,n,o⟩ := zeroLabelFenceFromRootedWall p p.a₁ p.w₁ p.Q₁
    ha (by unfold Parameters.w₁; omega) le_rfl H hH γ Ω gen Ξ W root
  exact ⟨φ,Ξ,_,_,F,B,_,h,z,n,o⟩

private theorem anchoredFences_aux_closed (T : Set (State V)) (no : ¬ Switch H Y T) :
    ∃ Ξ : OneState H, (∀ a, (cover H).tail a ∈ Ξ.states →
      (cover H).head a ∈ Ξ.states → a ∈ Ξ.arcs) ∧
      (∀ x ∈ T, ∀ z, Reaches H Y x z → z ∈ Ξ.states) ∧
      ∀ x ∈ Ξ.states, ∀ z, Reaches H Y x z → z ∈ Ξ.states := by
  let S := {z | ∃ x ∈ T, Reaches H Y x z}
  have one : Set.InjOn Prod.fst S := by
    rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩ he
    by_contra h
    have ne : x.2 ≠ y.2 := fun e ↦ h (Prod.ext he e)
    have eq : mate y = x := by
      refine Prod.ext ?_ ?_
      · exact he.symm
      change -y.2 = x.2
      rcases Int.units_eq_one_or x.2 with i|i <;>
        rcases Int.units_eq_one_or y.2 with j|j <;> simp_all
    have back := zeroLabelFenceFromRootedWall_aux_reverse hy
    rw [eq] at back
    exact no ⟨a,ha,b,hb,zeroLabelFenceFromRootedWall_aux_join hx back⟩
  refine ⟨⟨S,{a | (cover H).tail a ∈ S ∧ (cover H).head a ∈ S},fun _ h ↦ h,one⟩,
    fun _ a b ↦ ⟨a,b⟩,fun x hx z h ↦ ⟨x,hx,h⟩,?_⟩
  rintro x ⟨a,ha,hx⟩ z hz
  exact ⟨a,ha,zeroLabelFenceFromRootedWall_aux_join hx hz⟩

/-- For a surviving prefix the transfer can be made after any smaller deletion.
In particular witnesses for the union of two deletions work for both. -/
private def anchoredFences_aux_good (H : SignedGraph V E) (p : Parameters G) (Y : Set V)
    (t : Bool → Fin w → State V) (clean : Finset V → Fin w → Prop)
    (X : Finset V) (d e : Bool) (i : Fin w) :=
  clean X i ∧ ∀ Z : Finset V, Z ⊆ X → Z.card ≤ p.l → ∀ k, clean Z k →
    Reaches H (Y ∪ ↑Z) (t d i) (t e k)

private theorem anchoredFences_aux_robust [Fintype V] [Fintype E] (hH : Loopless H) {γ : E → G}
    (gen : Generating H γ (p.s-1) Ω) (Ξ : OneState H) (Y : Set V)
    (full : ∀ a, (cover H).tail a ∈ Ξ.states → (cover H).head a ∈ Ξ.states → a ∈ Ξ.arcs)
    (closed : ∀ x ∈ Ξ.states, ∀ z, Reaches H Y x z → z ∈ Ξ.states)
    (t : Bool → Fin w → State V) (clean : Finset V → Fin w → Prop)
    (mono : ∀ {X Z : Finset V}, Z ⊆ X → ∀ i, clean X i → clean Z i)
    (d : Bool) (start : ∀ k, clean ∅ k → t d k ∈ Ξ.states)
    (anch : ∀ X : Finset V, X.card < p.s → ∃ X' : Finset V, X ⊆ X' ∧ X'.card ≤ 2*p.l+100*p.s ∧
      ∀ i, clean X' i → WithComponent H Ω X (t d i))
    (robust : ∀ X : Finset V, X.card ≤ 2*p.l+100*p.s → ∃ k, anchoredFences_aux_good H p Y t clean X d d k) :
    anchoredFences_aux_conclusion p H γ Ω := by
  have sl := (anchoredFences_aux_order p).1
  have pick (X : Finset V) (h : X.card ≤ p.l) :
      ∃ k, anchoredFences_aux_good H p Y t clean X d d k ∧
        (X.card < p.s → WithComponent H Ω X (t d k)) := by
    by_cases s : X.card < p.s
    · obtain ⟨T,le,small,yes⟩ := anch X s
      obtain ⟨k,hk,go⟩ := robust T small
      exact ⟨k,⟨mono le k hk,fun Z hz ↦ go Z (Subset.trans hz le)⟩,fun _ ↦ yes k hk⟩
    · obtain ⟨k,hk⟩ := robust X (by omega)
      exact ⟨k,hk,fun h ↦ (s h).elim⟩
  have existsAll (X : Finset V) :
      ∃ k, X.card ≤ p.l → anchoredFences_aux_good H p Y t clean X d d k ∧
        (X.card < p.s → WithComponent H Ω X (t d k)) := by
    by_cases h : X.card ≤ p.l
    · obtain ⟨k,hk⟩ := pick X h
      exact ⟨k,fun _ ↦ hk⟩
    · obtain ⟨k,_⟩ := robust ∅ (by simp)
      exact ⟨k,fun e ↦ (h e).elim⟩
  choose k hk using existsAll
  suffices ∃ W : Wall Ξ p.Q₁, Rooted p W Ω by
    obtain ⟨W,h⟩ := this
    exact anchoredFences_aux_useWall hH gen h
  apply anchoredFences_aux_root p Ξ full Y (fun X ↦ t d (k X)) _ _ _ gen
  · exact fun X h ↦ (hk X (h.le.trans sl)).2 h
  · intro X h
    have a := (hk X h).1
    exact anchoredFences_aux_fst (a.2 X (Subset.refl _) h _ a.1)
  · intro X h z hz
    exact closed _ (start _ (mono (empty_subset _) _ (hk X h).1.1)) _
      (anchoredFences_aux_shrink hz.1 Set.subset_union_left)
  · intro X hx Z hz
    obtain ⟨i,hi,g⟩ := robust (X ∪ Z) ((card_union_le _ _).trans (by omega))
    have both (T : Finset V) (ht : T.card ≤ p.l) (sub : T ⊆ X ∪ Z) :
        Communicate H (Y ∪ ↑T) (t d (k T)) (t d i) :=
      ⟨(hk T ht).1.2 T (Subset.refl _) ht _ (mono sub i hi),g T sub ht _ (hk T ht).1.1⟩
    exact ⟨t d i,both X hx subset_union_left,both Z hz subset_union_right⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

/-- A missing switch closes the reachable states under forward walks and separates
them from their mates. Unless the bramble gives a wall, one of the two sides
admits a bounded deletion preventing all transfers to either side. -/
private theorem anchoredFences_aux_block [Fintype V] [Fintype E] (hH : Loopless H) {γ : E → G}
    (gen : Generating H γ (p.s-1) Ω) (no : ¬ anchoredFences_aux_conclusion p H γ Ω)
    (Y : Set V) (t : Bool → Fin w → State V) (clean : Finset V → Fin w → Prop)
    (mono : ∀ {X Z : Finset V}, Z ⊆ X → ∀ i, clean X i → clean Z i)
    (safe : ∀ d k, clean ∅ k → (t d k).1 ∉ Y)
    (anch : ∀ d X, (X : Finset V).card < p.s → ∃ X' : Finset V, X ⊆ X' ∧
      X'.card ≤ 2*p.l+100*p.s ∧ ∀ i, clean X' i → WithComponent H Ω X (t d i))
    (d : Bool) (fail : ¬ Switch H Y (Set.range (t d))) :
    ∃ X : Finset V, X.card ≤ 2*(2*p.l+100*p.s) ∧ ∃ b, ∀ c k,
      ¬ anchoredFences_aux_good H p Y t clean X b c k := by
  obtain ⟨Ξ,full,fromT,closed⟩ := anchoredFences_aux_closed _ fail
  have kill (b : Bool) (start : ∀ i, clean ∅ i → t b i ∈ Ξ.states) :
      ∃ X : Finset V, X.card ≤ 2*p.l+100*p.s ∧ ∀ k, ¬ anchoredFences_aux_good H p Y t clean X b b k := by
    by_contra! h
    exact no (anchoredFences_aux_robust hH gen Ξ Y full closed t clean mono b start (anch b) h)
  obtain ⟨X,hx,kx⟩ := kill d fun i hi ↦ fromT _ ⟨i,rfl⟩ _ (zeroLabelFenceFromRootedWall_aux_refl H (safe _ _ hi))
  by_cases out : ∃ k, anchoredFences_aux_good H p Y t clean X d (!d) k
  · obtain ⟨i,a,g⟩ := out
    obtain ⟨Z,hz,kz⟩ := kill (!d) fun j hj ↦ fromT _ ⟨i,rfl⟩ _
      (anchoredFences_aux_shrink (g ∅ (empty_subset _) (by simp) j hj) (by simp))
    let U := X ∪ Z
    refine ⟨U,(card_union_le _ _).trans (by omega),?_⟩
    have down {b c k} (h : anchoredFences_aux_good H p Y t clean U b c k) (T : Finset V) (ht : T ⊆ U) :
        anchoredFences_aux_good H p Y t clean T b c k :=
      ⟨mono ht _ h.1,fun R hr ↦ h.2 R (Subset.trans hr ht)⟩
    by_contra! h
    obtain ⟨c,k,u⟩ := h d
    obtain ⟨e,l,v⟩ := h (!d)
    have hc : c = !d := by
      by_cases eq : c = d
      · subst c; exact (kx k (down u X subset_union_left)).elim
      revert eq; cases d <;> cases c <;> decide
    have he : e = d := by
      by_cases eq : e = !d
      · subst e; exact (kz l (down v Z subset_union_right)).elim
      revert eq; cases d <;> cases e <;> decide
    subst c; subst e
    exact kx k (down ⟨u.1,fun R hr h m hm ↦
      zeroLabelFenceFromRootedWall_aux_join (u.2 R hr h l (mono hr _ v.1)) (v.2 R hr h m hm)⟩ X subset_union_left)
  · refine ⟨X,by omega,d,?_⟩
    intro c k h
    by_cases eq : c = d
    · subst c; exact kx k h
    have hc : c = !d := by revert eq; cases c <;> cases d <;> decide
    subst c
    exact out ⟨k,h⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private def anchoredFences_aux_end (F : Alternating Ξ r w) (d : Bool) (k : Fin w) :=
  if d then bottom F k else mate (top F k)

private theorem anchoredFences_aux_down (j : Fin w) (h : zeroLabelFenceFromRootedWall_aux_safe F Y {u | u.2 = j})
    (i k : Fin r) (lt : i < k) :
    Reaches H Y (F.ξ (i,j)).finish (F.ξ (k,j)).start := by
  let z : Fin r := ⟨i.val+1,by omega⟩
  exact zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_gap h (u := (i,j)) (v := (z,j)) rfl rfl (.inr ⟨rfl,.inl rfl⟩))
    (zeroLabelFenceFromRootedWall_aux_along h j z k lt (fun _ _ _ ↦ rfl)).1

private theorem anchoredFences_aux_lower {O : Fence.Box} {X : Finset V} (l : ℕ)
    (fit : l + 2*(X.card+1) ≤ r) (lo : O.i₁ ≤ l)
    {i : Fin r} (hi : i.val < l) (j k : Fin w)
    (sj : zeroLabelFenceFromRootedWall_aux_safe F (↑X ∪ forbidden F O) {u | u.2 = j})
    (sk : zeroLabelFenceFromRootedWall_aux_safe F (↑X ∪ forbidden F O) {u | u.2 = k}) :
    Reaches H (↑X ∪ forbidden F O) (F.ξ (i,j)).finish (bottom F k) := by
  obtain ⟨t,a,b,h,d⟩ := anchoredFences_aux_row F X l fit j k
  have free := anchoredFences_aux_away (O := O) h (by
    apply Set.disjoint_left.mpr
    rintro u (e : u.1 = t) ⟨⟨_,m⟩,_⟩
    omega)
  let n : Fin r := ⟨r-1,Nat.sub_lt F.rows Nat.one_pos⟩
  exact zeroLabelFenceFromRootedWall_aux_join (anchoredFences_aux_down _ sj i t (by omega))
    (zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_spoke free t j k d (fun _ _ _ ↦ rfl)).1
      (zeroLabelFenceFromRootedWall_aux_along sk k t n (show t.val ≤ r-1 by omega) (fun _ _ _ ↦ rfl)).2)

private theorem anchoredFences_aux_upper {O : Fence.Box} {X : Finset V}
    (fit : 2*(X.card+1) ≤ O.i₀)
    {i : Fin r} (hi : 2*(X.card+1) ≤ i.val) (j k : Fin w)
    (sj : zeroLabelFenceFromRootedWall_aux_safe F (↑X ∪ forbidden F O) {u | u.2 = j})
    (sk : zeroLabelFenceFromRootedWall_aux_safe F (↑X ∪ forbidden F O) {u | u.2 = k}) :
    Reaches H (↑X ∪ forbidden F O) (top F j) (F.ξ (i,k)).start := by
  obtain ⟨t,a,b,h,d⟩ := anchoredFences_aux_row F X 0 (by omega) j k
  have free := anchoredFences_aux_away (O := O) h (by
    apply Set.disjoint_left.mpr
    rintro u (e : u.1 = t) ⟨⟨m,_⟩,_⟩
    omega)
  exact zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_along sj j ⟨0,F.rows⟩ t (Nat.zero_le _) (fun _ _ _ ↦ rfl)).1
    (zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_spoke free t j k d (fun _ _ _ ↦ rfl)).1
      (anchoredFences_aux_down _ sk t i (by omega)))

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private def anchoredFences_aux_strip (O : Fence.Box) (r w : ℕ) : Set (Cell r w) :=
  {u | u.2.val ∈ Set.Ico O.j₀ O.j₁}

private theorem anchoredFences_aux_contact {O : Fence.Box} {B : Buffers p r} (valid : O.Valid B w)
    (hz : z.1 ∈ forbidden F O) :
    z.1 ∈ Prod.fst '' F.states (anchoredFences_aux_strip O r w) ∧
    ∃ y : State V, (z = y ∨ z = mate y) ∧
      ∃ u v : Cell r w, u ∈ anchoredFences_aux_strip O r w ∧ v ∈ anchoredFences_aux_strip O r w ∧
        B.upper ≤ u.1.val ∧ v.1.val+B.lower < r ∧
        ∀ Y, zeroLabelFenceFromRootedWall_aux_safe F Y (anchoredFences_aux_strip O r w) →
          Reaches H Y (F.ξ u).start y ∧ Reaches H Y y (F.ξ v).finish := by
  obtain ⟨_,_,a,b,_,_⟩ := valid
  have pos : 0 < p.cL := by unfold Parameters.cL; omega
  have gap (d : Gap .fence r w) (y : State V) (hy : y ∈ sites (F.gap d))
      (e : y.1 = z.1) (s : d.src ∈ anchoredFences_aux_strip O r w) (t : d.dst ∈ anchoredFences_aux_strip O r w)
      (i : B.upper ≤ d.src.1.val) (j : d.dst.1.val+B.lower < r) :
      y.1 ∈ Prod.fst '' F.states (anchoredFences_aux_strip O r w) ∧
      ∀ Y, zeroLabelFenceFromRootedWall_aux_safe F Y (anchoredFences_aux_strip O r w) →
        Reaches H Y (F.ξ d.src).start y ∧ Reaches H Y y (F.ξ d.dst).finish := by
    refine ⟨⟨y,.inr ⟨d,s,t,hy⟩,rfl⟩,?_⟩
    intro Y free
    have step := zeroLabelFenceFromRootedWall_aux_slice (F.gap d).follows (fun x hx ↦ free _ (.inr ⟨d,s,t,hx⟩)) hy
    rw [(F.links d).2.2.1,(F.links d).2.2.2] at step
    exact ⟨zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_cross free s) step.1,zeroLabelFenceFromRootedWall_aux_join step.2 (zeroLabelFenceFromRootedWall_aux_cross free t)⟩
  rcases hz with ⟨y,⟨u,⟨⟨l,h⟩,s⟩,hy⟩ | ⟨d,⟨⟨l,_⟩,s⟩,⟨⟨_,h⟩,t⟩,hy⟩,e⟩ |
    ⟨d,⟨⟨eq,step | ⟨bad,_⟩⟩,mem⟩,y,hy,e⟩
  · refine ⟨⟨y,.inl ⟨u,s,hy⟩,e⟩,y,anchoredFences_aux_sides _ _ e.symm,u,u,s,s,by omega,by omega,?_⟩
    exact fun _ free ↦ zeroLabelFenceFromRootedWall_aux_slice (F.ξ u).follows (fun _ hx ↦ free _ (.inl ⟨u,s,hx⟩)) hy
  · obtain ⟨m,g⟩ := gap d y hy e s t (by omega) (by omega)
    exact ⟨e ▸ m,y,anchoredFences_aux_sides _ _ e.symm,_,_,s,t,by omega,by omega,g⟩
  · have st : d.src ∈ anchoredFences_aux_strip O r w ∧ d.dst ∈ anchoredFences_aux_strip O r w ∧
        B.upper ≤ d.src.1.val ∧ d.dst.1.val+B.lower < r := by
      simp only [anchoredFences_aux_strip,Set.mem_ofPred_eq,eq]
      rcases mem with ⟨⟨⟨l,h⟩,s⟩,_⟩|⟨_,⟨⟨l,h⟩,s⟩⟩
      · rw [eq] at s
        exact ⟨s,s,by omega,by omega⟩
      · exact ⟨s,s,by omega,by omega⟩
    obtain ⟨s,t,i,j⟩ := st
    obtain ⟨m,g⟩ := gap d y hy.1 e s t i j
    exact ⟨e ▸ m,y,anchoredFences_aux_sides _ _ e.symm,_,_,s,t,i,j,g⟩
  · cases bad

private def anchoredFences_aux_clean (F : Alternating Ξ r w) (O : Fence.Box)
    (D X : Finset V) (k : Fin w) :=
  zeroLabelFenceFromRootedWall_aux_safe F ((↑D ∪ forbidden F O) ∪ ↑X) {u | u.2 = k}

private theorem anchoredFences_aux_continue {O : Fence.Box} {B : Buffers p r} (valid : O.Valid B w)
    (up : B.upper = p.τ) (lo : B.lower = p.τ)
    {D X : Finset V} (small : D.card ≤ p.m) {b : Bool} {k : Fin w}
    (clean : anchoredFences_aux_clean F O D X k)
    (path : Reaches H ((↑D ∪ forbidden F O) ∪ ↑X) (anchoredFences_aux_end F b k) z)
    (contact : (∃ T : Fence.Box, T.Valid B w ∧ z.1 ∈ forbidden F T ∧
        zeroLabelFenceFromRootedWall_aux_safe F ((↑D ∪ forbidden F O) ∪ ↑X) (anchoredFences_aux_strip T r w)) ∨
      ∃ j, anchoredFences_aux_clean F O D X j ∧ (z = top F j ∨ z = mate (bottom F j))) :
    ∃ c, anchoredFences_aux_good H p (↑D ∪ forbidden F O) (anchoredFences_aux_end F) (anchoredFences_aux_clean F O D) X b c k := by
  let Y := (↑D ∪ forbidden F O) ∪ (↑X : Set V)
  have ways : (∃ i : Fin r, ∃ j, i.val+B.lower < r ∧ zeroLabelFenceFromRootedWall_aux_safe F Y {u | u.2 = j} ∧
      Reaches H Y z (F.ξ (i,j)).finish) ∨
      (∃ i : Fin r, ∃ j, B.upper ≤ i.val ∧ zeroLabelFenceFromRootedWall_aux_safe F Y {u | u.2 = j} ∧
      Reaches H Y (F.ξ (i,j)).start (mate z)) := by
    rcases contact with ⟨T,vt,hz,free⟩|⟨j,hj,e|e⟩
    · obtain ⟨_,y,eq,u,v,s,t,a,d,h⟩ := anchoredFences_aux_contact vt hz
      rcases eq with rfl|rfl
      · exact .inl ⟨v.1,v.2,d,anchoredFences_aux_narrow free (fun x e ↦ by
          change x.2 = v.2 at e
          change x.2.val ∈ Set.Ico T.j₀ T.j₁
          rw [e]; exact t),(h _ free).2⟩
      · refine .inr ⟨u.1,u.2,a,anchoredFences_aux_narrow free (fun x e ↦ by
          change x.2 = u.2 at e
          change x.2.val ∈ Set.Ico T.j₀ T.j₁
          rw [e]; exact s),?_⟩
        simpa [mate] using (h _ free).1
    · subst z
      have := B.fit
      have := B.above
      have : 0 < p.cL := by unfold Parameters.cL; omega
      exact .inl ⟨⟨0,F.rows⟩,j,show 0+B.lower < r by omega,hj,zeroLabelFenceFromRootedWall_aux_cross hj rfl⟩
    · subst z
      have := B.fit
      have := B.below
      have : 0 < p.cL := by unfold Parameters.cL; omega
      refine .inr ⟨⟨r-1,Nat.sub_lt F.rows Nat.one_pos⟩,j,show B.upper ≤ r-1 by omega,hj,?_⟩
      simpa [bottom,mate] using zeroLabelFenceFromRootedWall_aux_cross (u := (⟨r-1,Nat.sub_lt F.rows Nat.one_pos⟩,j)) hj rfl
  obtain ⟨_,_,a,d,_,_⟩ := valid
  have help (Z : Finset V) (hz : Z ⊆ X) (sz : Z.card ≤ p.l) :
      (↑(D ∪ Z : Finset V) ∪ forbidden F O) ⊆ Y ∧ 2*((D ∪ Z).card+1) ≤ p.τ := by
    constructor
    · simp only [coe_union,Y]; exact fun _ h ↦ h.elim
        (fun h ↦ h.elim (fun m ↦ .inl (.inl m)) (fun m ↦ .inr (hz m))) (fun m ↦ .inl (.inr m))
    · have := card_union_le D Z
      unfold Parameters.τ; omega
  rcases ways with ⟨i,j,h,sj,q⟩|⟨i,j,h,sj,q⟩
  · refine ⟨true,clean,?_⟩
    intro Z hz sz m hm
    obtain ⟨sub,fit⟩ := help Z hz sz
    have e : (↑D ∪ forbidden F O) ∪ (↑Z : Set V) = ↑(D ∪ Z : Finset V) ∪ forbidden F O := by
      rw [coe_union,Set.union_right_comm]
    unfold anchoredFences_aux_clean at hm
    rw [e] at hm ⊢
    exact zeroLabelFenceFromRootedWall_aux_join (anchoredFences_aux_shrink (zeroLabelFenceFromRootedWall_aux_join path q) sub) (anchoredFences_aux_lower (r-p.τ) (by omega) (by omega)
      (i := i) (by omega) j m (fun x hx g ↦ sj x hx (sub g)) hm)
  · refine ⟨false,clean,?_⟩
    intro Z hz sz m hm
    obtain ⟨sub,fit⟩ := help Z hz sz
    have e : (↑D ∪ forbidden F O) ∪ (↑Z : Set V) = ↑(D ∪ Z : Finset V) ∪ forbidden F O := by
      rw [coe_union,Set.union_right_comm]
    unfold anchoredFences_aux_clean at hm
    rw [e] at hm ⊢
    have rev := zeroLabelFenceFromRootedWall_aux_reverse (zeroLabelFenceFromRootedWall_aux_join (anchoredFences_aux_upper (by omega) (i := i) (by omega) m j hm
      (fun x hx g ↦ sj x hx (sub g))) (anchoredFences_aux_shrink q sub))
    apply zeroLabelFenceFromRootedWall_aux_join (anchoredFences_aux_shrink path sub)
    simpa [mate,anchoredFences_aux_end] using rev

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private def anchoredFences_aux_anchor (F : Alternating Ξ r w) (Ω : Finset V → Set (State V)) (n : ℕ) :=
  ∀ X : Finset V, X.card ≤ n → ∃ D : Finset (Fin w), D.card ≤ 101*X.card ∧
    ∀ j ∉ D, ∀ i, WithComponent H Ω X (F.ξ (i,j)).start ∧ WithComponent H Ω X (F.ξ (i,j)).finish

private theorem anchoredFences_aux_inherit {R W n : ℕ} {F₀ : Alternating Ξ R W}
    (anch : Anchored F₀ Ω n) (J : Fin w ↪ Fin W)
    (cells : ∀ i j, ∃ k, F.ξ (i,j) = F₀.ξ (k,J j)) :
    anchoredFences_aux_anchor F Ω n := by
  intro X size
  let bad := {j | ¬ (WithComponent H Ω X (top F₀ j) ∧ WithComponent H Ω X (bottom F₀ j))}
  let D := univ.filter fun j ↦ J j ∈ bad
  let T := univ.filter fun j ↦ ¬ zeroLabelFenceFromRootedWall_aux_safe F₀ X {u | u.2 = J j}
  have sd : D.card ≤ 100*X.card := by
    apply le_trans _ (anch X size)
    change D.card ≤ bad.ncard
    rw [Set.ncard_eq_toFinset_card']
    exact card_le_card_of_injOn J (fun _ h ↦ Set.mem_toFinset.mpr (mem_filter.mp h).2)
      J.injective.injOn
  have st : T.card ≤ X.card := anchoredFences_aux_hits F₀ X _ (fun _ _ ne ↦ Set.disjoint_left.mpr
    fun _ h g ↦ ne (J.injective (Eq.trans (Eq.symm h) g)))
  refine ⟨D ∪ T,(card_union_le _ _).trans (by omega),?_⟩
  intro j hj i
  have ok : WithComponent H Ω X (top F₀ (J j)) ∧ WithComponent H Ω X (bottom F₀ (J j)) :=
    Classical.byContradiction fun h ↦ hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have free : zeroLabelFenceFromRootedWall_aux_safe F₀ X {u | u.2 = J j} :=
    Classical.byContradiction fun h ↦ hj (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨k,e⟩ := cells i j
  rw [e]
  let a : Fin R := ⟨0,F₀.rows⟩
  let b : Fin R := ⟨R-1,Nat.sub_lt F₀.rows Nat.one_pos⟩
  have s := zeroLabelFenceFromRootedWall_aux_along free (J j) a k (Nat.zero_le _) (fun _ _ _ ↦ rfl)
  have t := zeroLabelFenceFromRootedWall_aux_along free (J j) k b (show k.val ≤ R-1 by omega) (fun _ _ _ ↦ rfl)
  have c := zeroLabelFenceFromRootedWall_aux_cross (u := (k,J j)) free rfl
  exact ⟨fun y hy ↦ ⟨zeroLabelFenceFromRootedWall_aux_join c (zeroLabelFenceFromRootedWall_aux_join t.2 (ok.2 _ hy).1),
      zeroLabelFenceFromRootedWall_aux_join (ok.1 _ hy).2 s.1⟩,fun y hy ↦
    ⟨zeroLabelFenceFromRootedWall_aux_join t.2 (ok.2 _ hy).1,zeroLabelFenceFromRootedWall_aux_join (ok.1 _ hy).2 (zeroLabelFenceFromRootedWall_aux_join s.1 c)⟩⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private theorem anchoredFences_aux_crop (n : ℕ) (F₀ : Alternating Ξ (r+4*n+4) w) (hr : 0 < r) :
    ∃ F : Alternating Ξ r w, ∀ i j, ∃ k, F.ξ (i,j) = F₀.ξ (k,j) := by
  let f (u : Cell r w) : Cell (r+4*n+4) w := (⟨2*n+2+u.1.val,by omega⟩, u.2)
  have inj : Function.Injective f := by
    intro u v eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val a))) b
  have adj (d : Gap .fence r w) :
      Across (f d.src) (f d.dst) ∨ Down .fence (f d.src) (f d.dst) := by
    rcases d.follows with ⟨e,h⟩ | ⟨e,h | ⟨h,_⟩⟩
    · left
      refine ⟨Fin.ext (congrArg (2*n+2 + ·) (congrArg Fin.val e)),?_⟩
      simp only [f]
      split_ifs at * <;> omega
    · exact .inr ⟨e,.inl (show 2*n+2+d.src.1.val+1 = 2*n+2+d.dst.1.val by omega)⟩
    · cases h
  let g (d : Gap .fence r w) : Gap .fence (r+4*n+4) w := ⟨_,_,adj d⟩
  have gi : Function.Injective g := by
    rintro ⟨u,v,a⟩ ⟨u',v',b⟩ eq
    obtain ⟨s,t⟩ := Gap.mk.inj eq
    rw [Gap.mk.injEq]
    exact ⟨inj s,inj t⟩
  exact ⟨{ rows := hr
           cols := F₀.cols
           dimensions := by simp
           ξ := F₀.ξ ∘ f
           gap := F₀.gap ∘ g
           crossings := fun u ↦ F₀.crossings _
           split := by simp
           apart := fun _ _ h ↦ F₀.apart (inj.ne h)
           links := fun d ↦ F₀.links (g d)
           fresh := fun d u ↦ F₀.fresh _ _
           separate := fun _ _ h ↦ F₀.separate (gi.ne h) },
    fun i j ↦ ⟨(f (i,j)).1,rfl⟩⟩

private theorem anchoredFences_aux_bound (p : Parameters G) :
    2*((p.v+2)*p.v + 2*((p.v+2)*p.v + (p.v+2)*p.cL)) < p.n ∧ p.s ≤ p.n := by
  have hv : p.s ≤ p.v := by unfold Parameters.v; omega
  have h : 1+p.n₀*(p.v+2*p.m+2*p.f) ≤ p.n := Nat.le_add_right ..
  unfold Parameters.f Parameters.n₀ at h
  constructor <;> nlinarith [Nat.zero_le (p.v*p.m),Nat.zero_le (p.v*p.cL)]

private theorem anchoredFences_aux_endFree (F : Alternating Ξ r w) (k : Fin w) (b : Bool) :
    (anchoredFences_aux_end F b k).1 ∈ Prod.fst '' F.states {u | u.2 = k} := by
  cases b
  · exact ⟨top F k,.inl ⟨(_,k),rfl,List.mem_cons_self⟩,rfl⟩
  · exact ⟨bottom F k,.inl ⟨(_,k),rfl,marking_aux_finish _⟩,rfl⟩

private theorem anchoredFences_aux_with {γ : E → G} (gen : Generating H γ p.n Ω)
    {X : Finset V} (hX : X.card ≤ p.n) (b : Bool) (j : Fin w)
    (all : ∀ i, WithComponent H Ω X (F.ξ (i,j)).start ∧ WithComponent H Ω X (F.ξ (i,j)).finish) :
    WithComponent H Ω X (anchoredFences_aux_end F b j) := by
  cases b
  · exact zeroLabelFenceFromRootedWall_aux_component gen hX (((gen X hX).2.1 _).mpr (anchoredFences_aux_mem gen hX (all _).1))
  · exact (all _).2

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private theorem anchoredFences_aux_obstruct [Fintype V] [Fintype E] (hH : Loopless H) {γ : E → G}
    (gen : Generating H γ p.n Ω) (no : ¬ anchoredFences_aux_conclusion p H γ Ω)
    (anch : anchoredFences_aux_anchor F Ω p.n) {O : Fence.Box} (bad : ¬ Usable p F O) :
    ∃ (b : Bool) (D X : Finset V), D.card ≤ p.m ∧ (D ∪ X).card ≤ p.v ∧ ∀ c k,
      ¬ anchoredFences_aux_good H p (↑D ∪ forbidden F O) (anchoredFences_aux_end F) (anchoredFences_aux_clean F O D) X b c k := by
  have sl := (anchoredFences_aux_order p).1
  have sn := (anchoredFences_aux_bound p).2
  unfold Usable at bad
  obtain ⟨D,hD⟩ := not_forall.mp bad
  obtain ⟨small,h⟩ := not_imp.mp hD
  let Y := (↑D ∪ forbidden F O)
  have fail : ∃ d, ¬ Switch H Y (Set.range (anchoredFences_aux_end F d)) := by
    by_contra! all
    exact h ⟨all true,all false⟩
  obtain ⟨d,fail⟩ := fail
  have mono {X Z : Finset V} (h : Z ⊆ X) (i) (clean : anchoredFences_aux_clean F O D X i) :
      anchoredFences_aux_clean F O D Z i := fun _ hx g ↦ clean _ hx (g.imp_right fun m ↦ h m)
  have safe (b k) (clean : anchoredFences_aux_clean F O D ∅ k) : (anchoredFences_aux_end F b k).1 ∉ Y := by
    obtain ⟨x,hx,e⟩ := anchoredFences_aux_endFree F k b
    rw [← e]
    exact fun g ↦ clean _ hx (.inl g)
  have anchor (b) (Z : Finset V) (sz : Z.card < p.s) :
      ∃ Z' : Finset V, Z ⊆ Z' ∧ Z'.card ≤ 2*p.l+100*p.s ∧
        ∀ i, anchoredFences_aux_clean F O D Z' i → WithComponent H Ω Z (anchoredFences_aux_end F b i) := by
    obtain ⟨T,st,ok⟩ := anch Z (by omega)
    let f (k) := (top F k).1
    refine ⟨Z ∪ T.image f,subset_union_left,(card_union_le _ _).trans ?_,?_⟩
    · have : (T.image f).card ≤ T.card := card_image_le
      omega
    intro i hi
    apply anchoredFences_aux_with (p := p) gen (by omega) b i (ok i ?_)
    intro mem
    exact hi (top F i) (.inl ⟨_,rfl,List.mem_cons_self⟩)
      (.inr (mem_union_right _ (mem_image_of_mem f mem)))
  obtain ⟨X,size,b,ob⟩ := anchoredFences_aux_block hH (p := p) (fun Z sz ↦ gen Z (by omega)) no Y (anchoredFences_aux_end F)
    (anchoredFences_aux_clean F O D) mono safe anchor d fail
  exact ⟨b,D,X,small,(card_union_le _ _).trans (by unfold Parameters.v; omega),ob⟩

private theorem anchoredFences_aux_return [Fintype V] {γ : E → G}
    (gen : Generating H γ p.n Ω) (anch : anchoredFences_aux_anchor F Ω p.n) (wide : 101*p.n < w)
    (b : Bool) (U : Finset V) (size : 2*U.card < p.n) :
    ∃ j k, Reaches H U (anchoredFences_aux_end F b j) (mate (anchoredFences_aux_end F (!b) k)) := by
  obtain ⟨P,ends⟩ := zeroLabelFenceFromRootedWall_aux_menger H (Set.range (anchoredFences_aux_end F b)) (Set.range (mate ∘ anchoredFences_aux_end F (!b)))
    p.n (by
      intro X hx
      obtain ⟨T,st,ok⟩ := anch X hx.le
      obtain ⟨j,_,good⟩ := exists_mem_notMem_of_card_lt_card
        (show T.card < (univ : Finset (Fin w)).card by rw [card_univ,Fintype.card_fin]; omega)
      have s := anchoredFences_aux_with (p := p) gen hx.le b j (ok j good)
      have t := anchoredFences_aux_with (p := p) gen hx.le (!b) j (ok j good)
      exact ⟨_,⟨j,rfl⟩,_,⟨j,rfl⟩,(s _ (((gen X hx.le).2.1 _).mpr (anchoredFences_aux_mem gen hx.le t))).1⟩)
  suffices ∃ i, Survives (P.path i).toWalk U by
    obtain ⟨i,hi⟩ := this
    obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := ends i
    exact ⟨j,k,(P.path i).toWalk,hj.symm,hk.symm,hi⟩
  by_contra! all
  unfold Survives at all
  push Not at all
  choose z hz hU using all
  have inj : Function.Injective z := by
    intro i j eq
    by_contra ne
    exact P.disjoint ne (hz i) (eq.symm ▸ hz j)
  have h := card_le_card_of_injOn (s := univ) (t := U ×ˢ ({1,-1} : Finset ℤˣ))
    z (fun i _ ↦ mem_product.mpr ⟨hU i,by simp [Int.units_eq_one_or (z i).2]⟩) inj.injOn
  rw [card_univ,Fintype.card_fin,card_product] at h
  have : ( {1,-1} : Finset ℤˣ).card ≤ 2 := by decide
  exact (not_le_of_gt size) (h.trans ((Nat.mul_le_mul_left _ this).trans (Nat.mul_comm ..).le))

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private theorem anchoredFences_aux_last {n : ℕ} (B : Fin n → Set V) (hn : 0 < n)
    (disj : Pairwise fun i j ↦ Disjoint (B i) (B j)) (path : Reaches H Y x y) :
    ∃ u, Reaches H (Y ∪ B u) x y ∨
      ∀ i, i ≠ u → ∃ z : State V, z.1 ∈ B i ∧ Reaches H (Y ∪ B u) x z := by
  obtain ⟨M,rfl,rfl,ok⟩ := path
  by_cases all : ∀ i, ∃ k : ℕ, ∃ z : State V, M.verts[k]? = some z ∧ z.1 ∈ B i
  · let k (i) := Nat.find (all i)
    have first (i) : ∃ z : State V, M.verts[k i]? = some z ∧ z.1 ∈ B i := Nat.find_spec (all i)
    obtain ⟨u,_,maxi⟩ := exists_max_image univ k ⟨⟨0,hn⟩,mem_univ _⟩
    refine ⟨u,.inr ?_⟩
    intro i ne
    obtain ⟨z,hz,h⟩ := first i
    have lt : k i < k u := by
      refine lt_of_le_of_ne (maxi i (mem_univ _)) ?_
      intro e
      obtain ⟨z',hz',h'⟩ := first u
      rw [e,hz'] at hz
      cases Option.some.inj hz
      exact Set.disjoint_left.mp (disj ne) h h'
    refine ⟨z,h,⟨M.start,z,M.arcs.take (k i),(zeroLabelFenceFromRootedWall_aux_prefix M hz).1⟩,rfl,rfl,?_⟩
    intro v hv mem
    have taken : v ∈ M.verts.take (k i+1) := by
      simp only [Walk.verts,List.take_succ_cons,List.map_take] at hv ⊢
      exact hv
    have hit := mem.resolve_left (ok v (List.mem_of_mem_take taken))
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp taken
    have l := (List.getElem?_eq_some_iff.mp hj).choose
    rw [List.length_take] at l
    have le := (lt_min_iff.mp l).1
    rw [List.getElem?_take_of_lt le] at hj
    have : k u ≤ j := Nat.find_min' (all u) ⟨v,hj,hit⟩
    omega
  · obtain ⟨i,hi⟩ := not_forall.mp all
    refine ⟨i,.inl ⟨M,rfl,rfl,?_⟩⟩
    intro v hv mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
    exact hi ⟨j,v,hj,mem.resolve_left (ok v hv)⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

/-- Choose the obstructing deletions before selecting the path. A single linkage path
can then avoid their union. If every box is visited, continue from an earlier
box whose column strip survives the deletion for the last box visited. -/
private theorem anchoredFences_aux_many [Fintype V] {γ : E → G} (gen : Generating H γ p.n Ω)
    (anch : anchoredFences_aux_anchor F Ω p.n) (wide : 101*p.n < w)
    {B : Buffers p r} (up : B.upper = p.τ) (lo : B.lower = p.τ)
    {n : ℕ} (hn : n = p.v+2) (O : Fin n → Fence.Box) (valid : ∀ i, (O i).Valid B w)
    (sep : Pairwise fun i j ↦ Disjoint (anchoredFences_aux_strip (O i) r w) (anchoredFences_aux_strip (O j) r w))
    (width : ∀ i, (O i).j₁ ≤ (O i).j₀ + p.cL)
    (b : Bool) (D X : Fin n → Finset V)
    (hs : ∀ i, (D i).card ≤ p.m) (hv : ∀ i, (D i ∪ X i).card ≤ p.v) :
    ∃ i c k, anchoredFences_aux_good H p (↑(D i) ∪ forbidden F (O i)) (anchoredFences_aux_end F)
      (anchoredFences_aux_clean F (O i) (D i)) (X i) b c k := by
  let R := univ.biUnion fun i ↦ D i ∪ X i
  have sr : R.card ≤ (p.v+2)*p.v := by
    simpa [hn] using card_biUnion_le_card_mul univ (fun i ↦ D i ∪ X i) p.v (fun i _ ↦ hv i)
  let A := univ.filter fun k ↦ ¬ zeroLabelFenceFromRootedWall_aux_safe F R {u | u.2 = k}
  have sa : A.card ≤ R.card :=
    anchoredFences_aux_hits F R (fun k ↦ {u | u.2 = k}) (fun _ _ ne ↦ Set.disjoint_left.mpr
      fun _ h g ↦ ne (Eq.trans (Eq.symm h) g))
  let L (i) := univ.filter fun k : Fin w ↦ k.val ∈ Set.Ico (O i).j₀ (O i).j₁
  let T := univ.biUnion L
  have st : T.card ≤ (p.v+2)*p.cL := by
    have size (i) (_ : i ∈ univ) : (L i).card ≤ p.cL := by
      have h : (L i).card ≤ (Ico (O i).j₀ (O i).j₁).card :=
        card_le_card_of_injOn Fin.val (fun _ h ↦ mem_Ico.mpr (mem_filter.mp h).2)
          Fin.val_injective.injOn
      rw [Nat.card_Ico] at h
      have := width i
      omega
    simpa [hn] using card_biUnion_le_card_mul univ L p.cL size
  let f (d) (k) := (anchoredFences_aux_end F d k).1
  let U := R ∪ ((A ∪ T).image (f b) ∪ (A ∪ T).image (f (!b)))
  have bound : 2*U.card < p.n := by
    have s (d) : ((A ∪ T).image (f d)).card ≤ (p.v+2)*p.v + (p.v+2)*p.cL :=
      card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (sa.trans sr) st))
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((card_union_le _ _).trans
      (Nat.add_le_add sr ((card_union_le _ _).trans (Nat.add_le_add (s b) (s (!b)))))))
        (by have := (anchoredFences_aux_bound p).1; omega)
  obtain ⟨j,k,h⟩ := anchoredFences_aux_return (p := p) gen anch wide b U bound
  have sub (i) : (↑(D i ∪ X i : Finset V) : Set V) ⊆ ↑U :=
    by
      change D i ∪ X i ⊆ U
      have h : D i ∪ X i ⊆ R := fun _ g ↦ mem_biUnion.mpr ⟨i,mem_univ _,g⟩
      exact Subset.trans h subset_union_left
  have clean (m) (e : m ∉ A ∪ T) (i) : anchoredFences_aux_clean F (O i) (D i) (X i) m := by
    have free : zeroLabelFenceFromRootedWall_aux_safe F R {u | u.2 = m} := Classical.byContradiction fun bad ↦
      e (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
    have off : Disjoint {u : Cell r w | u.2 = m} ((O i).cells r w) := by
      apply Set.disjoint_left.mpr
      rintro u (a : u.2 = m) ⟨_,hu⟩
      subst m
      exact e (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hu⟩⟩))
    have s : zeroLabelFenceFromRootedWall_aux_safe F (↑(D i ∪ X i : Finset V)) {u | u.2 = m} :=
      fun x hx del ↦ free _ hx (mem_biUnion.mpr ⟨i,mem_univ _,del⟩)
    unfold anchoredFences_aux_clean
    rw [Set.union_right_comm,← coe_union]
    exact anchoredFences_aux_away s off
  have cj := clean j (fun e ↦ anchoredFences_aux_fst h (mem_union_right _
    (mem_union_left _ (mem_image_of_mem (f b) e)) : f b j ∈ U))
  have ck := clean k (fun e ↦ anchoredFences_aux_fst (zeroLabelFenceFromRootedWall_aux_reverse h) (mem_union_right _
    (mem_union_right _ (mem_image_of_mem (f (!b)) e)) : f (!b) k ∈ U))
  have dis : Pairwise fun i m ↦ Disjoint (forbidden F (O i)) (forbidden F (O m)) := by
    intro i m ne
    apply Set.disjoint_left.mpr
    intro v a g
    obtain ⟨x,hx,eqx⟩ := (anchoredFences_aux_contact (F := F) (z := (v,1)) (valid i) a).1
    change x.1 = v at eqx
    subst v
    obtain ⟨y,hy,eq⟩ := (anchoredFences_aux_contact (F := F) (z := (x.1,1)) (valid m) g).1
    obtain ⟨a,ha,s,_,u⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hx
    obtain ⟨c,hc,t,_,v⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hy
    change y.1 = x.1 at eq
    rw [eq] at v
    rw [marking_aux_partition ha hc u v] at s
    exact Set.disjoint_left.mp (sep ne) s t
  obtain ⟨i,path⟩ := anchoredFences_aux_last _ (by omega) dis h
  have incl : (↑(D i) ∪ forbidden F (O i)) ∪ (↑(X i) : Set V) ⊆ ↑U ∪ forbidden F (O i) := by
    rw [Set.union_right_comm,← coe_union]
    exact Set.union_subset_union (sub i) (Set.Subset.refl _)
  refine ⟨i,?_⟩
  rcases path with avoid|before
  · obtain ⟨c,hc⟩ := anchoredFences_aux_continue (valid i) up lo (hs i) (cj i)
      (anchoredFences_aux_shrink avoid incl) (.inr ⟨k,ck i,by cases b <;> simp [anchoredFences_aux_end,mate]⟩)
    exact ⟨c,j,hc⟩
  let E := univ.filter fun m ↦ ¬ zeroLabelFenceFromRootedWall_aux_safe F (↑(D i ∪ X i : Finset V)) (anchoredFences_aux_strip (O m) r w)
  have se : E.card ≤ p.v := (anchoredFences_aux_hits F _ _ sep).trans (hv i)
  obtain ⟨m,_,good⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i E).card < (univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin]
      exact (card_insert_le ..).trans_lt (by omega))
  have ne : m ≠ i := fun e ↦ good (mem_insert.mpr (.inl e))
  have free : zeroLabelFenceFromRootedWall_aux_safe F (↑(D i ∪ X i : Finset V)) (anchoredFences_aux_strip (O m) r w) :=
    Classical.byContradiction fun h ↦ good (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have off := (sep ne).mono_right (show (O i).cells r w ⊆ anchoredFences_aux_strip (O i) r w from fun _ h ↦ h.2)
  obtain ⟨z,hz,pref⟩ := before m ne
  obtain ⟨c,hc⟩ := anchoredFences_aux_continue (valid i) up lo (hs i) (cj i) (anchoredFences_aux_shrink pref incl)
    (.inl ⟨_,valid m,hz,by rw [Set.union_right_comm,← coe_union]; exact anchoredFences_aux_away free off⟩)
  exact ⟨c,j,hc⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

private theorem anchoredFences_aux_boxes [Fintype V] [Fintype E] (hH : Loopless H) {γ : E → G}
    (gen : Generating H γ p.n Ω) (no : ¬ anchoredFences_aux_conclusion p H γ Ω)
    (anch : anchoredFences_aux_anchor F Ω p.n) (wide : 101*p.n < w)
    (B : Buffers p r) (up : B.upper = p.τ) (lo : B.lower = p.τ)
    (rows : 2*p.τ+3*p.cL*p.n₃ ≤ r) (cols : 3*p.cL*p.n₃ ≤ w) :
    ∃ O, UsableBoxes F B O := by
  let O (k : Fin p.n₃) : Fence.Box :=
    let z := 3*p.cL*k.val
    ⟨p.τ+z+p.cL,p.τ+z+2*p.cL,z+p.cL,z+2*p.cL⟩
  have valid (k) : (O k).Valid B w := by
    have h := Nat.mul_le_mul_left (3*p.cL) (show k.val+1 ≤ p.n₃ from k.isLt)
    rw [Nat.mul_succ] at h
    simp only [Fence.Box.Valid,O]
    omega
  have gap (k l : Fin p.n₃) (ne : k ≠ l) :
      3*p.cL*k.val + 3*p.cL ≤ 3*p.cL*l.val ∨ 3*p.cL*l.val + 3*p.cL ≤ 3*p.cL*k.val := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact .inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
    · exact .inr (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
  let T := univ.filter fun i ↦ Usable p F (O i)
  by_cases plenty : p.cN ≤ T.card
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin p.cN) (β := T)
      (by simpa only [Fintype.card_coe,Fintype.card_fin] using plenty)
    refine ⟨fun k ↦ O (f k),?_,fun k ↦ ⟨valid _,(mem_filter.mp (f k).property).2⟩⟩
    constructor <;> intro k l ne <;> apply Set.disjoint_left.mpr <;>
      intro x hx hy <;> have := gap (f k) (f l) (fun e ↦ ne (f.injective (Subtype.ext e))) <;>
      simp only [Set.mem_Ico,O] at hx hy <;> omega
  let I := ↥(Tᶜ : Finset (Fin p.n₃))
  have size : 2*(p.v+2) ≤ Fintype.card I := by
    rw [show Fintype.card I = (Tᶜ : Finset (Fin p.n₃)).card from Fintype.card_coe _,card_compl,
      Fintype.card_fin]
    have e : p.n₃ = p.cN + 2*(12*p.v+12) := rfl
    omega
  have bad (i : I) := anchoredFences_aux_obstruct hH gen no anch (O := O i) (fun e ↦
    (mem_compl.mp i.property) (mem_filter.mpr ⟨mem_univ _,e⟩))
  choose d D X hd hv ob using bad
  obtain ⟨b,_,big⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun i (_ : i ∈ univ) ↦ mem_univ (d i)) ⟨false,mem_univ _⟩
    (show (univ : Finset Bool).card * (p.v+2) ≤ (univ : Finset I).card by simpa using size)
  let S := univ.filter fun i ↦ d i = b
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (p.v+2)) (β := S)
    (by simpa only [Fintype.card_fin,Fintype.card_coe] using big)
  let a (i) : I := (f i).val
  let g (i) := (a i).val
  have sep : Pairwise fun i j ↦ Disjoint (anchoredFences_aux_strip (O (g i)) r w) (anchoredFences_aux_strip (O (g j)) r w) := by
    intro i j ne
    have := gap (g i) (g j) (fun e ↦ ne (f.injective (Subtype.ext (Subtype.ext e))))
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [anchoredFences_aux_strip,Set.mem_ofPred_eq,Set.mem_Ico,O] at hx hy
    omega
  obtain ⟨i,c,k,good⟩ := anchoredFences_aux_many gen anch wide up lo rfl (O ∘ g) (fun _ ↦ valid _) sep
    (by intro i; simp only [Function.comp_apply,O]; omega) b (D ∘ a) (X ∘ a)
    (fun _ ↦ hd _) (fun _ ↦ hv _)
  have eq : d (a i) = b := (mem_filter.mp (f i).property).2
  rw [← eq] at good
  exact (ob (a i) c k good).elim

end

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
  have rows : p.r₃ = 2*p.τ+3*p.cL*p.n₃ := by
    unfold Parameters.r₃ Parameters.a₃
    have e : 2*p.τ+3*p.cL*p.n₃ = 2*(p.τ+3*(50*(p.m+p.jStar+2))*p.n₃) := by
      unfold Parameters.cL; ring
    rw [e]; omega
  have wide : 101*p.n+1 ≤ p.w₃ := le_max_left _ _
  have cols : 3*p.cL*p.n₃ ≤ p.w₃ := le_max_right _ _
  have pos : 0 < p.cL := by unfold Parameters.cL; omega
  have inner : 2*p.τ < p.r₃ := by
    have : 0 < p.n₃ := by unfold Parameters.n₃ Parameters.n₀; omega
    rw [rows]
    exact Nat.lt_add_of_pos_right (by positivity)
  have room : p.cL ≤ p.τ := by unfold Parameters.τ; omega
  obtain ⟨F₁,copy⟩ := anchoredFences_aux_crop p.n F₀ (by omega)
  obtain ⟨j,φ,F,pot,trim,zero⟩ := thinningToLabelZero p.size H hH γ Ξ p.r₃ p.w₃ p.w₃'
    (by omega) (by unfold Parameters.w₃' Parameters.r₃; rw [show 2*(2*p.a₃) = 4*p.a₃ by omega]) F₁
  have anch : anchoredFences_aux_anchor F Ω p.n := anchoredFences_aux_inherit hends j.toEmbedding (by
    intro i k
    rw [trim.1]
    exact copy i (j k))
  let B : Buffers p p.r₃ := ⟨p.τ,p.τ,room,room,by omega⟩
  have gen := ((shifts p.size H hH γ φ pot).2.2.2.2 _ _).mp hΩ
  have nail : NailProperty F B Ω p.P := by
    intro X hX
    have sn := (anchoredFences_aux_bound p).2
    have hn : X.card ≤ p.n := hX.trans (le_trans (show p.P ≤ p.s by unfold Parameters.s; omega) sn)
    obtain ⟨T,st,ok⟩ := anch X hn
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < (Finset.univ : Finset (Fin p.w₃)).card by
        rw [Finset.card_univ,Fintype.card_fin]; omega)
    let i : Fin p.r₃ := ⟨p.τ,by omega⟩
    refine ⟨(i,k),⟨le_rfl,show p.τ+p.τ < p.r₃ by omega⟩,.inl ?_⟩
    exact zeroLabelFenceFromRootedWall_aux_component gen hn (anchoredFences_aux_mem hΩ hn (ok k hk i).1)
  by_contra no
  obtain ⟨O,hO⟩ := anchoredFences_aux_boxes hH hΩ no anch wide B rfl rfl rows.ge cols
  exact no ⟨φ,Ξ,_,_,F,B,O,pot,zero,nail,hO⟩

end GroupOptimization.DeltaModularIP
end
