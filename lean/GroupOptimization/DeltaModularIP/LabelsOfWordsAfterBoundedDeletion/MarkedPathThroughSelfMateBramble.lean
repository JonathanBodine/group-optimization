import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MateOrbitsHelpers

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

private lemma markedPathThroughSelfMateBramble_aux_strong (hH : Loopless H)
    {X : Finset V} {U : Set (State V)} (h : StrongComponent (delete H X) U) :
    BrambleWall.SimpleIsStronglyConnectedSet (Flow.directed (rounding_aux_dart hH))
      (rounding_aux_set U) := by
  have code (x) (hx : x ∈ U) : rounding_aux_code x ∈ rounding_aux_set U :=
    Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hx)
  constructor
  · obtain ⟨x,hx,_⟩ := h
    exact ⟨_,code x hx⟩
  intro x hx y hy
  obtain ⟨P,sub,hp,hq⟩ := mateOrbits_aux_path h
    ((rounding_aux_mem _ _).mp hx) ((rounding_aux_mem _ _).mp hy)
  let v := fun i ↦ rounding_aux_code (P.vertex i)
  have hc : (List.ofFn v).IsChain (Flow.directed (rounding_aux_dart hH)).Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    refine ⟨P.edge ⟨i,by omega⟩, (rounding_aux_goes hH _ _ _).mpr ?_⟩
    simp only [v, Equiv.symm_apply_apply]
    exact (P.inside.2 ⟨i,by omega⟩).2.2
  let Q : DirectedPaths.DirPath (Flow.directed (rounding_aux_dart hH)) :=
    ⟨⟨List.ofFn v,by simp,hc⟩, List.nodup_ofFn.mpr (rounding_aux_code.injective.comp P.simple)⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · have e : Q.start = rounding_aux_code P.first := List.head_ofFn Q.nonempty
    rw [e,hp,Equiv.apply_symm_apply]
  · have e : Q.finish = rounding_aux_code P.last := List.getLast_ofFn Q.nonempty
    rw [e,hq,Equiv.apply_symm_apply]
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact code _ (sub (Set.mem_range_self i))

private lemma markedPathThroughSelfMateBramble_aux_stable {U : Set (State V)}
    (h : U = mates U) (x : Flow.State V) (hx : x ∈ rounding_aux_set U) :
    Flow.mate x ∈ rounding_aux_set U := by
  rw [rounding_aux_mem, rounding_aux_back, h]
  exact ⟨_,(rounding_aux_mem _ _).mp hx,rfl⟩

private lemma markedPathThroughSelfMateBramble_aux_safe {X Y : Finset V}
    {U : Set (State V)} (hs : StrongComponent (delete H Y) U)
    (hd : Disjoint (Flow.sites (rounding_aux_set U)) X)
    {x y : State V} (hx : x ∈ U) (hy : y ∈ U) :
    linkingMarks_aux_reach (delete H X) x y := by
  obtain ⟨P,sub,hp,hq⟩ := mateOrbits_aux_path hs hx hy
  have free (z : State V) (hz : z ∈ P.states) : z.1 ∉ X :=
    Finset.disjoint_left.mp hd (Finset.mem_image_of_mem Prod.fst
      (show rounding_aux_code z ∈ rounding_aux_set U from
        Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr (sub hz))))
  exact ⟨P.toWalk, ⟨fun _ h ↦ free _ h, fun i ↦
    ⟨free _ (Set.mem_range_self _),free _ (Set.mem_range_self _),(P.inside.2 i).2.2⟩⟩,hp,hq⟩

private lemma markedPathThroughSelfMateBramble_aux_between (hH : Loopless H)
    {X : Finset V} {U : Set (State V)} (hs : StrongComponent (delete H X) U)
    {L : List (Flow.State V)} (hc : L.IsChain (Flow.directed (rounding_aux_dart hH)).Adj)
    (ne : L ≠ []) (safe : ∀ x ∈ L, x.1 ∉ X)
    (a : L.head ne ∈ rounding_aux_set U) (b : L.getLast ne ∈ rounding_aux_set U) :
    ∀ x ∈ L, x ∈ rounding_aux_set U := by
  let v := L.map rounding_aux_code.symm
  have nv : v ≠ [] := by simpa [v] using ne
  have hv : v.IsChain (linkingMarks_aux_graph (delete H X)).Adj := by
    apply (List.isChain_map _).mpr
    apply hc.imp_of_mem_imp
    rintro x y hx hy ⟨e,he⟩
    exact ⟨e,safe _ hx,safe _ hy,(rounding_aux_goes hH e x y).mp he⟩
  let W : DirectedPaths.DirWalk (linkingMarks_aux_graph (delete H X)) := ⟨v,nv,hv⟩
  have sub (z) (hz : z ∈ W.verts) : z ∈ (delete H X).states := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact safe _ hx
  have ha : W.start ∈ U := by
    rw [show W.start = rounding_aux_code.symm (L.head ne) from List.head_map nv]
    exact (rounding_aux_mem _ _).mp a
  have hb : W.finish ∈ U := by
    rw [show W.finish = rounding_aux_code.symm (L.getLast ne) from List.getLast_map nv]
    exact (rounding_aux_mem _ _).mp b
  intro x hx
  exact (rounding_aux_mem _ _).mpr (mateOrbits_aux_between hs W sub ha hb _
    (List.mem_map_of_mem hx))

open private Flow.MarkIntervals.divide Flow.MarkIntervals.charge from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

private lemma markedPathThroughSelfMateBramble_aux_select (hH : Loopless H)
    (Ω : Finset V → Set (State V)) {B : Finset (Finset (Flow.State V))}
    (hs : ∀ X : Finset V, X.card ≤ d → StrongComponent (delete H X) (Ω X))
    (meet : ∀ X : Finset V, X.card ≤ d → ∀ U ∈ B, Disjoint (Flow.sites U) X →
      U ⊆ rounding_aux_set (Ω X)) (n : ℕ) {L : List (Flow.State V)}
    (trail : Flow.Trail (rounding_aux_dart hH) Finset.univ L)
    (rich : Flow.Eludes (Flow.touched B L) (2*n*(d+1))) :
    ∃ A ⊆ Flow.used L, A.card = n ∧ ∀ X : Finset V, X.card ≤ d →
      (A \ Flow.sites (rounding_aux_set (Ω X))).card ≤ (Flow.used L ∩ X).card := by
  induction n generalizing L with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ n ih =>
    rw [show 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) by ring] at rich
    obtain ⟨U,Z,rfl,left,rest⟩ := Flow.cut_eludes rich
    obtain ⟨V',W,rfl,right,tail⟩ := Flow.cut_eludes rest
    rw [← List.append_assoc] at trail ⊢
    obtain ⟨pair,suffix,dis⟩ := Flow.MarkIntervals.divide trail
    obtain ⟨A,sub,card,bound⟩ := ih suffix tail
    cases V' with
    | nil =>
      obtain ⟨T,mem,_⟩ := right ∅ (by simp)
      obtain ⟨x,hx,_⟩ := (Finset.mem_filter.mp mem).2
      simp at hx
    | cons m R =>
      have mem : m.1 ∈ Flow.used (U ++ m :: R) := Flow.MarkIntervals.used_mem (by simp)
      have fresh : m.1 ∉ A := fun hm ↦ Finset.disjoint_left.mp dis mem (sub hm)
      have union : Flow.used ((U ++ m :: R) ++ W) =
          Flow.used (U ++ m :: R) ∪ Flow.used W := by simp [Flow.used]
      rw [union]
      refine ⟨insert m.1 A, Finset.insert_subset (Finset.mem_union_left _ mem)
        (sub.trans Finset.subset_union_right),by rw [Finset.card_insert_of_notMem fresh,card],?_⟩
      intro X size
      apply Flow.MarkIntervals.charge dis (bound X size)
      intro free
      have hits (L : List (Flow.State V)) (h : Flow.Eludes (Flow.touched B L) d) :
          Flow.Meets L (rounding_aux_set (Ω X)) := by
        obtain ⟨T,ht,hd⟩ := h X size
        obtain ⟨hb,x,hx,hxt⟩ := Finset.mem_filter.mp ht
        exact ⟨x,hx,meet X size T hb hd hxt⟩
      apply Finset.mem_image_of_mem Prod.fst
      obtain ⟨u,hu,start⟩ := hits _ left
      obtain ⟨w,hw,stop⟩ := hits _ right
      rcases List.mem_cons.mp hw with rfl | hw
      · exact stop
      obtain ⟨a,b,rfl⟩ := List.append_of_mem hu
      obtain ⟨c,e,rfl⟩ := List.append_of_mem hw
      let K := (u :: b ++ m :: c) ++ [w]
      have subK : K <:+: ((a ++ u :: b) ++ m :: (c ++ w :: e)) :=
        ⟨a,e,by simp [K]⟩
      exact markedPathThroughSelfMateBramble_aux_between hH (hs X size)
        (pair.1.infix subK) (by simp [K])
        (fun x hx ↦ Finset.disjoint_left.mp free (Flow.MarkIntervals.used_mem (subK.subset hx)))
        (by simpa [K] using start) (by simpa [K] using stop) m (by simp [K])

/-- Lemma K.12 (A marked path through a self-mate bramble). For d ≥ 1 and
F ≥ 2(q + 1)d(d + 1), nested nonempty self-mate strong components for all deletions
of size at most 2F give a mate-free path with d marks satisfying (M) for those components. -/
theorem markedPathThroughSelfMateBramble (H : SignedGraph V E) (hH : Loopless H)
    (hq : H.PackingAtMost q) (d F : ℕ) (hd : 1 ≤ d) (hF : 2 * (q + 1) * d * (d + 1) ≤ F)
    (Ω : Finset V → Set (State V))
    (hΩ : ∀ X : Finset V, X.card ≤ 2 * F →
      (Ω X).Nonempty ∧ StrongComponent (delete H X) (Ω X) ∧ Ω X = mates (Ω X))
    (hnest : ∀ X Y : Finset V, X ⊆ Y → Y.card ≤ 2 * F → Ω Y ⊆ Ω X) :
    ∃ (M : Path (cover H)) (A : Finset V), MarkedPath H q d A Ω M := by
  have dF : d ≤ F := by
    have h1 : 1 ≤ 2*(q+1) := by omega
    exact (Nat.le_mul_of_pos_left d h1).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < d+1)).trans hF)
  let B := Finset.univ.filter fun T ↦ ∃ Y : Finset V, Y.card ≤ F ∧ T = rounding_aux_set (Ω Y)
  have family (T) : T ∈ B ↔ ∃ Y : Finset V, Y.card ≤ F ∧ T = rounding_aux_set (Ω Y) := by
    simp [B]
  have cluster : Flow.Cluster (rounding_aux_dart hH) Finset.univ B := by
    constructor
    · intro T ht
      obtain ⟨Y,hy,rfl⟩ := (family T).mp ht
      exact markedPathThroughSelfMateBramble_aux_strong hH (hΩ Y (by omega)).2.1
    · exact fun _ _ ↦ Finset.subset_univ _
    · intro T ht
      obtain ⟨Y,hy,rfl⟩ := (family T).mp ht
      exact markedPathThroughSelfMateBramble_aux_stable (hΩ Y (by omega)).2.2
  have high : Flow.Eludes B ((q+1)*(2*d*(d+1))) := by
    intro X hx
    rw [show (q+1)*(2*d*(d+1)) = 2*(q+1)*d*(d+1) by ring] at hx
    refine ⟨_,(family _).mpr ⟨X,hx.trans hF,rfl⟩,Finset.disjoint_left.mpr ?_⟩
    intro v hv
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hv
    exact mateOrbits_aux_subset (hΩ X (by omega)).2.1 ((rounding_aux_mem _ _).mp hx')
  have meet (X : Finset V) (hx : X.card ≤ d) (U) (hu : U ∈ B)
      (dis : Disjoint (Flow.sites U) X) : U ⊆ rounding_aux_set (Ω X) := by
    obtain ⟨Y,hy,rfl⟩ := (family _).mp hu
    have le : (X ∪ Y).card ≤ 2*F := (Finset.card_union_le X Y).trans (by omega)
    obtain ⟨w,hw⟩ := (hΩ _ le).1
    have a := hnest X _ Finset.subset_union_left le hw
    have b := hnest Y _ Finset.subset_union_right le hw
    intro x h
    have e := (rounding_aux_mem _ _).mp h
    apply (rounding_aux_mem _ _).mpr
    apply (mateOrbits_aux_class (hΩ X (by omega)).2.1 a _).mpr
    have c := hΩ Y (by omega)
    exact ⟨markedPathThroughSelfMateBramble_aux_safe c.2.1 dis b e,
      markedPathThroughSelfMateBramble_aux_safe c.2.1 dis e b⟩
  obtain ⟨L,trail,rich⟩ := Flow.denseTrail _ _ B q _ cluster
    ((rounding_aux_pack hH hq).mono (Finset.subset_univ _)) high
  obtain ⟨A,sub,card,bound⟩ := markedPathThroughSelfMateBramble_aux_select hH Ω
    (fun X hx ↦ (hΩ X (by omega)).2.1) meet d trail rich
  have ne : L ≠ [] := by
    rintro rfl
    have h := Finset.card_le_card sub
    simp [Flow.used,card] at h
    omega
  let l := L.map rounding_aux_code.symm
  have hn : l ≠ [] := by simpa [l] using ne
  have hc : l.IsChain (linkingMarks_aux_graph (cover H)).Adj := by
    apply (List.isChain_map _).mpr
    apply trail.1.imp
    rintro x y ⟨e,he⟩
    exact ⟨e,(rounding_aux_goes hH e x y).mp he⟩
  have nd : (l.map Prod.fst).Nodup := by
    unfold l
    rw [List.map_map]
    exact trail.2.1
  let Q : DirectedPaths.DirPath (linkingMarks_aux_graph (cover H)) :=
    ⟨⟨l,hn,hc⟩,nd.of_map _⟩
  obtain ⟨M,_,_,hv⟩ := linkingMarks_aux_path Q (fun _ _ ↦ Set.mem_univ _)
  refine ⟨M,A,hH,hq,?_,card,?_,?_⟩
  · intro x hx y hy
    exact List.inj_on_of_nodup_map nd ((hv x).mp hx) ((hv y).mp hy)
  · intro v hv'
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hv'))
    exact ⟨rounding_aux_code.symm x,(hv _).mpr (List.mem_map_of_mem hx),rfl⟩
  · intro X hx
    obtain ⟨non,hs,self⟩ := hΩ X (by omega)
    refine ⟨non,mateOrbits_aux_subset hs,?_⟩
    have good {v} (hv : v ∈ Flow.sites (rounding_aux_set (Ω X))) : Good H X (Ω X) v := by
      have mem (ε : ℤˣ) : (v,ε) ∈ Ω X := by
        have a := Flow.stable_full (x := rounding_aux_code (v,ε))
          (markedPathThroughSelfMateBramble_aux_stable self) hv
        simpa only [Equiv.symm_apply_apply] using (rounding_aux_mem _ _).mp a
      exact ⟨mateOrbits_aux_subset hs (mem 1),
        fun ε y hy ↦ (mateOrbits_aux_class hs (mem ε) y).mp hy⟩
    have le := (bound X hx.le).trans (Finset.card_le_card Finset.inter_subset_right)
    have sub' : (A.filter fun v ↦ ¬ Good H X (Ω X) v) ⊆ A \ Flow.sites (rounding_aux_set (Ω X)) :=
      fun _ h ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1,
        fun a ↦ (Finset.mem_filter.mp h).2 (good a)⟩
    have := (Finset.card_le_card sub').trans le
    have := Finset.card_filter_add_card_filter_not (s := A) (Good H X (Ω X))
    omega

end
end GroupOptimization.DeltaModularIP.Words
end
