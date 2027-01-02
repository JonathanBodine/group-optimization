import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.AlternatingTrailSignProduct
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.DisjointWitnesses
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.OrderlyContactsHelpers
import GroupOptimization.DeltaModularIP.Shared.Piercing.Two

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

variable {C : (underlying H').ConnectedComponent}

variable {C : (underlying H').ConnectedComponent}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

section

open scoped Classical

omit [Fintype E] [Fintype V] [DecidableEq V]

private theorem orderlyContacts_aux_split {A : Type} (H : SignedGraph V E)
    (D : GainMultidigraph V A Unit) (f : A → E) {x : V} (L : List A)
    (hw : Follows D x L x) (nd : (L.map f).Nodup)
    (join : ∀ e ∈ L, H.Joins (f e) (D.tail e) (D.head e))
    (neg : (L.map (H.σ ∘ f)).prod = -1) :
    ∃ Z : H.Cycle, Z.Unbalanced ∧ ∀ i, Z.edge i ∈ L.map f := by
  by_cases hd : (L.map D.tail).Nodup
  · have pos : 0 < L.length := by
      by_contra! h
      simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)] at neg
    have idx := WalkIndices.endpoints hw
    let Z : H.Cycle := {
      length := L.length
      positive := pos
      vertex := ⟨_,WalkIndices.injective _ hd⟩
      edge := ⟨_,WalkIndices.injective _ nd⟩
      follows := by
        intro i
        have nxt : D.head (L.get i) = D.tail (L.get (SignedGraph.next i)) := by
          by_cases h : i.val + 1 < L.length
          · exact (idx i).2.1 _ (Nat.mod_eq_of_lt h).symm
          have hh : i.val + 1 = L.length := by omega
          exact ((idx i).2.2 hh).trans ((idx _).1 (by simp [SignedGraph.next,hh])).symm
        have hn := join _ (List.get_mem L i)
        rw [nxt] at hn
        exact hn }
    refine ⟨Z,?_,fun i ↦ List.mem_map.mpr ⟨_,List.get_mem L i,rfl⟩⟩
    exact (Fin.prod_univ_fun_getElem L (H.σ ∘ f)).trans neg
  obtain ⟨P,e,M,g,Q,rfl,eq⟩ := GainGraphs.duplicate_tails L hd
  obtain ⟨y,hp,he,hr⟩ := (follows_append _ _).mp hw
  obtain ⟨z,hm,hg⟩ := (follows_append _ _).mp hr
  have hq : D.tail g = z ∧ Follows D (D.head g) Q x := hg
  obtain rfl : y = z := he.symm.trans (eq.trans hq.1)
  have sub₁ : (e::M).Sublist (P ++ e :: (M ++ g :: Q)) :=
    (List.Sublist.cons_cons _ (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
  have sub₂ : (P ++ g :: Q).Sublist (P ++ e :: (M ++ g :: Q)) :=
    ((List.sublist_append_right _ _).cons _).append_left _
  rcases Int.units_eq_one_or ((e::M).map (H.σ ∘ f)).prod with h|h
  · have sign : ((P ++ g::Q).map (H.σ ∘ f)).prod = -1 := by
      rw [← neg,show (P ++ e :: (M ++ g::Q)) = P ++ (e::M) ++ (g::Q) by simp]
      simp only [List.map_append,List.prod_append,h,mul_one]
    obtain ⟨Z,hz,sub⟩ := orderlyContacts_aux_split H D f (P ++ g::Q)
      ((follows_append _ _).mpr ⟨_,hp,hg⟩) (nd.sublist (sub₂.map f))
      (fun _ h ↦ join _ (sub₂.subset h)) sign
    exact ⟨Z,hz,fun i ↦ (sub₂.map f).subset (sub i)⟩
  obtain ⟨Z,hz,sub⟩ := orderlyContacts_aux_split H D f (e::M) (x := y) ⟨he,hm⟩
    (nd.sublist (sub₁.map f)) (fun _ h ↦ join _ (sub₁.subset h)) h
  exact ⟨Z,hz,fun i ↦ (sub₁.map f).subset (sub i)⟩
termination_by L.length
decreasing_by
  all_goals subst_vars; simp
  omega

private def orderlyContacts_aux_graph (V E : Type) : GainMultidigraph V (E × V × V) Unit where
  tail e := e.2.1
  head e := e.2.2
  gain _ := ()

private def orderlyContacts_aux_walk (H : SignedGraph V E) (x y : V) (F : Finset E) :=
  ∃ L : List (E × V × V), Follows (orderlyContacts_aux_graph V E) x L y ∧
    (L.map Prod.fst).Nodup ∧ (L.map Prod.fst).toFinset = F ∧
    ∀ e ∈ L, H.Joins e.1 e.2.1 e.2.2

private theorem orderlyContacts_aux_append {H : SignedGraph V E} {x y z} {F G : Finset E}
    (h : orderlyContacts_aux_walk H x y F) (k : orderlyContacts_aux_walk H y z G)
    (d : Disjoint F G) : orderlyContacts_aux_walk H x z (F ∪ G) := by
  obtain ⟨L,hl,nd,rfl,join⟩ := h
  obtain ⟨M,hm,nd',rfl,join'⟩ := k
  refine ⟨L ++ M,(follows_append _ _).mpr ⟨y,hl,hm⟩,?_,by simp,fun e he ↦ ?_⟩
  · rw [List.map_append]
    exact nd.append nd' fun _ a b ↦ disjoint_left.mp d
      (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b)
  exact (List.mem_append.mp he).elim (join e) (join' e)

private theorem orderlyContacts_aux_negative {H : SignedGraph V E} {x} {F : Finset E}
    (h : orderlyContacts_aux_walk H x x F) (neg : ∏ e ∈ F, H.σ e = -1) :
    ∃ Z : H.Cycle, Z.Unbalanced ∧ Set.range Z.edge ⊆ (F : Set E) := by
  obtain ⟨L,hl,nd,rfl,join⟩ := h
  rw [List.prod_toFinset _ nd,List.map_map] at neg
  obtain ⟨Z,hz,sub⟩ := orderlyContacts_aux_split H _ Prod.fst L hl nd join neg
  exact ⟨Z,hz,by rintro _ ⟨i,rfl⟩; exact List.mem_toFinset.mpr (sub i)⟩

private theorem orderlyContacts_aux_piece (τ : EulerTour H' C) (i j : Fin τ.n) (h : i ≤ j) :
    let F := (Ioc i j).map τ.e
    orderlyContacts_aux_walk H' (τ.v i) (τ.v j) F ∧
    orderlyContacts_aux_walk H' (τ.v j) (τ.v i) F ∧
    (F : Set E) ⊆ internalEdges τ (Set.Icc i j) := by
  by_cases he : i = j
  · subst j
    simp only [Ioc_self,map_empty,coe_empty,Set.empty_subset,and_true,and_self]
    exact ⟨[],rfl,by simp,rfl,by simp⟩
  let k : Fin τ.n := ⟨j.val-1,by omega⟩
  have hk : k.val + 1 = j.val := by dsimp [k]; omega
  have hs := τ.step k
  dsimp only at hs
  rw [alternatingTrailSignProduct_aux_next hk] at hs
  simp only [SignedGraph.CoverArc,SignedGraph.mate,Prod.mk.injEq] at hs
  have h₁ : H'.Joins (τ.e j) (τ.v k) (τ.v j) := by unfold SignedGraph.Joins; grind
  have h₂ : H'.Joins (τ.e j) (τ.v j) (τ.v k) := Or.symm h₁
  have single {x y} (h : H'.Joins (τ.e j) x y) :
      orderlyContacts_aux_walk H' x y {τ.e j} := ⟨[(τ.e j,x,y)],⟨rfl,rfl⟩,by simp,by simp,by simpa⟩
  have hset : Ioc i j = insert j (Ioc i k) := by
    ext; simp only [mem_insert,mem_Ioc]; omega
  have dj : Disjoint {τ.e j} ((Ioc i k).map τ.e) := by simp; omega
  obtain ⟨l,r,sub⟩ := orderlyContacts_aux_piece τ i k (by omega)
  dsimp only
  rw [hset,map_insert,← singleton_union]
  refine ⟨by rw [union_comm]; exact orderlyContacts_aux_append l (single h₁) dj.symm,
    orderlyContacts_aux_append (single h₂) r dj, ?_⟩
  intro e he
  rcases mem_union.mp he with he|he
  · exact ⟨k,⟨by omega,by omega⟩,by rw [alternatingTrailSignProduct_aux_next hk]; exact ⟨h,le_rfl⟩,
      by rw [alternatingTrailSignProduct_aux_next hk]; omega,
      by rw [alternatingTrailSignProduct_aux_next hk]; exact mem_singleton.mp he⟩
  obtain ⟨p,hp,hq,lt,rfl⟩ := sub he
  exact ⟨p,⟨hp.1,hp.2.trans (by omega)⟩,⟨hq.1,hq.2.trans (by omega)⟩,lt,rfl⟩
termination_by j.val
decreasing_by omega

end

private theorem orderlyContacts_aux_badSign (a b c d : ℤˣ) (h : ¬ (a = c ↔ b = d)) :
    a*b*(c*d) = -1 := by
  by_cases p : a = c
  · have q : b ≠ d := fun q ↦ h (iff_of_true p q)
    rw [disjointWitnesses_aux_opposite _ _ q, ← p, mul_neg, mul_neg, Int.units_mul_self]
  have q : b = d := by tauto
  rw [disjointWitnesses_aux_opposite _ _ p, ← q, neg_mul, mul_neg, Int.units_mul_self]

private theorem orderlyContacts_aux_offense (hH : Loopless H') (τ : EulerTour H' C)
    {S T : Set (Fin τ.n)} (hs : S.OrdConnected) (ht : T.OrdConnected)
    (inj : Set.InjOn τ.v S) (hd : Disjoint S T)
    {x y z w} (h : OffendingPair τ S T x y z w) :
    Witness τ (Set.Icc x z ∪ Set.uIcc y w) := by
  classical
  obtain ⟨⟨hx,hy,_,p⟩,⟨hz,hw,_,q⟩,lt,bad⟩ := h
  have ne : y ≠ w := by
    intro eq
    exact lt.ne (inj hx hz (p.trans (eq ▸ q.symm)))
  have dj := hd.mono (hs.out hx hz) (ht.uIcc_subset hy hw)
  refine ⟨_,_,Set.nonempty_Icc.mpr lt.le,Set.ordConnected_Icc,Set.ordConnected_uIcc,
    dj,rfl,?_⟩
  dsimp only
  obtain ⟨f,_,sub⟩ := orderlyContacts_aux_piece τ x z lt.le
  have prod (i j) (h : i < j) : ∏ e ∈ (Ioc i j).map τ.e, H'.σ e = τ.d i * τ.d j := by
    rw [prod_map]
    exact alternatingTrailSignProduct H' hH _ i j h
  have sep {i j} (d : Disjoint (Set.Icc x z) (Set.Icc i j)) :
      Disjoint ((Ioc x z).map τ.e) ((Ioc i j).map τ.e) :=
    (disjoint_map _).mpr (disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp d
      ⟨(mem_Ioc.mp a).1.le,(mem_Ioc.mp a).2⟩ ⟨(mem_Ioc.mp b).1.le,(mem_Ioc.mp b).2⟩)
  have incl (i j) (s : ((Ioc i j).map τ.e : Set E) ⊆ internalEdges τ (Set.Icc i j)) :
      (↑((Ioc x z).map τ.e ∪ (Ioc i j).map τ.e) : Set E) ⊆
        internalEdges τ (Set.Icc x z) ∪ internalEdges τ (Set.Icc i j) := by
    rw [coe_union]; exact Set.union_subset_union sub s
  rcases bad with bad|⟨a,b,h⟩|⟨a,b,h⟩
  · right
    rw [p,q] at f
    have sign := orderlyContacts_aux_badSign _ _ _ _ bad
    rcases lt_or_gt_of_ne ne with h|h
    · rw [Set.uIcc_of_le h.le] at dj ⊢
      obtain ⟨_,r,s⟩ := orderlyContacts_aux_piece τ y w h.le
      obtain ⟨Z,hz,sub⟩ := orderlyContacts_aux_negative (orderlyContacts_aux_append f r (sep dj))
        (by rw [prod_union (sep dj),prod _ _ lt,prod _ _ h,sign])
      exact ⟨Z,hz,sub.trans (incl _ _ s)⟩
    rw [Set.uIcc_of_ge h.le] at dj ⊢
    obtain ⟨r,_,s⟩ := orderlyContacts_aux_piece τ w y h.le
    obtain ⟨Z,hz,sub⟩ := orderlyContacts_aux_negative (orderlyContacts_aux_append f r (sep dj))
      (by rw [prod_union (sep dj),prod _ _ lt,prod _ _ h,mul_comm (τ.d w),sign])
    exact ⟨Z,hz,sub.trans (incl _ _ s)⟩
  · rw [Set.uIcc_of_ge h.le] at dj ⊢
    exact Or.inl ⟨_,disjointWitnesses_aux_word τ lt h dj (.inl ⟨p,q,a,b⟩),
      incl _ _ (orderlyContacts_aux_piece τ _ _ h.le).2.2⟩
  rw [Set.uIcc_of_le h.le] at dj ⊢
  exact Or.inl ⟨_,disjointWitnesses_aux_word τ lt h dj (.inr ⟨p,q,a,b⟩),
    incl _ _ (orderlyContacts_aux_piece τ _ _ h.le).2.2⟩

private theorem orderlyContacts_aux_repetition (hH : Loopless H') (τ : EulerTour H' C)
    {i j} (h : i < j) (v : τ.v i = τ.v j) : Witness τ (Set.Icc i j) := by
  classical
  refine ⟨Set.Icc i j,∅,Set.nonempty_Icc.mpr h.le,Set.ordConnected_Icc,
    Set.ordConnected_empty,disjoint_bot_right,by simp,?_⟩
  obtain ⟨w,_,sub⟩ := orderlyContacts_aux_piece τ i j h.le
  by_cases eq : τ.d i = τ.d j
  · left
    refine ⟨_,⟨⟨_,mem_map.mpr ⟨_,mem_Ioc.mpr ⟨h,le_rfl⟩,rfl⟩⟩,fun x ↦ ?_⟩,
      sub.trans Set.subset_union_left⟩
    rw [alternatingEulerTours_aux_sum τ x _ _ h.le,v,eq,sub_self]
  right
  rw [v] at w
  obtain ⟨Z,hz,s⟩ := orderlyContacts_aux_negative w (by
    rw [prod_map,alternatingTrailSignProduct H' hH _ _ _ h,
      disjointWitnesses_aux_opposite _ _ eq,mul_neg,Int.units_mul_self])
  exact ⟨_,hz,s.trans (sub.trans Set.subset_union_left)⟩

private theorem orderlyContacts_aux_pack (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    {A : Type} (D : Finset A) (F : A → Set (Fin τ.n)) (hw : ∀ i ∈ D, Witness τ (F i))
    (hd : (D : Set A).Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    D.card < cWit a q b := by
  classical
  have inj : Set.InjOn F D := by
    intro i hi j hj eq
    by_contra ne
    have d := hd hi hj ne
    obtain ⟨I,J,⟨x,hx⟩,_,_,_,h,_⟩ := hw i hi
    have hm : x ∈ F i := h.symm ▸ Or.inl hx
    exact Set.disjoint_left.mp d hm (eq ▸ hm)
  rw [← card_image_of_injOn inj]
  apply disjointWitnesses hH τ
  · intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    exact hw i hi
  intro X hX Y hY ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hY
  exact hd hi hj (fun h ↦ ne (congrArg F h))

private theorem orderlyContacts_aux_initial (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    {𝓣} (ht : InitialTracks τ 𝓣) : 𝓣.card ≤ 2 * cWit a q b + 1 := by
  classical
  obtain ⟨ht,R,_,hr,_,same⟩ := ht
  choose x lt eq dis using fun r : R ↦ hr _ r.property
  let F (r : R) := Set.Icc (x r) r.val
  have sep (i j : R) (h : i.val < j.val) : Disjoint (F i) (F j) := by
    have p : i.val < x j := lt_of_not_ge fun he ↦
      Set.disjoint_left.mp (dis j) ⟨he,h⟩ i.property
    exact Set.disjoint_left.mpr fun _ hi hj ↦ p.not_ge (hj.1.trans hi.2)
  have card := orderlyContacts_aux_pack hH τ univ F
    (fun i _ ↦ orderlyContacts_aux_repetition hH.loopless τ (lt i) (eq i))
    (fun {i} _ {j} _ ne ↦ (lt_or_gt_of_ne (mt Subtype.ext ne)).elim
      (sep i j) fun h ↦ (sep j i h).symm)
  rw [card_univ, ← Set.toFinset_card] at card
  let z : Fin τ.n := ⟨0,τ.positive⟩
  apply (orderlyContacts_aux_count τ ht {z} R.toFinset ?_ ?_).trans (by rw [card_singleton]; omega)
  · intro i j h _ hi hj
    apply same
    apply Set.disjoint_left.mpr
    intro t ht hr
    rw [Set.uIcc_of_le (by omega : i ≤ j)] at ht
    have : t = i ∨ t = j := by obtain ⟨_,_⟩ := ht; omega
    rcases this with rfl|rfl
    · exact hi (Set.mem_toFinset.mpr hr)
    exact hj (Set.mem_toFinset.mpr hr)
  exact fun y hy ↦ mem_singleton.mpr (Fin.ext hy)

private def orderlyContacts_aux_hits (τ : EulerTour H' C) (S T : Set (Fin τ.n))
    (R : Finset (Fin τ.n)) : Prop :=
  ∀ i j k l, Set.Icc i j ⊆ S → Set.Icc k l ⊆ T → i ≤ j → k ≤ l →
    Witness τ (Set.Icc i j ∪ Set.Icc k l) →
    ∃ x ∈ R, x ∈ Set.Icc i j ∪ Set.Icc k l

private theorem orderlyContacts_aux_pierce (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    {S T : Set (Fin τ.n)} (d : Disjoint S T) :
    ∃ R, R.card ≤ 8 * cWit a q b ∧ orderlyContacts_aux_hits τ S T R := by
  classical
  let P := Fin τ.n
  let A := {p : P × P × P × P // Set.Icc p.1 p.2.1 ⊆ S ∧ Set.Icc p.2.2.1 p.2.2.2 ⊆ T ∧
    p.1 ≤ p.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧
    Witness τ (Set.Icc p.1 p.2.1 ∪ Set.Icc p.2.2.1 p.2.2.2)}
  let i (p : A) := p.val.1
  let j (p : A) := p.val.2.1
  let k (p : A) := p.val.2.2.1
  let l (p : A) := p.val.2.2.2
  let F (p : A) := Set.Icc (i p) (j p) ∪ Set.Icc (k p) (l p)
  have limit : Shared.Piercing.budget (Shared.Piercing.pair i j k l)
      univ (cWit a q b) := by
    intro D _ hd
    apply le_of_lt
    apply orderlyContacts_aux_pack hH τ D F (fun p _ ↦ p.property.2.2.2.2)
    intro p hp r hr ne
    have sep := Set.disjoint_left.mp (hd hp hr ne)
    apply Set.disjoint_left.mpr
    rintro x (hx|hx) (hy|hy)
    · exact sep (Or.inl ⟨_,hx,rfl⟩) (Or.inl ⟨_,hy,rfl⟩)
    · exact Set.disjoint_left.mp d (p.property.1 hx) (r.property.2.1 hy)
    · exact Set.disjoint_left.mp d (r.property.1 hy) (p.property.2.1 hx)
    exact sep (Or.inr ⟨_,hx,rfl⟩) (Or.inr ⟨_,hy,rfl⟩)
  -- Lemma 13.5 on two copies of the finite order of tour positions.
  obtain ⟨X,Y,sz,hit⟩ := Shared.Piercing.twoOrders i j k l _
    (fun p ↦ p.property.2.2.1) (fun p ↦ p.property.2.2.2.1) limit
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card'] at sz
  refine ⟨X.toFinset ∪ Y.toFinset,(card_union_le ..).trans sz,?_⟩
  intro a b c d s t h g w
  rcases hit ⟨(a,b,c,d),s,t,h,g,w⟩ with ⟨x,hx,h⟩|⟨x,hx,h⟩
  · exact ⟨x,mem_union_left _ (Set.mem_toFinset.mpr hx),Or.inl h⟩
  exact ⟨x,mem_union_right _ (Set.mem_toFinset.mpr hx),Or.inr h⟩

private theorem orderlyContacts_aux_all (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    {𝓣} (ht : Tracks τ 𝓣) :
    ∃ R : Finset (Fin τ.n), R.card ≤ 𝓣.card.choose 2 * (8 * cWit a q b) ∧
      ∀ S ∈ 𝓣, ∀ T ∈ 𝓣, S ≠ T → orderlyContacts_aux_hits τ S T R := by
  classical
  let f := 𝓣.equivFin.symm
  let D := ((univ : Finset (Fin 𝓣.card)) ×ˢ univ).filter
    (fun p : Fin 𝓣.card × Fin 𝓣.card ↦ p.1 < p.2)
  have size : D.card = 𝓣.card.choose 2 := by
    unfold D
    rw [card_product_filter_lt,card_univ,Fintype.card_fin]
  have one (p) (hp : p ∈ D) :=
    orderlyContacts_aux_pierce hH τ (ht.2.1 (f p.1).property (f p.2).property
      (fun h ↦ (mem_filter.mp hp).2.ne (f.injective (Subtype.ext h))))
  choose! R sz hit using one
  have h (i j) (lt : i < j) : orderlyContacts_aux_hits τ (f i) (f j) (D.biUnion R) := by
    have hm : (i,j) ∈ D := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,lt⟩
    intro x y z w a b c d e
    obtain ⟨r,hr,g⟩ := hit _ hm x y z w a b c d e
    exact ⟨r,mem_biUnion.mpr ⟨_,hm,hr⟩,g⟩
  refine ⟨D.biUnion R,(card_biUnion_le_card_mul D R _ sz).trans (by rw [size]),?_⟩
  intro S hs T ht ne
  obtain ⟨i,hi⟩ := f.surjective ⟨S,hs⟩
  obtain ⟨j,hj⟩ := f.surjective ⟨T,ht⟩
  have neq : i ≠ j := fun eq ↦ ne (congrArg Subtype.val (hi.symm.trans ((congrArg f eq).trans hj)))
  rcases lt_or_gt_of_ne neq with lt|gt
  · simpa only [hi,hj] using h i j lt
  have rev := h j i gt
  rw [hi,hj] at rev
  intro x y z w a b c d e
  rw [Set.union_comm] at e ⊢
  exact rev z w x y b a d c e

/-- Lemma L.4 (Orderly contacts). On the initial tracks of the Euler tour, each
offending pair gives a witness. Cutting further into at most k₁ vertex-simple tracks
eliminates offending pairs and allows compatible orientations. Both properties
persist under every further cut into consecutive pieces. -/
theorem orderlyContacts (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : InitialTracks τ 𝓣) :
    (∀ S ∈ 𝓣, ∀ T ∈ 𝓣, S ≠ T → ∀ s₁ t₁ s₂ t₂, OffendingPair τ S T s₁ t₁ s₂ t₂ →
      Witness τ (Set.Icc s₁ s₂ ∪ Set.uIcc t₁ t₂)) ∧
    ∃ 𝓣', Refines τ 𝓣' 𝓣 ∧ 𝓣'.card ≤ k₁ a q b ∧ Orderly τ 𝓣' ∧
      ∀ 𝓣'', Refines τ 𝓣'' 𝓣' → Orderly τ 𝓣'' := by
  classical
  have ht := h𝓣.1
  have witness (S) (hs : S ∈ 𝓣) (T) (ht' : T ∈ 𝓣) (ne : S ≠ T) (x y z w)
      (off : OffendingPair τ S T x y z w) :=
    orderlyContacts_aux_offense hH.loopless τ (ht.1 _ hs).2.1 (ht.1 _ ht').2.1
      (ht.1 _ hs).2.2 (ht.2.1 hs ht' ne) off
  refine ⟨witness,?_⟩
  obtain ⟨R,sz,hit⟩ := orderlyContacts_aux_all hH τ ht
  obtain ⟨U,ref,size,single⟩ := orderlyContacts_aux_cut τ ht R
  have ho : Orderly τ U := by
    intro S hs T ht' _
    have no : ∀ x y z w, ¬ OffendingPair τ S T x y z w := by
      intro x y z w off
      obtain ⟨A,ha,B,hb,ne,bad⟩ := orderlyContacts_aux_inherit τ ht ref hs ht' off
      have h := witness A ha B hb ne x y z w bad
      have p := (ht.1 _ ha).2.1.out bad.1.1 bad.2.1.1
      have q := (ht.1 _ hb).2.1.uIcc_subset bad.1.2.1 bad.2.1.2.1
      obtain ⟨r,hr,hmem⟩ := hit A ha B hb ne x z (y ⊓ w) (y ⊔ w)
        p q bad.2.2.1.le inf_le_sup h
      have lt := off.2.2.1
      apply lt.ne
      rcases hmem with hi|hi
      · have hm := (ref.1.1 _ hs).2.1.out off.1.1 off.2.1.1 hi
        exact (single S hs r hm hr x off.1.1).trans (single S hs r hm hr z off.2.1.1).symm
      have hm := (ref.1.1 _ ht').2.1.uIcc_subset off.1.2.1 off.2.1.2.1 hi
      have eq := (single T ht' r hm hr y off.1.2.1).trans (single T ht' r hm hr w off.2.1.2.1).symm
      exact (ref.1.1 _ hs).2.2 off.1.1 off.2.1.1
        (off.1.2.2.2.trans ((congrArg τ.v eq).trans off.2.1.2.2.2.symm))
    exact ⟨no,orderlyContacts_aux_compatible τ (ref.1.1 _ hs).2.2 (ref.1.1 _ ht').2.2 no⟩
  refine ⟨U,ref,?_,ho,fun _ h ↦ orderlyContacts_aux_refine τ ref.1 ho h⟩
  have bound := orderlyContacts_aux_initial hH τ h𝓣
  apply size.trans
  apply Nat.add_le_add bound
  calc
    _ ≤ 2 * (Nat.choose (2*cWit a q b+1) 2 * (8*cWit a q b)) :=
      Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul_right _ (Nat.choose_mono 2 bound)))
    _ = _ := by ring

end GroupOptimization.DeltaModularIP
end
