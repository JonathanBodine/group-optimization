import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Instance
import GroupOptimization.DeltaModularIP.Shared.Faces.Extra

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

section

open Shared Shared.WallGraph Shared.Torso

/- Graph Minors XIII, (8.6). An edge in the core is labelled by its two ends.
Every other edge is labelled by the neighbours of its component in the core.
Equal labels implement the final union of flaps. -/

private def ruralDivisions_aux_boundary {E V : Type} (a b : E → V) (H : Set E)
    (K : Set V) (L : Set E) := vertices a b L ∩ (K ∪ vertices a b (H \ L))

private def ruralDivisions_aux_Internal {E V : Type} (a b : E → V) (L : Set E) (S : Set V) :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ T, Disjoint T S ∧ Tied a b L (insert x (insert y T))

private def ruralDivisions_aux_linked {E V : Type} (a b : E → V) (H : Set E) (S K : Set V) :=
  ∃ P : S → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    ∀ i, Tied a b H (P i) ∧ i.val ∈ P i ∧ (P i ∩ K).Nonempty

section

variable {E V : Type} {a b : E → V} {H : Set E} {A Z T S K : Set V}
    {t : E → Set V} {x y : V} {e : E}

theorem ruralDivisions_aux_touch : x ∈ vertices a b H ↔ ∃ e ∈ H, ruralDivisions_aux_meets a b e x := by
  constructor
  · rintro (⟨e,h,rfl⟩|⟨e,h,rfl⟩)
    · exact ⟨e,h,.inl rfl⟩
    exact ⟨e,h,.inr rfl⟩
  rintro ⟨e,h,l|r⟩
  · exact .inl ⟨e,h,l⟩
  exact .inr ⟨e,h,r⟩

private theorem ruralDivisions_aux_Coloring.internal (h : ruralDivisions_aux_Coloring a b H A Z t) (hs : S ∈ t '' H) :
    ruralDivisions_aux_Internal a b (H ∩ t ⁻¹' {S}) S := by
  obtain ⟨e,he,rfl⟩ := hs
  rcases h.side he with ⟨_,_,eq⟩|⟨T,R,_,eq⟩
  · have edge : Adj a b (H ∩ t ⁻¹' {t e}) (a e) (b e) := ⟨e,⟨he,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    intro x hx y hy
    refine ⟨∅,Set.empty_disjoint _,?_⟩
    rw [eq] at hx hy
    have single (v : V) : Tied a b (H ∩ t ⁻¹' {t e}) {v} := by
      rintro _ _ _ rfl _ rfl; rfl
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simpa using single (a e)
    · simpa using (single _).adjoin rfl edge.flip
    · simpa using (single _).adjoin rfl edge
    simpa using single (b e)
  rw [eq]
  rintro x ⟨_,u,hu,ex⟩ y ⟨_,v,hv,ey⟩
  have conn : Tied a b (H ∩ t ⁻¹' {fringe a b H Z T}) T := by
    intro w same
    exact R.tied w (fun i hi j hj edge ↦ same i hi j hj (h.internalEdge R hi edge))
  exact ⟨T,Set.disjoint_left.mpr (fun _ hi hj ↦ (R.inside hi).2 hj.1),
    (conn.adjoin hv (h.internalEdge R hv ey)).adjoin (.inr hu) (h.internalEdge R hu ex)⟩

end

/- Graph Minors XIII, (8.6)(2)–(3). The core vertices in each piece are
exactly its nodes, even after taking the union over a common label. -/
section

variable {E V : Type} {a b : E → V} {H : Set E} {A Z T S K : Set V}
    {t : E → Set V} {x y : V} {e f : E}

private theorem ruralDivisions_aux_Coloring.common (c : ruralDivisions_aux_Coloring a b H A Z t) (he : e ∈ H) (hf : f ∈ H)
    (i : ruralDivisions_aux_meets a b e x) (j : ruralDivisions_aux_meets a b f x) (ne : t e ≠ t f) : x ∈ Z := by
  by_contra outside
  obtain ⟨T,R,hx⟩ := ruralDivisions_aux_regionAt
    (show x ∈ A \ Z from ⟨c.ends (ruralDivisions_aux_touch.mpr ⟨e,he,i⟩),outside⟩) a b H
  exact ne ((c.ofOutside he i R hx).trans (c.ofOutside hf j R hx).symm)

private theorem ruralDivisions_aux_Coloring.overlap (c : ruralDivisions_aux_Coloring a b H A Z t) (S T : Set V) (ne : S ≠ T) :
    vertices a b (H ∩ t ⁻¹' {S}) ∩ vertices a b (H ∩ t ⁻¹' {T}) ⊆ S ∩ T := by
  intro x h
  obtain ⟨e,⟨he,es⟩,i⟩ := ruralDivisions_aux_touch.mp h.1
  obtain ⟨f,⟨hf,ft⟩,j⟩ := ruralDivisions_aux_touch.mp h.2
  change t e = S at es
  change t f = T at ft
  subst S T
  have hx := c.common he hf i j ne
  exact ⟨c.retained he hx i,c.retained hf hx j⟩

theorem ruralDivisions_aux_roadFlip (r : (x,y) ∈ roads a b H A Z) : (y,x) ∈ roads a b H A Z := by
  obtain ⟨l,r,ne,via⟩ := r
  refine ⟨r,l,Ne.symm ne,?_⟩
  rcases via with h|⟨T,R,l,r⟩
  · exact .inl h.flip
  exact .inr ⟨T,R,r,l⟩

theorem ruralDivisions_aux_onRoad (r : Adj Prod.fst Prod.snd (roads a b H A Z) x y) : (x,y) ∈ roads a b H A Z := by
  obtain ⟨⟨u,v⟩,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := r
  · exact h
  exact ruralDivisions_aux_roadFlip h

theorem ruralDivisions_aux_Coloring.road (c : ruralDivisions_aux_Coloring a b H A Z t) (r : (x,y) ∈ roads a b H A Z) :
    ∃ e ∈ H, ruralDivisions_aux_meets a b e x ∧ y ∈ t e := by
  rcases r.2.2.2 with ⟨e,he,ends⟩ | ⟨T,R,⟨_,u,hu,next⟩,hy⟩
  · exact ⟨e,he,ends.imp And.left And.right,
      c.retained he r.2.1 (ends.symm.imp And.left And.right)⟩
  obtain ⟨e,he,ends⟩ := next
  refine ⟨e,he,ends.symm.imp And.left And.right,?_⟩
  rwa [c.ofOutside he (ends.imp And.left And.right) R hu]

private theorem ruralDivisions_aux_Coloring.exactBoundary [Fintype V] (c : ruralDivisions_aux_Coloring a b H A Z t)
    (small : Small a b H A Z) (corners : K ⊆ Z)
    (four : Four Prod.fst Prod.snd (roads a b H A Z) Z K)
    (hs : S ∈ t '' H) : ruralDivisions_aux_boundary a b H K (H ∩ t ⁻¹' {S}) = S := by
  apply Set.Subset.antisymm
  · rintro v ⟨hv,h⟩
    obtain ⟨e,⟨he,eq⟩,i⟩ := ruralDivisions_aux_touch.mp hv
    change t e = S at eq
    subst S
    refine c.retained he ?_ i
    rcases h with corner|outside
    · exact corners corner
    obtain ⟨f,⟨hf,out⟩,j⟩ := ruralDivisions_aux_touch.mp outside
    exact c.common he hf i j (fun h ↦ out ⟨hf,h.symm⟩)
  obtain ⟨sub,bound,used,_⟩ := c.data small hs
  intro v hv
  refine ⟨used hv,?_⟩
  by_cases corner : v ∈ K
  · exact .inl corner
  right
  by_contra missing
  have big := four {v} (Set.singleton_subset_iff.mpr ⟨sub hv,corner⟩) (Set.singleton_nonempty v)
  have inc : fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ {v}) {v} ⊆ S := by
    rintro y ⟨_,_,rfl,edge⟩
    obtain ⟨e,he,i,hy⟩ := c.road (ruralDivisions_aux_onRoad edge)
    have eq : t e = S := by
      by_contra ne
      exact missing (ruralDivisions_aux_touch.mpr ⟨e,⟨he,fun h ↦ ne h.2⟩,i⟩)
    exact eq ▸ hy
  exact (by decide : ¬ 4 ≤ 3) (big.trans ((Set.ncard_le_ncard inc).trans bound))

end

/- Graph Minors XIII, (8.6)(1). A cut of size below the number of nodes
would contradict 4-linkage. Expand the resulting disjoint paths in the core. -/
section

open DirectedPaths Finset

variable {E V : Type} {a b : E → V} {H : Set E} {A Z S K : Set V}

private theorem ruralDivisions_aux_roadWalk (x : V) (l : List V) (hx : x ∈ Z)
    (steps : (x::l).IsChain (Adj Prod.fst Prod.snd (roads a b H A Z))) :
    {v | v ∈ x::l} ⊆ Z ∧ Tied Prod.fst Prod.snd (roads a b H A Z) {v | v ∈ x::l} := by
  induction l generalizing x with
  | nil =>
    have eq : {v | v ∈ [x]} = ({x} : Set V) := by ext; simp
    rw [eq]
    exact ⟨Set.singleton_subset_iff.mpr hx,by rintro _ _ _ rfl _ rfl; rfl⟩
  | cons y l ih =>
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp steps
    obtain ⟨sub,conn⟩ := ih y (ruralDivisions_aux_onRoad edge).2.1 rest
    have eq : {v | v ∈ x::y::l} = insert x {v | v ∈ y::l} := by ext; simp
    rw [eq]
    exact ⟨Set.insert_subset hx sub,conn.adjoin
      (show y ∈ {v | v ∈ y::l} from List.mem_cons_self) edge.flip⟩

/-- Shiloach R3. The same barrier argument works for four specified
destinations, including destinations already among the terminals. -/
theorem ruralDivisions_aux_linkageFour [Fintype V] (incl : Z ⊆ A) (small : Small a b H A Z)
    (four : Four Prod.fst Prod.snd (roads a b H A Z) Z K) (sub : S ⊆ Z) (num : S.ncard ≤ 4) :
    ruralDivisions_aux_linked a b H S K := by
  let G : Digraph V := ⟨Adj Prod.fst Prod.snd (roads a b H A Z)⟩
  rcases linkage_or_barrier G S.toFinset K.toFinset S.ncard with
    ⟨L,start,stop⟩ | ⟨P,C,start,stop,_,step,cut⟩
  · have size : S.toFinset.card = S.ncard := by
      rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    have all := eq_of_subset_of_card_le start (size.le.trans L.card_starts.ge)
    have pick (i : S) : ∃ j, (L.paths j).start = i.val := by
      have h : i.val ∈ L.starts := by rw [all]; exact Set.mem_toFinset.mpr i.property
      obtain ⟨j,_,eq⟩ := mem_image.mp h
      exact ⟨j,eq⟩
    choose f first using pick
    have inj : Injective f := by
      intro i j eq
      exact Subtype.ext (by rw [← first,← first,eq])
    let R (i : S) := {v | v ∈ (L.paths (f i)).verts}
    have data (i : S) :
        R i ⊆ Z ∧ Tied Prod.fst Prod.snd (roads a b H A Z) (R i) := by
      have h : (L.paths (f i)).start ∈ Z := by rw [first]; exact sub i.property
      unfold R
      generalize L.paths (f i) = P at h ⊢
      rcases P with ⟨⟨_ | ⟨x,l⟩,ne,steps⟩,_⟩
      · exact (ne rfl).elim
      exact ruralDivisions_aux_roadWalk x l h steps
    refine ⟨fun i ↦ expand a b H A Z (R i),?_,?_⟩
    · intro i j ne
      exact Torso.apart a b H A Z _ _ small (data i).1 (data j).1
        (Set.disjoint_left.mpr fun _ hi hj ↦ L.disjoint (inj.ne ne) hi hj)
    intro i
    have hit : i.val ∈ R i := by rw [← first i]; exact List.head_mem _
    exact ⟨(Torso.lift a b H A Z _ incl (data i).1 (data i).2).2.2,.inl hit,
      (L.paths (f i)).finish,.inl (List.getLast_mem _),
      Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ _)))⟩
  exfalso
  let U := Z ∩ (P : Set V)
  by_cases live : U.Nonempty
  · have inU : U ⊆ Z \ K := fun _ h ↦
      ⟨h.1,fun hk ↦ disjoint_left.mp stop h.2 (Set.mem_toFinset.mpr hk)⟩
    have inc : fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ U) U ⊆ (↑(C \ P) : Set V) := by
      rintro v ⟨⟨vz,hv⟩,u,hu,edge⟩
      exact mem_sdiff.mpr ⟨step u hu.2 v edge,fun vp ↦ hv ⟨vz,vp⟩⟩
    have big := (four U inU live).trans (Set.ncard_le_ncard inc)
    rw [Set.ncard_coe_finset] at big
    omega
  have inc : S ⊆ (↑(C \ P) : Set V) := fun x hx ↦ mem_sdiff.mpr
    ⟨start (Set.mem_toFinset.mpr hx),fun h ↦ live ⟨x,sub hx,h⟩⟩
  have bound := Set.ncard_le_ncard inc
  rw [Set.ncard_coe_finset] at bound
  omega

private theorem ruralDivisions_aux_linkage [Fintype V] (incl : Z ⊆ A) (small : Small a b H A Z)
    (four : Four Prod.fst Prod.snd (roads a b H A Z) Z K) (sub : S ⊆ Z) (num : S.ncard ≤ 3) :
    ruralDivisions_aux_linked a b H S K :=
  ruralDivisions_aux_linkageFour incl small four sub (num.trans (by decide))

end

variable {V E : Type} {G : Graph V E} {Z X Y : Set V} {F : Set E}

private theorem ruralDivisions_aux_uncrossed (G : Graph V E) (c : Fin 4 → V) :
    ¬ ruralDivisions_aux_cross G c ↔ Uncrossed G.tail G.head Set.univ Set.univ c := by
  constructor
  · intro no S _ T _ hs ht dis i j k l ij jk kl a b d e
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    have hl : l = 3 := by omega
    subst i j k l
    obtain ⟨P,hp,ps,_⟩ := ruralDivisions_aux_path hs a d
    obtain ⟨Q,hq,qt,_⟩ := ruralDivisions_aux_path ht b e
    exact no ⟨P,Q,hp,hq,dis.mono ps qt⟩
  rintro no ⟨P,Q,hp,hq,dis⟩
  exact no _ (Set.subset_univ _) _ (Set.subset_univ _) (ruralDivisions_aux_tied P)
    (ruralDivisions_aux_tied Q) dis 0 1 2 3 (by decide) (by decide) (by decide)
    ⟨_,hp.1⟩ ⟨_,hq.1⟩ ⟨_,hp.2⟩ ⟨_,hq.2⟩

/-- Graph Minors XIII, (8.4). Restriction to the core traces connected sets.
Expansion through the discarded components preserves disjointness since no
component attaches at four distinct vertices. -/
private theorem ruralDivisions_aux_coreCross [Fintype V] {c : Fin 4 → V}
    (sub : Set.range c ⊆ Z) (small : Small G.tail G.head Set.univ Set.univ Z) :
    ¬ ruralDivisions_aux_cross G c ↔
      Uncrossed Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Z c := by
  rw [ruralDivisions_aux_uncrossed]
  refine ⟨Torso.preserve _ _ _ _ Z c (Set.subset_univ _) small,?_⟩
  intro no S hs T ht cs ct dis i j k l ij jk kl a b d e
  exact no _ Set.inter_subset_right _ Set.inter_subset_right
    (Torso.trace _ _ _ _ Z S hs cs) (Torso.trace _ _ _ _ Z T ht ct)
    (dis.mono Set.inter_subset_left Set.inter_subset_left) i j k l ij jk kl
    ⟨a,sub ⟨_,rfl⟩⟩ ⟨b,sub ⟨_,rfl⟩⟩ ⟨d,sub ⟨_,rfl⟩⟩ ⟨e,sub ⟨_,rfl⟩⟩

private theorem ruralDivisions_aux_paths {c : Fin 4 → V}
    (h : ruralDivisions_aux_linked G.tail G.head Set.univ X (Set.range c)) :
    ∃ P : ↥X → Path G, Pairwise (fun x y ↦ Disjoint (Set.range (P x).v) (Set.range (P y).v)) ∧
      ∀ x, ∃ j, (P x).between x.val (c j) := by
  obtain ⟨U,dis,data⟩ := h
  have pick (x : X) : ∃ P : Path G, Set.range P.v ⊆ U x ∧ ∃ j, P.between x.val (c j) := by
    obtain ⟨con,hx,_,hy,j,rfl⟩ := data x
    obtain ⟨P,hp,ps,_⟩ := ruralDivisions_aux_path con hx hy
    exact ⟨P,ps,j,hp⟩
  choose P sub ends using pick
  exact ⟨P,fun _ _ ne ↦ (dis ne).mono (sub _) (sub _),ends⟩

private theorem ruralDivisions_aux_inside (h : ruralDivisions_aux_Internal G.tail G.head F X) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ P : Path G, P.between x y ∧
      Set.range P.e ⊆ F ∧ Disjoint P.internal X := by
  intro x hx y hy _
  obtain ⟨T,dis,con⟩ := h x hx y hy
  obtain ⟨P,hp,ps,pe⟩ := ruralDivisions_aux_path con (.inl rfl) (.inr (.inl rfl))
  refine ⟨P,hp,pe,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨hz,off⟩ hZ
  rw [hp.1,hp.2] at off
  rcases ps hz with l|r|m
  · exact off (.inl l)
  · exact off (.inr r)
  exact Set.disjoint_left.mp dis m hZ

/-- The extra pieces in (8.6)(ii) and (iii) for isolated vertices. An
isolated noncorner has empty boundary, an isolated corner has itself. -/
def ruralDivisions_aux_isolated (G : Graph V E) :=
  (vertices G.tail G.head Set.univ)ᶜ

def ruralDivisions_aux_label (c : Fin 4 → V) (x : V) :=
  {x} ∩ Set.range c

def ruralDivisions_aux_labels (G : Graph V E) (c : Fin 4 → V) (t : E → Set V) :=
  t '' Set.univ ∪ ruralDivisions_aux_label c '' ruralDivisions_aux_isolated G

def ruralDivisions_aux_edges (t : E → Set V) (S : Set V) :=
  Set.univ ∩ t ⁻¹' {S}

def ruralDivisions_aux_verts (G : Graph V E) (c : Fin 4 → V) (t : E → Set V)
    (S : Set V) :=
  vertices G.tail G.head (ruralDivisions_aux_edges t S) ∪
    (ruralDivisions_aux_isolated G ∩ ruralDivisions_aux_label c ⁻¹' {S})

def ruralDivisions_aux_group (G : Graph V E) (c : Fin 4 → V) (t : E → Set V)
    {n : ℕ} (s : Fin n → Set V) : Flaps V E :=
  ⟨n,ruralDivisions_aux_verts G c t ∘ s,ruralDivisions_aux_edges t ∘ s⟩

variable {t : E → Set V} {c : Fin 4 → V} {n : ℕ} {s : Fin n → Set V}

private theorem ruralDivisions_aux_notIso {x : V} {F : Set E}
    (h : x ∈ vertices G.tail G.head F) : x ∉ ruralDivisions_aux_isolated G := by
  obtain ⟨e,_,touch⟩ := ruralDivisions_aux_touch.mp h
  exact fun out ↦ out (ruralDivisions_aux_touch.mpr ⟨e,trivial,touch⟩)

private theorem ruralDivisions_aux_overlap
    (col : ruralDivisions_aux_Coloring G.tail G.head Set.univ Set.univ Z t) (ne : X ≠ Y) :
    ruralDivisions_aux_verts G c t X ∩ ruralDivisions_aux_verts G c t Y ⊆ X ∩ Y := by
  rintro x ⟨hx|⟨iso,l⟩,hy|⟨iso',r⟩⟩
  · exact col.overlap X Y ne ⟨hx,hy⟩
  · exact (ruralDivisions_aux_notIso hx iso').elim
  · exact (ruralDivisions_aux_notIso hy iso).elim
  exact (ne ((show ruralDivisions_aux_label c x = X from l).symm.trans r)).elim

private theorem ruralDivisions_aux_nodes [Fintype V]
    (col : ruralDivisions_aux_Coloring G.tail G.head Set.univ Set.univ Z t)
    (small : Small G.tail G.head Set.univ Set.univ Z)
    (core : Set.range c ⊆ Z)
    (four : Four Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Z (Set.range c))
    (i : Fin n) (hi : s i ∈ ruralDivisions_aux_labels G c t) :
    (ruralDivisions_aux_group G c t s).nodes G c i = s i := by
  let F := ruralDivisions_aux_edges t (s i)
  have edge : ruralDivisions_aux_boundary G.tail G.head Set.univ (Set.range c) F ⊆ s i := by
    intro x hx
    obtain ⟨e,he,_⟩ := ruralDivisions_aux_touch.mp hx.1
    exact (col.exactBoundary small core four (S := s i) ⟨e,trivial,he.2⟩).subset hx
  have eq : ruralDivisions_aux_boundary G.tail G.head Set.univ (Set.range c) F =
      vertices G.tail G.head F ∩ (Set.range c ∪ G.tail '' Fᶜ ∪ G.head '' Fᶜ) := by
    simp only [ruralDivisions_aux_boundary,show Set.univ \ F = Fᶜ by ext; simp,vertices,Set.union_assoc]
  rw [eq] at edge
  apply Set.Subset.antisymm
  · rintro x ⟨hx|⟨iso,label⟩,node⟩
    · exact edge ⟨hx,node⟩
    have corner : x ∈ Set.range c := by
      rcases node with (h|⟨e,_,rfl⟩)|⟨e,_,rfl⟩
      · exact h
      · exact (iso (.inl ⟨e,trivial,rfl⟩)).elim
      exact (iso (.inr ⟨e,trivial,rfl⟩)).elim
    exact (show ruralDivisions_aux_label c x = s i from label).subset ⟨rfl,corner⟩
  intro x hx
  rcases hi with tag|⟨v,iso,l⟩
  · have h := (col.exactBoundary small core four tag).symm.subset hx
    obtain ⟨a,b⟩ := eq.subset h
    exact ⟨.inl a,b⟩
  obtain ⟨rfl,hc⟩ := l.symm.subset hx
  exact ⟨.inr ⟨iso,l⟩,.inl (.inl hc)⟩

private theorem ruralDivisions_aux_size
    (col : ruralDivisions_aux_Coloring G.tail G.head Set.univ Set.univ Z t)
    (small : Small G.tail G.head Set.univ Set.univ Z)
    (core : Set.range c ⊆ Z) (hx : X ∈ ruralDivisions_aux_labels G c t) :
    X ⊆ Z ∧ X.ncard ≤ 3 ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → (x,y) ∈ roads G.tail G.head Set.univ Set.univ Z) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ P : Path G, P.between x y ∧
        Set.range P.e ⊆ ruralDivisions_aux_edges t X ∧ Disjoint P.internal X := by
  rcases hx with h|⟨v,_,rfl⟩
  · obtain ⟨sub,bound,_,clique⟩ := col.data small h
    exact ⟨sub,bound,clique,ruralDivisions_aux_inside (col.internal h)⟩
  have sub : ruralDivisions_aux_label c v ⊆ {v} := Set.inter_subset_left
  refine ⟨fun _ h ↦ core h.2,(Set.ncard_le_ncard sub).trans (by simp),?_,?_⟩
    <;> rintro x ⟨rfl,_⟩ y ⟨rfl,_⟩ ne <;> exact (ne rfl).elim

/-- Graph Minors XIII, (8.6)(i)–(vi). Any enumeration of the distinct
labels gives a division. Its node sets are cliques of the core. -/
private theorem ruralDivisions_aux_division [Fintype V]
    (col : ruralDivisions_aux_Coloring G.tail G.head Set.univ Set.univ Z t)
    (small : Small G.tail G.head Set.univ Set.univ Z)
    (core : Set.range c ⊆ Z)
    (four : Four Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Z (Set.range c))
    (inj : Injective s) (ran : Set.range s = ruralDivisions_aux_labels G c t) :
    let D := ruralDivisions_aux_group G c t s
    division G c D ∧ ∀ i, D.nodes G c i = s i ∧ s i ⊆ Z ∧
      ∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → (x,y) ∈ roads G.tail G.head Set.univ Set.univ Z := by
  intro D
  have mem (i) := ran.subset (Set.mem_range_self i)
  have nodes (i) : D.nodes G c i = s i := ruralDivisions_aux_nodes col small core four i (mem i)
  have size (i) := ruralDivisions_aux_size col small core (mem i)
  have label (e : E) : ∃ i : Fin n, e ∈ D.edges i := by
    obtain ⟨i,h⟩ := ran.symm.subset (.inl ⟨e,trivial,rfl⟩)
    exact ⟨i,trivial,h.symm⟩
  refine ⟨?_,fun i ↦ ⟨nodes i,(size i).1,(size i).2.2.1⟩⟩
  refine ⟨Set.eq_univ_of_forall ?_,Set.eq_univ_of_forall (fun e ↦ Set.mem_iUnion.mpr (label e)),
    ?_,?_,?_,?_⟩
  · intro x
    apply Set.mem_iUnion.mpr
    by_cases iso : x ∈ ruralDivisions_aux_isolated G
    · obtain ⟨i,h⟩ := ran.symm.subset (.inr ⟨x,iso,rfl⟩)
      exact ⟨i,.inr ⟨iso,h.symm⟩⟩
    obtain ⟨e,_,hit⟩ := ruralDivisions_aux_touch.mp (not_not.mp iso)
    obtain ⟨i,he⟩ := label e
    exact ⟨i,.inl (ruralDivisions_aux_touch.mpr ⟨e,he,hit⟩)⟩
  · intro i j ne
    refine Set.disjoint_left.mpr fun e hi hj ↦ ne (inj ?_)
    exact (show t e = s i from hi.2).symm.trans hj.2
  · intro i j eq
    exact inj ((nodes i).symm.trans (eq.trans (nodes j)))
  · intro i j ne
    refine Set.Subset.antisymm ?_ (fun _ h ↦ ⟨h.1.1,h.2.1⟩)
    rw [nodes,nodes]
    exact ruralDivisions_aux_overlap col (inj.ne ne)
  intro i
  rw [nodes]
  obtain ⟨sub,bound,_,paths⟩ := size i
  refine ⟨fun e he ↦ ⟨.inl (.inl ⟨e,he,rfl⟩),.inl (.inr ⟨e,he,rfl⟩)⟩,bound,?_,
    ruralDivisions_aux_paths (ruralDivisions_aux_linkage (Set.subset_univ _) small four sub bound),paths⟩
  rcases mem i with ⟨e,_,h⟩|⟨v,iso,h⟩
  · exact .inl ⟨e,trivial,h⟩
  refine .inr ⟨v,.inr ⟨iso,h⟩,fun j ne hv ↦ ?_⟩
  rcases hv with touch|⟨_,lab⟩
  · exact ruralDivisions_aux_notIso touch iso
  exact ne (inj ((show ruralDivisions_aux_label c v = s j from lab).symm.trans h))

/-- Graph Minors XIII, (8.5). The core in the absence of a cross satisfies
the hypotheses of the disk induction. In particular it has a face system. -/
theorem ruralDivisions_aux_plane [Fintype V]
    (inj : Injective c) (flat : ¬ ruralDivisions_aux_cross G c)
    (sub : Set.range c ⊆ Z) (small : Small G.tail G.head Set.univ Set.univ Z)
    (four : Four Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Z (Set.range c)) :
    let R := roads G.tail G.head Set.univ Set.univ Z
    Rural.Fit Prod.fst Prod.snd R Z c ∧ Faces.Disk Prod.fst Prod.snd R c := by
  intro R
  have inside : vertices Prod.fst Prod.snd R ⊆ Z := by
    rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact he.1
    exact he.2.1
  have fit : Rural.Fit Prod.fst Prod.snd R Z c :=
    ⟨inside,inj,sub,four,(ruralDivisions_aux_coreCross sub small).mp flat⟩
  exact ⟨fit,Faces.plane _ _ _ _ _ fit⟩

/-- Data recorded during the scan, before testing the drawing condition. -/
def ruralDivisions_aux_record (G : Graph V E) (c : Fin 4 → V) (Z : Set V)
    (D : Flaps V E) : Prop :=
  ∃ (step : V → Set V → Set V) (order : List V) (t : E → Set V)
      (n : ℕ) (s : Fin n → Set V),
    (∀ v S, ruralDivisions_aux_step G (Set.range c) v S (step v S)) ∧
    (∀ v, v ∈ order) ∧ Z = order.foldl (fun S v ↦ step v S) Set.univ ∧
    ruralDivisions_aux_Coloring G.tail G.head Set.univ Set.univ Z t ∧
    Injective s ∧ Set.range s = ruralDivisions_aux_labels G c t ∧
    D = ruralDivisions_aux_group G c t s

/-- Graph Minors XIII, (8.6). The division found by the scan has distinct
node sets, each spanning a clique in the four-linked disk core. -/
theorem ruralDivisions_aux_recordSound [Fintype V] {D : Flaps V E}
    (inj : Injective c) (flat : ¬ ruralDivisions_aux_cross G c)
    (record : ruralDivisions_aux_record G c Z D) :
    let R := roads G.tail G.head Set.univ Set.univ Z
    division G c D ∧ Rural.Fit Prod.fst Prod.snd R Z c ∧ Faces.Disk Prod.fst Prod.snd R c ∧
      ∀ i, D.nodes G c i ⊆ Z ∧
        ∀ x ∈ D.nodes G c i, ∀ y ∈ D.nodes G c i, x ≠ y → (x,y) ∈ R := by
  obtain ⟨step,order,t,n,s,hs,all,rfl,col,si,sr,rfl⟩ := record
  obtain ⟨sub,small,four⟩ := ruralDivisions_aux_scan G (Set.range c) step hs order all
  obtain ⟨fit,disk⟩ := ruralDivisions_aux_plane inj flat sub small four
  obtain ⟨div,nodes⟩ := ruralDivisions_aux_division col small sub four si sr
  exact ⟨div,fit,disk,fun i ↦ by rw [(nodes i).1]; exact (nodes i).2⟩

/- Graph Minors XIII, (8.6). Retain the simple core edges while adding the
incidence stars. The binary face system records the sides of each edge
and the face at each gap of the ordered rim. -/
namespace ruralDivisions_aux_Flap

open Shared.Binary Shared.Relations

section

variable {E V : Type}

abbrev Link (V : Type) := (V × V) ⊕ (Set V × V)

abbrev Node (V : Type) := V ⊕ Set V

def src : Link V → Node V :=
  Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)

def dst : Link V → Node V :=
  Sum.elim (Sum.inl ∘ Prod.snd) (Sum.inl ∘ Prod.snd)

end

section

/- ## A simple torso drawn in the same vertex universe as the incidence graph -/

abbrev pt {V : Type} : V → Node V := Sum.inl

abbrev arm {V : Type} (S : Set V) (v : V) : Link V := Sum.inr (S,v)

variable {V : Type} [LinearOrder V] {R : Set (V × V)} {Z : Set V}
    {p : Fin 4 → V} {x y : V}

def base (R : Set (V × V)) : Set (Link V) :=
  Sum.inl '' {e : V × V | e.1 < e.2 ∧ Adj Prod.fst Prod.snd R e.1 e.2}

def drawn (R : Set (V × V)) (B : Set (Set V)) : Set (Link V) :=
  base R ∪ {e | ∃ S ∈ B, ∃ v ∈ S, arm S v = e}

private theorem coreEdge (h : Adj Prod.fst Prod.snd R x y) (ne : x ≠ y) :
    Adj src dst (base R) (pt x) (pt y) := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨_,⟨(x,y),⟨l,h⟩,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,⟨(y,x),⟨l,h.flip⟩,rfl⟩,.inr ⟨rfl,rfl⟩⟩

private theorem fromBase (h : Adj src dst (base R) (pt x) (pt y)) :
    Adj Prod.fst Prod.snd R x y := by
  obtain ⟨_,⟨⟨u,v⟩,⟨_,edge⟩,rfl⟩,⟨l,r⟩ | ⟨l,r⟩⟩ := h
  · rw [← (show u = x from Sum.inl.inj l),← (show v = y from Sum.inl.inj r)]
    exact edge
  rw [← (show v = x from Sum.inl.inj r),← (show u = y from Sum.inl.inj l)]
  exact edge.flip

private theorem coreEnds (fit : Rural.Fit Prod.fst Prod.snd R Z p) {e : Link V} (he : e ∈ base R) :
    src e ∈ pt '' Z ∧ dst e ∈ pt '' Z := by
  obtain ⟨⟨x,y⟩,⟨_,i,hi,ends⟩,rfl⟩ := he
  exact ⟨⟨x,fit.inside (ruralDivisions_aux_touch.mpr ⟨i,hi,ends.imp And.left And.right⟩),rfl⟩,
    ⟨y,fit.inside (ruralDivisions_aux_touch.mpr ⟨i,hi,ends.symm.imp And.left And.right⟩),rfl⟩⟩

theorem coreSimple (R : Set (V × V)) : Rural.simple src dst (base R) := by
  constructor
  · rintro _ ⟨⟨x,y⟩,⟨lt,_⟩,rfl⟩ eq
    exact lt.ne (Sum.inl.inj eq)
  rintro _ ⟨⟨x,y⟩,⟨xy,_⟩,rfl⟩ _ ⟨⟨u,v⟩,⟨uv,_⟩,rfl⟩ (⟨l,r⟩|⟨l,r⟩)
  · exact congrArg Sum.inl (Prod.ext (Sum.inl.inj l).symm (Sum.inl.inj r).symm)
  change x < y at xy
  rw [← (show u = y from Sum.inl.inj l),← (show v = x from Sum.inl.inj r)] at xy
  exact (xy.not_gt uv).elim

private theorem downTied {S : Set (Node V)} (h : Tied src dst (base R) S) (sub : S ⊆ pt '' Z) :
    Tied Prod.fst Prod.snd R (pt ⁻¹' S) := by
  intro w eq i hi j hj
  apply h (Sum.elim w 0) _ (pt i) hi (pt j) hj
  intro u hu v hv edge
  obtain ⟨x,_,rfl⟩ := sub hu
  obtain ⟨y,_,rfl⟩ := sub hv
  exact eq x hu y hv (fromBase edge)

theorem baseFit [Fintype V] (fit : Rural.Fit Prod.fst Prod.snd R Z p) :
    Rural.Fit src dst (base R) (pt '' Z) (pt ∘ p) := by
  have reverse (S : Set (Node V)) (h : S ⊆ pt '' Z) : pt ⁻¹' S ⊆ Z := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := h hx
    exact (show y = x from Sum.inl.inj eq) ▸ hy
  refine ⟨?_,Sum.inl_injective.comp fit.inj,?_,?_,?_⟩
  · rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact (coreEnds fit he).1
    exact (coreEnds fit he).2
  · rintro _ ⟨i,rfl⟩
    exact ⟨p i,fit.rim (Set.mem_range_self _),rfl⟩
  · rintro U sub ⟨u,hu⟩
    obtain ⟨x,_,rfl⟩ := (sub hu).1
    have inc : pt ⁻¹' U ⊆ Z \ Set.range p := by
      intro y hy
      exact ⟨reverse U (sub.trans Set.sdiff_subset) hy,fun ⟨i,eq⟩ ↦
        (sub hy).2 ⟨i,congrArg pt eq⟩⟩
    apply (fit.four _ inc ⟨x,hu⟩).trans
    apply Set.ncard_le_ncard_of_injOn pt _ Sum.inl_injective.injOn
    rintro y ⟨⟨yz,off⟩,v,hv,edge⟩
    exact ⟨⟨⟨_,yz,rfl⟩,off⟩,pt v,hv,coreEdge edge (fun h ↦ off (h ▸ hv))⟩
  intro S hs T ht left right dis
  exact fit.flat _ (reverse _ hs) _ (reverse _ ht) (downTied left hs) (downTied right ht)
    (dis.preimage pt)

end

section

open Faces Angular
open scoped Matrix

variable {E V F : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V}
    {c d : E → F} {q : Fin 4 → F} {u : F}
    {x y z o : V} {i j k e f g : E}

/- ## Elementary changes of a combinatorial disk -/

structure Edge (a b : E → V) (H : Set E) (x y : V) (i : E) : Prop where
  mem : i ∈ H
  ends : Interior.join a b i x y
  diff : x ≠ y

theorem Edge.inc (h : Edge a b H x y i) (v : V) : incident a b v i ↔ v = x ∨ v = y := by
  rcases h.ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [incident,l,r,eq_comm,or_comm]

theorem Edge.split (l : Edge a b H x y i) (r : Edge a b H x z j) (ne : y ≠ z) : i ≠ j := by
  rintro rfl
  exact ((r.inc y).mp ((l.inc y).mpr (.inr rfl))).elim l.diff.symm ne

end



section

open Faces Angular
open scoped Matrix

variable {E V F : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V}
    {c d : E → F} {q : Fin 4 → F} {u : F}
    {x y z o : V} {i j k e f g : E}

/-
## Finding an empty face

Use the binary word of a triangle. Away from its vertices, equality
of the incident face colors propagates from the rim. Hence an empty
triangle has color zero along every edge outside the triangle. A
singleton face test then identifies its two sectors at a given corner.
-/

/-- Every edge off the proposed triangle has an endpoint reachable from
the rim without touching the three vertices. Stated by closure. -/
def Drains (a b : E → V) (H : Set E) (p : Fin 4 → V) (S : Set V) :=
  ∀ U : Set V, (∀ n, p n ∉ S → p n ∈ U) →
    (∀ x ∉ S, x ∈ U → ∀ y ∉ S, Adj a b H x y → y ∈ U) →
    ∀ i ∈ H, (a i ∉ S → a i ∈ U) ∧ (b i ∉ S → b i ∈ U)

end

section

/- ## The four-neighbor condition forces vacant triangle faces -/

variable {V : Type} [LinearOrder V] {R : Set (V × V)} {Z S : Set V} {B : Set (Set V)}
    {p : Fin 4 → V} {x y z : V} {i j k : Link V}

structure Suitable (R : Set (V × V)) (Z S : Set V) : Prop where
  retained : S ⊆ Z
  size : S.ncard ≤ 3
  clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Adj Prod.fst Prod.snd R x y

theorem Suitable.link (h : Suitable R Z S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ e, Edge src dst (base R) (pt x) (pt y) e := by
  obtain ⟨e,he,ends⟩ := coreEdge (h.clique x hx y hy ne) ne
  exact ⟨e,he,ends,Sum.inl_injective.ne ne⟩

theorem noPocket [Fintype V] (fit : Rural.Fit Prod.fst Prod.snd R Z p)
    (valid : ∀ T ∈ B, Suitable R Z T) (h : Suitable R Z S)
    (outside : ∀ T ∈ B, ¬ T ⊆ S) :
    Drains src dst (drawn R B) (pt ∘ p) (pt '' S) := by
  intro U rim step
  have out (x) (hx : x ∉ S) : pt x ∉ pt '' S := by
    rintro ⟨y,hy,eq⟩
    exact hx (Sum.inl.inj eq ▸ hy)
  have covered (x) (hx : x ∈ Z) (miss : pt x ∉ pt '' S) : pt x ∈ U := by
    let D := {v ∈ Z | v ∉ S ∧ pt v ∉ U}
    have off : D ⊆ Z \ Set.range p := by
      rintro v ⟨vz,vs,vu⟩
      refine ⟨vz,?_⟩
      rintro ⟨n,rfl⟩
      exact vu (rim n (out _ vs))
    have surround : fringe Prod.fst Prod.snd R (Z \ D) D ⊆ S := by
      rintro y ⟨⟨yz,yd⟩,v,hv,edge⟩
      by_contra ys
      have yu : pt y ∈ U := by_contra fun h ↦ yd ⟨yz,ys,h⟩
      have ne : y ≠ v := fun eq ↦ yd (eq.symm ▸ hv)
      obtain ⟨e,he,sides⟩ := coreEdge edge.flip ne
      exact hv.2.2 (step _ (out _ ys) yu _ (out _ hv.2.1) ⟨e,.inl he,sides⟩)
    by_contra bad
    have big := fit.four D off ⟨x,hx,fun xs ↦ miss ⟨_,xs,rfl⟩,bad⟩
    exact (by decide : ¬ 4 ≤ 3) (big.trans ((Set.ncard_le_ncard surround).trans h.size))
  rintro e (he | ⟨T,hT,v,hv,rfl⟩)
  · obtain ⟨⟨x,hx,l⟩,y,hy,r⟩ := coreEnds fit he
    rw [← l,← r]
    exact ⟨covered _ hx,covered _ hy⟩
  refine ⟨?_,covered _ ((valid T hT).retained hv)⟩
  intro miss
  obtain ⟨y,hy,ys⟩ := Set.not_subset.mp (outside T hT)
  exact step _ (out _ ys) (covered _ ((valid T hT).retained hy) (out _ ys)) _ miss
    ⟨arm T y,.inr ⟨T,hT,y,hy,rfl⟩,.inr ⟨rfl,rfl⟩⟩

theorem triangleOnly (xy : Edge src dst (base R) (pt x) (pt y) j)
    (xz : Edge src dst (base R) (pt x) (pt z) k)
    (yz : Edge src dst (base R) (pt y) (pt z) i) (B : Set (Set V)) :
    ∀ t ∈ drawn R B, src t ∈ ({pt x,pt y,pt z} : Set (Node V)) →
      dst t ∈ ({pt x,pt y,pt z} : Set (Node V)) → t = j ∨ t = k ∨ t = i := by
  rintro t (ht|⟨T,_,v,_,rfl⟩) l r
  · have simple := coreSimple R
    have id (e) (he : e ∈ base R) {a b : Node V} (edge : Edge src dst (base R) a b e)
        (a' : src t = a) (b' : dst t = b) : t = e := by
      apply simple.2 t ht e he
      rw [a',b']
      exact edge.ends
    have rev (e) (he : e ∈ base R) {a b : Node V} (edge : Edge src dst (base R) a b e)
        (b' : src t = b) (a' : dst t = a) : t = e := by
      apply simple.2 t ht e he
      rw [a',b']
      exact edge.ends.symm
    rcases l with l|l|l <;> rcases r with r|r|r
    · exact (simple.1 t ht (l.trans r.symm)).elim
    · exact .inl (id j xy.mem xy l r)
    · exact .inr (.inl (id k xz.mem xz l r))
    · exact .inl (rev j xy.mem xy l r)
    · exact (simple.1 t ht (l.trans r.symm)).elim
    · exact .inr (.inr (id i yz.mem yz l r))
    · exact .inr (.inl (rev k xz.mem xz l r))
    · exact .inr (.inr (rev i yz.mem yz l r))
    exact (simple.1 t ht (l.trans r.symm)).elim
  simp [src,arm,pt] at l

end

end ruralDivisions_aux_Flap

def ruralDivisions_aux_embedded (G : Graph V E) (c : Fin 4 → V) :=
  ∃ D : Drawing G, D.image ⊆ (fun z : ℂ ↦ (z : Sphere)) '' Metric.closedBall 0 1 ∧
    Circular ((fun z : ℂ ↦ (z : Sphere)) '' Metric.sphere 0 1) (D.atV ∘ c)

/-- Restrict a drawing to an injectively relabelled subgraph. A point
shared by two surviving edges is still an endpoint of a surviving edge. -/
private theorem ruralDivisions_aux_restrict {W F : Type} {H : Graph W F}
    {φ : W → V} {ψ : F → E} (one : Injective φ) (two : Injective ψ)
    (left : ∀ i, G.tail (ψ i) = φ (H.tail i)) (right : ∀ i, G.head (ψ i) = φ (H.head i))
    {s : Fin 4 → W} (old : ruralDivisions_aux_embedded G (φ ∘ s)) :
    ruralDivisions_aux_embedded H s := by
  obtain ⟨D,inside,rim⟩ := old
  let v : W ↪ Sphere := ⟨D.atV ∘ φ,D.atV.injective.comp one⟩
  have shapes (e) : if H.tail e = H.head e then
      Curve (D.edge (ψ e)) ∧ v (H.tail e) ∈ D.edge (ψ e)
    else Arc (D.edge (ψ e)) (v (H.tail e)) (v (H.head e)) := by
    have h := D.shape (ψ e)
    simp only [left,right,one.eq_iff] at h
    exact h
  have ends (e w) (h : v w ∈ D.edge (ψ e)) : w = H.tail e ∨ w = H.head e := by
    have b := D.vertices (ψ e) (φ w) h
    rwa [left,right,one.eq_iff,one.eq_iff] at b
  have cut (e f) (ne : e ≠ f) : D.edge (ψ e) ∩ D.edge (ψ f) ⊆ Set.range v := by
    intro z hz
    obtain ⟨u,rfl⟩ := D.intersections _ _ (two.ne ne) hz
    rcases D.vertices (ψ e) u hz.1 with h|h
    · exact ⟨H.tail e,congrArg D.atV ((left _).symm.trans h.symm)⟩
    exact ⟨H.head e,congrArg D.atV ((right _).symm.trans h.symm)⟩
  refine ⟨⟨v,D.edge ∘ ψ,shapes,ends,cut⟩,Set.Subset.trans ?_ inside,rim⟩
  rintro z (⟨w,rfl⟩|hz)
  · exact .inl ⟨φ w,rfl⟩
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp hz
  exact .inr (Set.mem_iUnion.mpr ⟨ψ e,he⟩)

/-- Temporarily include the unused vertices when placing the stars. -/
def ruralDivisions_aux_allNodes {I : Type} (N : I → Set V) :
    Graph (I ⊕ V) {e : I × V // e.2 ∈ N e.1} :=
  ⟨fun e ↦ .inl e.val.1, fun e ↦ .inr e.val.2⟩

theorem ruralDivisions_aux_restrictNodes {D : Flaps V E}
    (div : division G c D)
    (draw : ruralDivisions_aux_embedded (ruralDivisions_aux_allNodes (D.nodes G c)) (Sum.inr ∘ c)) :
    rural G c D := by
  let N := D.nodes G c
  have live (j) : c j ∈ ⋃ i, N i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (div.1.symm.subset (Set.mem_univ (c j)))
    exact Set.mem_iUnion.mpr ⟨i,hi,.inl (.inl ⟨j,rfl⟩)⟩
  let φ : Fin D.count ⊕ ↥(⋃ i, N i) → Fin D.count ⊕ V := Sum.map id Subtype.val
  have one : Injective φ := by
    rintro (i|x) (j|y) eq <;> simp [φ] at eq ⊢
    · exact eq
    exact Subtype.ext eq
  refine ⟨div,live,?_⟩
  exact ruralDivisions_aux_restrict (H := incidence N) (s := fun i ↦ .inr ⟨c i,live i⟩)
    one Function.injective_id (fun _ ↦ rfl) (fun _ ↦ rfl) draw











end
end Disk
end GroupOptimization.DeltaModularIP
end
