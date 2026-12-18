import GroupOptimization.WallLines.Main
import GroupOptimization.WallSweep.Contacts
import GroupOptimization.GroupConstrainedIP.Lemmas.Sections
import GroupOptimization.GroupConstrainedIP.Lemmas.LiftChain

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs

section

variable {V E : Type} [Fintype V] [Fintype E] {D : GainMultidigraph V E Unit}
  {r s u v w l p W : ℕ}

namespace Residual

/-- View a cluster as a graph on the ambient vertex set, using only its own arcs. -/
def projectCluster (C : Cluster D w) : WallBridge.VertexCluster D.digraph w where
  nodes := C.part.nodes
  graph := graph D C.part
  sub := by
    rintro x y ⟨a,ha,rfl,rfl⟩
    exact ⟨(C.valid a ha).1,(C.valid a ha).2,a,rfl,rfl⟩
  inputs := C.I
  outputs := C.O
  incoming := fun _ hx ↦ terminals (.inl hx)
  outgoing := fun _ hx ↦ terminals (.inr hx)
  left := C.size.1
  right := C.size.2
  apart := C.apart
  linked := by
    intro I O hi ho eq
    obtain ⟨L,hs,ht,h⟩ := C.link I O hi ho eq
    have sub : (project L).arcGraph ≤ graph D C.part := by
      intro x y he
      obtain ⟨a,ha,hx,hy⟩ := (adjacency L x y).mp he
      exact ⟨a,h.2 ha,hx,hy⟩
    obtain ⟨U,hu,hv⟩ := WallBridge.transport (project L) sub
    exact ⟨U,hu.trans hs,hv.trans ((ends L).trans ht)⟩

def oneCluster (C : Cluster D w) : WallBridge.Chain D.digraph w 1 where
  cluster := fun _ ↦ projectCluster C
  distinct := fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim
  link := fun i h ↦ False.elim (by simp at h)
  from_out := by simp
  to_in := by simp
  avoids := by simp
  separate := by simp

theorem trackSubgraph (R : ArcLinkage D r) : (track R).Subgraph D := by
  rintro a ⟨i,ha⟩
  refine ⟨⟨i,?_⟩,⟨i,?_⟩⟩
  · rw [walk_verts_eq]
    exact List.mem_append_left _ (List.mem_map_of_mem ha)
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)

theorem closeWide (P : Chain D r 1 false) (R : ArcLinkage D r)
    (hr : R.starts ⊆ P.last) (ht : R.ends ⊆ P.first)
    {t : ℕ} (hs : 8*t ≤ r)
    (build : ∀ (H : _root_.Digraph V) (B : Finset (Finset V)),
      BrambleWall.SimpleIsIntersectingBramble H B → BrambleWall.SimpleHittingNumberGe B t →
        Nonempty (WallBridge.VertexCycle H w l)) (hl : 0 < l) :
    HasCycle D (P.graph.join (track R)) w l := by
  let C := P.cluster 0
  let Q := oneCluster C
  have ret : WallBridge.Returns Q (by decide) (project R) := by
    refine ⟨hr,?_⟩
    rw [ends]
    exact ht
  obtain ⟨B,hb,ho,_⟩ := WallBridge.closing_bramble Q (by decide) (project R) ret hs le_rfl
  obtain ⟨T⟩ := build _ B hb ho
  let F := C.part.join (track R)
  have hf : F.Subgraph D := by
    rintro a (ha|ha)
    · exact ⟨Or.inl (C.valid a ha).1,Or.inl (C.valid a ha).2⟩
    · exact ⟨Or.inr (trackSubgraph R a ha).1,Or.inr (trackSubgraph R a ha).2⟩
  have sub : Q.graph ⊔ (project R).arcGraph ≤ graph D F := by
    rintro x y ((⟨i,h⟩|⟨i,h,_⟩)|h)
    · change (graph D C.part).Adj x y at h
      obtain ⟨a,ha,hx,hy⟩ := h
      exact ⟨a,Or.inl ha,hx,hy⟩
    · simp at h
    · obtain ⟨a,ha,hx,hy⟩ := (adjacency R _ _).mp h
      exact ⟨a,Or.inr ha,hx,hy⟩
  obtain ⟨U,hu⟩ := liftCycle hf sub hl T
  refine ⟨U,fun x h ↦ ?_,fun a h ↦ ?_⟩
  · exact (hu.1 h).imp_left fun hx ↦ Or.inl ⟨0,Set.mem_univ _,hx⟩
  · exact (hu.2 h).imp_left fun ha ↦ Or.inl ⟨0,Set.mem_univ _,ha⟩

end Residual

/-- Lemma C.1 (Closing a path). The union of a long, wide path of well-linked sets
and the given return linkage contains a cycle of length ℓ and width w. A fixed-height
tower bounds all three computable parameters. -/
theorem closingPath :
    ∃ (r W p : ℕ × ℕ → ℕ) (h : ℕ), Computable r ∧ Computable W ∧ Computable p ∧
      ∀ w l : ℕ, 2 ≤ w → 2 ≤ l →
      let i := (w,l)
      r i ≤ W i ∧ max (W i) (p i) ≤ Elementary.tower h (w*l) ∧
      0 < p i ∧ 0 < r i ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit)
        (P : Chain D (W i) (p i) false) (R : ArcLinkage D (r i)),
        R.starts ⊆ P.last → R.ends ⊆ P.first →
        HasCycle D (P.graph.join (track R)) w l := by
  obtain ⟨t,_,⟨h,hb⟩,build⟩ := linkedCycleConstruction
  let f (i : ℕ × ℕ) := Elementary.tower (h+3) (i.1*i.2)
  have hf : Computable f :=
    ((Elementary.tower_primrec _).comp (Primrec.nat_mul.comp Primrec.fst Primrec.snd)).to_comp
  refine ⟨f,f,fun _ ↦ 1,h+3,hf,hf,(Primrec.const _).to_comp,?_⟩
  intro w l hw hl
  have ge := Elementary.two_le (h+3) (w*l)
  have hs : 8*t (w,l) ≤ f (w,l) := by
    have b := hb w l
    rw [Nat.mul_comm] at b
    have double (n : ℕ) : Elementary.tower n (w*l) + Elementary.tower n (w*l) ≤
        Elementary.tower (n+1) (w*l) := Elementary.twice _
    have d := double h
    have d' := double (h+1)
    have d'' := double (h+2)
    dsimp only [f]
    norm_num [Nat.add_assoc] at d' d''
    omega
  refine ⟨le_rfl,max_le le_rfl (Nat.le_trans (by decide : 1 ≤ 2) ge),Nat.one_pos,?_,?_⟩
  · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) ge
  intro V E _ _ D P R hr ht
  exact Residual.closeWide P R hr ht hs (build w l hw hl V) (by omega)

/-- Ordered paths before Claim C.A. A consecutive subpath may be a single vertex. -/
def Segment (x y : ArcPath D) :=
  x.toWalk.verts <:+: y.toWalk.verts ∧ x.arcs <:+: y.arcs

/-- Ordered paths before Claim C.A. The index of x in the line's vertex sequence. -/
def position (P : ArcPath D) (x : V) := P.toWalk.verts.idxOf x

/-- Claim C.A. Along each line the visits by the successive paths are strictly ordered. -/
def Visits (L : ArcLinkage D u) (T : ArcLinkage D v) :=
  ∀ i, let P := L.path i
       (∀ j, ∃ x ∈ P.toWalk.verts, x ∈ (T.path j).toWalk.verts) ∧
       ∀ j k, j < k → ∀ x ∈ P.toWalk.verts, ∀ y ∈ P.toWalk.verts,
         x ∈ (T.path j).toWalk.verts → y ∈ (T.path k).toWalk.verts → position P x < position P y

/-- Claim C.A. Cut each line at its first and last contacts. -/
def Hulls (L : ArcLinkage D u) (T : ArcLinkage D v) (H : ArcLinkage D u) :=
  ∀ i, Segment (H.path i) (L.path i) ∧ T.UsesVertex (H.path i).start ∧
    T.UsesVertex (H.path i).finish ∧
    ∀ x ∈ (L.path i).toWalk.verts, T.UsesVertex x → x ∈ (H.path i).toWalk.verts

/-- Equation (C.1). The number of lines for width s and length ℓ. -/
def lineCount (s l : ℕ) := s*(l+1)

/-- Equation (C.1). The required number of ordered paths. -/
def orderedCount (s l : ℕ) := l*((s-1)*lineCount s l+1)

/-- Claim C.A (First visits). In the proof of Lemma C.1 the hulls and ordered paths
of (C.1) contain a path of ℓ well-linked sets of width s. Its extreme terminal sets
come from disjoint collections of hulls. -/
theorem firstVisits :
    ∀ s l : ℕ, 1 ≤ s → 2 ≤ l →
      let u := lineCount s l
      let v := orderedCount s l
      ∀ (L H : ArcLinkage D u) (T : ArcLinkage D v), Visits L T → Hulls L T H →
        ∃ P : Chain D s l false, P.graph.inside ((track H).join (track T)) ∧
          P.first ⊆ H.starts ∧ P.last ⊆ H.ends ∧
          ∀ i, (H.path i).start ∈ P.first → (H.path i).finish ∉ P.last := by
  intro s l hs hl u v L H T vis hull
  have finish (i) : ((Residual.project H).paths i).finish = (H.path i).finish := by
    change (H.path i).toWalk.verts.getLast _ = _
    simp [walk_verts_eq]
  have ordered : FenceTraversals.OrderedTraversals (Residual.project H) (Residual.project T) := by
    constructor
    · intro i j
      obtain ⟨x,hx,hj⟩ := (vis i).1 j
      exact ⟨x,(hull i).2.2.2 x hx ⟨j,hj⟩,hj⟩
    · intro i j k hjk
      exact WallBridge.Visits.ordered_subpath (P := (Residual.project L).paths i)
        (hull i).1.1 ((vis i).2 j k hjk)
  have touched : ∀ i, (Residual.project T).UsesVertex ((Residual.project H).paths i).start ∧
      (Residual.project T).UsesVertex ((Residual.project H).paths i).finish :=
    fun i ↦ ⟨(hull i).2.1,by rw [finish]; exact (hull i).2.2.1⟩
  obtain ⟨P,_,_,f,g,apart,hf,hg⟩ := WallBridge.Visits.first_visits hs hl ordered touched
  let F := (track H).join (track T)
  have sub : F.Subgraph D := by
    rintro a (ha|ha)
    · exact ⟨Or.inl (Residual.trackSubgraph H a ha).1,Or.inl (Residual.trackSubgraph H a ha).2⟩
    · exact ⟨Or.inr (Residual.trackSubgraph T a ha).1,Or.inr (Residual.trackSubgraph T a ha).2⟩
  have adj : (Residual.project H).arcGraph ⊔ (Residual.project T).arcGraph ≤
      Residual.graph D F := by
    rintro x y (h|h)
    · obtain ⟨a,ha,hx,hy⟩ := (Residual.adjacency H _ _).mp h
      exact ⟨a,Or.inl ha,hx,hy⟩
    · obtain ⟨a,ha,hx,hy⟩ := (Residual.adjacency T _ _).mp h
      exact ⟨a,Or.inr ha,hx,hy⟩
  obtain ⟨Q,inside,fi,la⟩ := Residual.liftChain sub adj (by omega) P
  rw [hf] at fi
  rw [hg] at la
  have la : Q.last = Finset.univ.image (fun b ↦ (H.path (g b)).finish) :=
    la.trans (Finset.image_congr fun b _ ↦ finish (g b))
  refine ⟨Q,inside,?_,?_,?_⟩
  · rw [fi]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨f i,Finset.mem_univ _,rfl⟩
  · rw [la]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨g i,Finset.mem_univ _,rfl⟩
  · rw [fi,la]
    intro i hi hi'
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hi'
    have same (j) (x : V) (hx : x ∈ (H.path j).toWalk.verts)
        (hy : x ∈ (H.path i).toWalk.verts) : j = i :=
      by_contra fun ne ↦ H.disjoint ne hx hy
    change (H.path (f a)).start = (H.path i).start at ha
    have ea : f a = i := same (f a) _ (start_mem_verts _) (ha.symm ▸ start_mem_verts _)
    have eb : g b = i := same (g b) _ (finish_mem_verts _) (hb.symm ▸ finish_mem_verts _)
    exact apart a b (ea.trans eb.symm)

/-- Claim C.B. All arcs of the linkage outside the reference graph are indispensable
in the union for the same terminal sets. -/
def Needed (F : Region V E) (R : ArcLinkage D r) :=
  ∀ T : ArcLinkage D r, T.starts = R.starts → T.ends = R.ends →
    (track T).inside (F.join (track R)) → (track R).edges \ F.edges ⊆ (track T).edges

/-- Equation (C.2). The suffix condition is equivalent to closure along each surviving arc. -/
def ResidualOrder (F : Region V E) (R : ArcLinkage D r) (d : V → ℤ) (X : ℤ → Finset V) :=
  (∀ a ∈ (track R).edges, d (D.tail a) ≤ d (D.head a) ∧
    (a ∉ F.edges → d (D.tail a) < d (D.head a))) ∧
  ∀ b, (X b).card ≤ r ∧ ∀ a ∈ F.edges, D.tail a ∉ X b → D.head a ∉ X b →
    d (D.tail a) ≤ b → d (D.head a) ≤ b

namespace Residual

open DirectedPaths

/-- Any full linkage after forgetting parallel copies must still require each indispensable
arc, even when the remaining graph retains some copies of the same ordered pair. -/
theorem forced {F : Region V E} {R : ArcLinkage D r} (hf : F.Subgraph D) (hr : Needed F R)
    {a : E} (ha : a ∈ (track R).edges) (hn : a ∉ F.edges)
    {H : _root_.Digraph V} (L : Linkage H r)
    (hs : L.starts = (project R).starts) (ht : L.ends = (project R).ends)
    (he : ∀ x y, H.Adj x y → ∃ b ∈ (F.join (track R)).edges \ {a},
      D.tail b = x ∧ D.head b = y) : False := by
  choose p h₁ h₂ hv hi using fun i ↦ liftPath he (L.paths i)
  let U : ArcLinkage D r := ⟨p,fun i j hij ↦ by simpa only [hv] using L.disjoint hij⟩
  have hs' : U.starts = R.starts := by
    change U.starts = (project R).starts
    rw [← hs]
    simp only [U,ArcLinkage.starts,h₁,Linkage.starts]
  have ht' : U.ends = R.ends := by
    rw [← ends R,← ht]
    simp only [U,ArcLinkage.ends,h₂,Linkage.ends]
  have ok (b) (hb : b ∈ (track U).edges) : b ∈ (F.join (track R)).edges \ {a} := by
    obtain ⟨i,h⟩ := hb
    exact hi i b h
  have inside : (track U).inside (F.join (track R)) := by
    refine ⟨?_,fun b hb ↦ (ok b hb).1⟩
    rintro x ⟨i,hx⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · right
      have : (U.path i).start ∈ R.starts := hs' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp this
      exact ⟨j,hj ▸ start_mem_verts _⟩
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      rcases (ok b ⟨i,hb⟩).1 with h | ⟨j,hj⟩
      · exact Or.inl (hf b h).2
      · exact Or.inr ⟨j,head_mem_verts _ hj⟩
  exact (ok a (hr U hs' ht' inside ⟨ha,hn⟩)).2 rfl

theorem minimal {F : Region V E} {R : ArcLinkage D r} (hf : F.Subgraph D) (hr : Needed F R) :
    RelMinimal (project R) (graph D F) := by
  rintro x y h hF ⟨L,hs,ht⟩
  obtain ⟨a,ha,rfl,rfl⟩ := (adjacency R x y).mp h
  refine forced hf hr ha (fun e ↦ hF ⟨a,e,rfl,rfl⟩) L hs ht ?_
  rintro u v ⟨h₁,h₂⟩
  have good (b) (hb : b ∈ (F.join (track R)).edges) (hu : D.tail b = u) (hv : D.head b = v) :
      b ∈ (F.join (track R)).edges \ {a} := by
    refine ⟨hb,?_⟩
    rintro (rfl : b = a)
    exact h₂ (Prod.ext hu.symm hv.symm)
  rcases h₁ with ⟨b,hb,hu,hv⟩ | h₁
  · exact ⟨b,good b (Or.inl hb) hu hv,hu,hv⟩
  · obtain ⟨b,hb,hu,hv⟩ := (adjacency R u v).mp h₁
    exact ⟨b,good b (Or.inr hb) hu hv,hu,hv⟩

end Residual

/-- Claim C.B (Residual order). Assume the reference subgraph and indispensable arcs
of Lemma C.1. The order increases strictly on indispensable arcs. At every cutoff,
after at most r exceptional vertices, the part at or below the cutoff is a suffix
on every surviving path in the reference subgraph. -/
theorem residualOrder :
    ∀ (F : Region V E) (R : ArcLinkage D r), F.Subgraph D → Needed F R →
      ∃ d X, ResidualOrder F R d X := by
  intro F R hf hr
  let H := Residual.graph D F
  let U := Residual.project R
  have hle : H ≤ D.digraph := by
    rintro x y ⟨a,_,h⟩
    exact ⟨a,h⟩
  obtain ⟨b,hb,he,hc⟩ := DirectedPaths.residualOrdering _ r U H hle (Residual.minimal hf hr)
  refine ⟨DirectedPaths.residualTime b,DirectedPaths.residualCut b,?_,?_⟩
  · intro a ha
    have hu := (Residual.adjacency R _ _).mpr ⟨a,ha,rfl,rfl⟩
    obtain ⟨_,h₁,h₂,h₃⟩ := he _ _ hu
    refine ⟨h₁.trans h₂,fun hn ↦ lt_of_lt_of_le (h₃ ?_) h₂⟩
    rintro ⟨c,cf,ct,ch⟩
    let L : DirectedPaths.Linkage U.arcGraph r :=
      ⟨fun i ↦ ⟨⟨(U.paths i).verts,(U.paths i).nonempty,by
          apply List.isChain_iff_getElem.mpr
          intro j hj
          have hz : j < ((U.paths i).verts.zip (U.paths i).verts.tail).length := by
            simp only [List.length_zip,List.length_tail,lt_min_iff]
            omega
          exact ⟨i,by simpa only [DirectedPaths.DirWalk.HasArc,List.getElem_zip,List.getElem_tail] using List.getElem_mem hz⟩⟩,
        (U.paths i).nodup⟩,U.disjoint⟩
    refine Residual.forced hf hr ha hn L rfl rfl ?_
    intro x y h
    obtain ⟨d,hd,rfl,rfl⟩ := (Residual.adjacency R x y).mp h
    by_cases hda : d = a
    · subst d
      exact ⟨c,⟨Or.inl cf,fun h ↦ hn ((show c = a from h) ▸ cf)⟩,ct,ch⟩
    exact ⟨d,⟨Or.inr hd,hda⟩,rfl,rfl⟩
  · intro t
    refine ⟨(hc t).1,?_⟩
    intro a ha _ hn ht
    have h := hb.2 (.inr (D.tail a)) (.inl (D.head a)) (Or.inr ⟨a,ha,rfl,rfl⟩)
    by_contra! bad
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans ht,bad⟩)

/-- Lemma C.2. Take subpaths of distinct members. -/
def SectionsOf (A : ArcLinkage D u) (B : ArcLinkage D v) :=
  ∃ f : Fin u ↪ Fin v, ∀ i, Segment (A.path i) (B.path (f i))

/-- Lemma C.2. Select whole paths, without shortening. -/
def Selected (A : ArcLinkage D u) (B : ArcLinkage D v) :=
  ∃ f : Fin u ↪ Fin v, ∀ i, A.path i = B.path (f i)

/-- Lemma C.2. Take whole lines from A, possibly shortened ordered paths from B,
and whole spare paths from B. -/
def Intersections {i j : ℕ} (A : ArcLinkage D i) (B : ArcLinkage D j) (u v s : ℕ) :=
  ∃ (L H : ArcLinkage D u) (T : ArcLinkage D v) (S : ArcLinkage D s),
    Selected L A ∧ SectionsOf T B ∧ Selected S B ∧ Visits L T ∧ Hulls L T H ∧
      Disjoint (track S).nodes ((track T).nodes ∪ (track H).nodes)

namespace Residual
open WallBridge

omit [Fintype V] [Fintype E] in
private theorem fromSupply {i j : ℕ} {A : ArcLinkage D i} {B : ArcLinkage D j}
    (hv : 0 < v) (supply : Contacts.Supply (project A) (project B) u v s) :
    Intersections A B u v s := by
  obtain ⟨L',T',S',⟨l,hl⟩,ho,⟨e,f,_,he,hf⟩,ht,hm⟩ := supply
  obtain ⟨L,hL,hline⟩ := wholePaths A L' l hl
  obtain ⟨T,hT,htrav⟩ := sections B T' e he
  obtain ⟨S,hS,hspare⟩ := wholePaths B S' f hf
  subst L' T' S'
  obtain ⟨J,hJ,hvtx⟩ := contacts _ _ hv ho
  obtain ⟨H,hH,hseg⟩ := sections L J id (fun i ↦ (hJ i).1)
  subst J
  refine ⟨L,H,T,S,⟨l,hline⟩,⟨e,htrav⟩,⟨f,hspare⟩,?_,?_,?_⟩
  · intro i
    exact ⟨ho.1 i,fun j k hjk _ hx _ hy ↦ precedes (ho.2 i j k hjk) hx hy⟩
  · intro i
    obtain ⟨hs,hf⟩ := Visits.hull_endpoints hJ i
    have finish : ((project H).paths i).finish = (H.path i).finish := by
      change (H.path i).toWalk.verts.getLast _ = _
      simp [walk_verts_eq]
    rw [finish] at hf
    exact ⟨hseg i,hs,hf,hvtx i⟩
  · apply Set.disjoint_left.mpr
    rintro x hx (hy|⟨i,hy⟩)
    · exact ht x hx hy
    · exact hm i x hx (((hJ i).2 x).mp hy)

end Residual

namespace OrderedIntersections

/-- Lemma C.2. For (u,v,s), take z = u(v+s) subpaths from the first linkage. -/
def z (a : ℕ × ℕ × ℕ) :=
  let (u, v, s) := a
  u * (v + s)

/-- Lemma C.2. The number D of rounds in the ordered-intersection argument. -/
def rounds (a : ℕ × ℕ × ℕ) :=
  let (u, v, s) := a
  2 ^ z (u, v, s) * (v + s)

/-- Lemma C.2. The other linkage supplies K times the number of return paths. -/
def K (a : ℕ × ℕ × ℕ) :=
  let (u, v, s) := a
  let z := z (u, v, s)
  let D := rounds (u, v, s)
  (z + 3) * D + u * D ^ z

end OrderedIntersections

open OrderedIntersections in
/-- Lemma C.2 (Ordered intersections). Assume each arc of the return linkage R outside
the reference family F is indispensable relative to F. The explicit computable z and K
above have elementary bounds. For intersecting subpaths on distinct carriers, these
sizes suffice in one of the two orientations, A then B or B then A, to give u lines,
v ordered paths and s spare paths missing the ordered paths and the hulls. -/
theorem orderedIntersections :
    ∃ h : ℕ, Computable z ∧ Computable K ∧
      ∀ u v s : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ s →
        let i := (u,v,s)
        0 < z i ∧ 0 < K i ∧ max (z i) (K i) ≤ Elementary.tower h (u+v+s) ∧
        ∀ (V E : Type) [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit)
          (r f : ℕ) (R : ArcLinkage D r) (F : ArcLinkage D f)
          (A : ArcLinkage D (z i)) (B : ArcLinkage D (K i*r)),
          Needed (track F) R → SectionsOf A R → SectionsOf B F →
          (∀ a b, ∃ x ∈ (A.path a).toWalk.verts, x ∈ (B.path b).toWalk.verts) →
          Intersections A B u v s ∨ Intersections B A u v s := by
  obtain ⟨pz,pk,gz,gk⟩ := WallBridge.Sweep.growth
  obtain ⟨h,bound⟩ := gz.max gk
  refine ⟨h,pz.to_comp,pk.to_comp,?_⟩
  intro u v s hu hv _ i
  obtain ⟨hz,hk⟩ := WallBridge.Sweep.positive (s := s) hu hv
  refine ⟨hz,hk,bound i,?_⟩
  intro V E _ _ D r n R F A B need hA hB meet
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have eq : (Residual.project F).arcGraph = Residual.graph D (track F) := by
    ext x y
    exact Residual.adjacency F x y
  have min : DirectedPaths.RelMinimal (Residual.project R) (Residual.project F).arcGraph :=
    eq.symm ▸ Residual.minimal (Residual.trackSubgraph F) need
  have sel := WallBridge.Sweep.ordered_intersections (s := s) hu hv
    (Residual.project R) (Residual.project F) min (Residual.project A) (Residual.project B)
    ⟨a,fun j ↦ (ha j).1⟩ ⟨b,fun j ↦ (hb j).1⟩ meet
  exact sel.imp (Residual.fromSupply hv) (Residual.fromSupply hv)

end

/-- Claims C.C and C.D. Only the requested width w and length ℓ are independent.
The proof of Lemma C.1 determines all subsequent sizes. -/
structure ClosingSizes where
  w : ℕ
  l : ℕ
  width : 2 ≤ w
  length : 2 ≤ l

namespace ClosingSizes

variable (a : ClosingSizes)

/-- Equation (C.1) at s = w. Number of lines. -/
def u := lineCount a.w a.l

/-- Equation (C.1) at s = w. Number of ordered paths. -/
def v := orderedCount a.w a.l

/-- Claim C.D. Carriers for the lines and the spare paths. -/
def b := a.u + a.w

/-- Lemma C.2. Number of contacts at the chosen parameters. -/
def z := OrderedIntersections.z (a.u,a.v,a.w)

/-- Lemma C.2. Multiplier for the second family of paths. -/
def K := OrderedIntersections.K (a.u,a.v,a.w)

/-- Claim C.D. Number of middle blocks. -/
def n := 2*a.v*Nat.choose a.b a.u*Nat.choose a.b a.w

/-- Claim C.C. Include w outer blocks at each end. -/
def η := a.n + 2*a.w

/-- Claim C.C. Returns common to all the block centers. -/
def g := a.z + a.b

/-- Claim C.C. Initial return linkage size. -/
def r := a.g + 3*a.w*a.η

/-- Claim C.D. Width needed for the surviving through paths. -/
def W := 2*a.r + 2^a.g*max a.b (a.K*a.r)

/-- Claim C.C. Count the extreme samples and the gaps between successive samples. -/
def p := 2*a.η + (2*a.η-1)*((2*a.r+1)*((a.r+1)*(a.u+4)+4))

end ClosingSizes

variable {V E : Type} [Fintype V] [Fintype E] {D : GainMultidigraph V E Unit}
  {r s u v w l p W : ℕ}

/-- Claims C.C and C.D. Vertex-trimmed clusters with joining paths absorbed, through paths J and
rerouted returns R, indispensable relative to both reference graphs. -/
structure Closing (D : GainMultidigraph V E Unit) (a : ClosingSizes) where
  P : Chain D a.W a.p false
  R : ArcLinkage D a.r
  J : ArcLinkage D a.W
  d : V → ℤ
  X : ℤ → Finset V
  trimmed : P.VertexTrimmed
  short : ∀ i L, P.join i = some L → ∀ j, (L.path j).arcs.length = 1
  forward : (track J).inside P.graph ∧ J.starts = P.first ∧ J.ends = P.last
  back : R.starts ⊆ P.last ∧ R.ends ⊆ P.first
  needed : Needed P.graph R ∧ Needed (track J) R
  order : ResidualOrder P.graph R d X

variable {a : ClosingSizes}

/-- Claim C.C. Block i runs from cluster f i through f i + u + 3 inclusive.
Margin two selects its central u clusters, from f i + 2 through f i + u + 1. -/
def Block (C : Closing D a) (f : Fin a.η → ℕ) (i : Fin a.η) (margin : ℕ) :=
  {x | ∃ j : Fin a.p, f i + margin ≤ j.val ∧ j.val + margin < f i + a.u + 4 ∧
    x ∈ (C.P.cluster j).part.nodes}

/-- Claim C.C. The block ranges decrease strictly, and the same g returns hit all centers. -/
def Opposite (C : Closing D a) (f : Fin a.η → ℕ) (g : Fin a.g ↪ Fin a.r) :=
  (∀ i, f i + a.u + 4 ≤ a.p) ∧
  (∀ i j, i < j → f i + a.u + 4 ≤ f j ∧
    ∀ x ∈ Block C f i 0, ∀ y ∈ Block C f j 0, C.d y < C.d x) ∧
  ∀ i j, ∃ x ∈ Block C f i 2, x ∈ (C.R.path (g j)).toWalk.verts

namespace Closing

open Residual DirectedPaths WallBridge.Blocks

variable (C : Closing D a)

def link (i : Fin a.p) (h : false = true ∨ i.val + 1 < a.p) :=
  (C.P.join i).get ((C.P.existsJoin i).mpr h)

theorem join_eq (i h) : C.P.join i = some (C.link i h) := (Option.some_get _).symm

def path : WallBridge.Chain D.digraph a.W a.p where
  cluster i := projectCluster (C.P.cluster i)
  distinct := C.P.apart
  link i h := project (C.link i h)
  from_out i h := (C.P.ends _ _ (C.join_eq i h)).1
  to_in i h := by rw [ends,(C.P.ends _ _ (C.join_eq i h)).2,Residual.next]; rfl
  avoids i h := C.P.interiors i _ (C.join_eq i h)
  separate i h j g ne v hv := Set.disjoint_left.mp
    (C.P.separate i j _ _ ne (C.join_eq i h) (C.join_eq j g)) hv

theorem edges (x y : V) :
    C.path.graph.Adj x y ↔ ∃ b ∈ C.P.graph.edges, D.tail b = x ∧ D.head b = y := by
  constructor
  · rintro (⟨i,b,hb,hx,hy⟩|⟨i,h,he⟩)
    · exact ⟨b,.inl ⟨i,Set.mem_univ _,hb⟩,hx,hy⟩
    · obtain ⟨b,hb,hx,hy⟩ := (adjacency (C.link i h) x y).mp he
      exact ⟨b,.inr ⟨i,Set.mem_univ _,_,C.join_eq i h,hb⟩,hx,hy⟩
  · rintro ⟨b,(⟨i,_,hb⟩|⟨i,_,L,h,hb⟩),hx,hy⟩
    · exact .inl ⟨i,b,hb,hx,hy⟩
    · have hi := (C.P.existsJoin i).mp (by simp [h])
      obtain rfl := Option.some.inj (h.symm.trans (C.join_eq i hi))
      exact .inr ⟨i,hi,(adjacency _ _ _).mpr ⟨b,hb,hx,hy⟩⟩

def timing : Timing C.path (project C.R) where
  d := C.d
  X := C.X
  step := by
    intro x y he
    obtain ⟨b,hb,rfl,rfl⟩ := (adjacency _ x y).mp he
    obtain ⟨le,lt⟩ := C.order.1 b hb
    exact ⟨le,fun hn ↦ lt (fun h ↦ hn ((C.edges _ _).mpr ⟨b,h,rfl,rfl⟩))⟩
  cut := by
    intro b
    obtain ⟨hc,step⟩ := C.order.2 b
    refine ⟨hc,?_⟩
    intro P hav i j hij hi
    let l := P.verts
    have go (s t : ℕ) (hs : s < l.length) (ht : t < l.length) (hst : s ≤ t)
        (hlo : C.d l[s] ≤ b) : C.d l[t] ≤ b := by
      induction t with
      | zero =>
        obtain rfl : s = 0 := by omega
        exact hlo
      | succ t ih =>
        rcases Nat.lt_or_eq_of_le hst with h | h
        · have ht' : t < l.length := by omega
          have hadj := (List.isChain_iff_getElem.mp P.chain) t ht
          obtain ⟨e,he,hx,hy⟩ := (C.edges _ _).mp hadj
          have hh := step e he
          rw [hx,hy] at hh
          exact hh (hav _ (List.getElem_mem ht')) (hav _ (List.getElem_mem ht)) (ih ht' (by omega))
        · subst s
          exact hlo
    exact go i j i.isLt j.isLt hij hi

private theorem reaches {F : Region V E} {x y : V} {l : List E}
    (h : Follows D x l y) (he : ∀ e ∈ l, e ∈ F.edges)
    {v : V} (hv : v ∈ x :: l.map D.head) :
    Relation.ReflTransGen (graph D F).Adj x v ∧ Relation.ReflTransGen (graph D F).Adj v y := by
  have full {x y : V} {l : List E} (h : Follows D x l y) (he : ∀ e ∈ l, e ∈ F.edges) :
      Relation.ReflTransGen (graph D F).Adj x y := by
    induction l generalizing x with
    | nil => exact (show x = y from h) ▸ Relation.ReflTransGen.refl
    | cons e l ih =>
      exact .head ⟨e,he e (by simp),h.1,rfl⟩ (ih h.2 fun i hi ↦ he i (List.mem_cons_of_mem e hi))
  induction l generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨.refl,full h he⟩
  | cons e l ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨.refl,full h he⟩
    obtain ⟨left,right⟩ := ih h.2 (fun i hi ↦ he i (List.mem_cons_of_mem e hi)) hv
    exact ⟨.head ⟨e,he e (by simp),h.1,rfl⟩ left,right⟩

theorem normal : Normal C.path where
  direct := by
    intro i h j
    let P := (C.link i h).path j
    obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (C.short i _ (C.join_eq i h) j)
    change P.arcs = [e] at he
    change P.toWalk.verts = [P.start,P.toWalk.verts.getLast _]
    simp [Walk.verts,he]
  enters := by
    intro i x hx
    obtain ⟨p,⟨hs,_,he,_⟩,hp⟩ := C.trimmed i x hx
    exact ⟨p.start,hs,(reaches (F := (C.P.cluster i).part) p.follows he hp).1⟩
  exits := by
    intro i x hx
    obtain ⟨p,⟨_,ht,he,_⟩,hp⟩ := C.trimmed i x hx
    exact ⟨p.finish,ht,(reaches (F := (C.P.cluster i).part) p.follows he hp).2⟩

theorem unionSub : (C.P.graph.join (track C.R)).Subgraph D := by
    rintro b ((⟨i,hi,hb⟩|⟨i,hi,L,h,hb⟩)|hb)
    · obtain ⟨s,t⟩ := (C.P.cluster i).valid _ hb
      exact ⟨.inl (.inl ⟨i,hi,s⟩),.inl (.inl ⟨i,hi,t⟩)⟩
    · obtain ⟨s,t⟩ := trackSubgraph L _ hb
      exact ⟨.inl (.inr ⟨i,hi,L,h,s⟩),.inl (.inr ⟨i,hi,L,h,t⟩)⟩
    · obtain ⟨s,t⟩ := trackSubgraph C.R _ hb
      exact ⟨.inr s,.inr t⟩

theorem lift (U : WallBridge.VertexCycle (C.path.graph ⊔ (project C.R).arcGraph) a.w a.l) :
    HasCycle D (C.P.graph.join (track C.R)) a.w a.l := by
  have sub := C.unionSub
  refine liftCycle sub ?_ (lt_of_lt_of_le (by decide : 0 < 2) a.length) U
  rintro x y (h|h)
  · obtain ⟨b,hb,hx,hy⟩ := (C.edges x y).mp h
    exact ⟨b,.inl hb,hx,hy⟩
  · obtain ⟨b,hb,hx,hy⟩ := (adjacency _ x y).mp h
    exact ⟨b,.inr hb,hx,hy⟩

end Closing

/-- Claim C.C (Opposite orders). Under the sample sizes, trimming and residual orders
in the proof of Lemma C.1 either the union contains the desired cycle or η blocks
of u + 4 consecutive clusters have strictly descending order ranges, with the same g returns
meeting the central u clusters in each group. -/
theorem oppositeOrders :
    ∀ C : Closing D a,
      HasCycle D (C.P.graph.join (track C.R)) a.w a.l ∨ ∃ f g, Opposite C f g := by
  intro C
  have hw := a.width
  have hl := a.length
  have hη : 0 < a.η := by rw [ClosingSizes.η]; omega
  have hr : 3*a.w ≤ a.r := by
    rw [ClosingSizes.r]
    exact (Nat.le_mul_of_pos_right _ hη).trans (Nat.le_add_left _ _)
  have hu : a.l ≤ a.u := by
    rw [ClosingSizes.u,lineCount]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hK : 2 ≤ a.K := by
    let rounds := OrderedIntersections.rounds (a.u,a.v,a.w)
    have hd : 0 < rounds := by
      unfold rounds OrderedIntersections.rounds
      have : 0 < a.w := by omega
      positivity
    change 2 ≤ (a.z+3)*rounds + a.u*rounds^a.z
    exact ((show 2 ≤ a.z+3 by omega).trans (Nat.le_mul_of_pos_right _ hd)).trans
      (Nat.le_add_right _ _)
  have hW : 3*a.r < a.W := by
    have h := (Nat.mul_le_mul_right a.r hK).trans
      ((le_max_right a.b _).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a.g)))
    rw [ClosingSizes.W]
    omega
  have hg : a.g+a.η*(3*a.w-1) ≤ a.r := by
    rw [ClosingSizes.r,Nat.mul_comm a.η]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  have fit : WallBridge.Blocks.clusters a.r a.u a.η ≤ a.p := by
    rw [ClosingSizes.p,WallBridge.Blocks.clusters,WallBridge.Blocks.spacing,WallBridge.Blocks.run,
      WallBridge.Blocks.space,Nat.mul_add (2*a.η-1) 1,Nat.mul_one]
    omega
  have ret : WallBridge.Returns C.path C.P.pos (Residual.project C.R) := by
    exact ⟨C.back.1,by rw [Residual.ends]; exact C.back.2⟩
  rcases WallBridge.Blocks.opposite (l := a.l) C.timing C.normal C.P.pos ret hr hW
      (by omega) hu hg fit with ⟨⟨U⟩⟩ | ⟨⟨B⟩⟩
  · exact Or.inl (C.lift U)
  let f := fun i ↦ (B.block i).start
  have mem (i x) (hx : x ∈ Block C f i 0) : x ∈ (B.block i).area C.path := by
    obtain ⟨j,hj,hj',hv⟩ := hx
    apply ((B.block i).mem (P := C.path) (i := j) hv).mpr
    dsimp only [f] at hj hj'
    omega
  refine Or.inr ⟨f,B.kept,?_,?_,?_⟩
  · intro i
    simpa [f,Nat.add_assoc] using (B.block i).ok
  · intro i j hij
    exact ⟨by simpa [f,Nat.add_assoc] using B.order i j hij,
      fun x hx y hy ↦ B.reverse i j hij x (mem i x hx) y (mem j y hy)⟩
  · intro i j
    obtain ⟨x,hx,q,hq⟩ := B.meets i j
    refine ⟨x,⟨((B.block i).central B.pos).idx q,?_,?_,hq⟩,hx⟩ <;>
      simp only [f,WallBridge.Blocks.Window.idx,WallBridge.Blocks.Window.central] <;> omega

/-- Claim C.D. Each selected subpath is a segment of a distinct allowed carrier.
Its vertices are precisely the vertices of the carrier in Y. -/
def Slices {m : ℕ} (Y : Set V) (L : ArcLinkage D m) (T : ArcLinkage D r) (ok : Fin r → Prop) :=
  ∃ f : Fin m ↪ Fin r, ∀ i, ok (f i) ∧ Segment (L.path i) (T.path (f i)) ∧
    ∀ x, x ∈ (L.path i).toWalk.verts ↔ (x ∈ Y ∧ x ∈ (T.path (f i)).toWalk.verts)

/-- Claim C.D. The n middle blocks omit w outer blocks on each side. -/
def middleBlocks (C : Closing D a) (f : Fin a.η → ℕ) :=
  {x | ∃ i : Fin a.η, a.w ≤ i.val ∧ i.val < a.w+a.n ∧ x ∈ Block C f i 0}

/-- Claim C.D. The vertices in the closed order interval spanning the middle blocks. -/
def Closing.Y (C : Closing D a) (lo hi : ℤ) := {x | lo ≤ C.d x ∧ C.d x ≤ hi}

/-- Claim C.D. Retain the common returns of Claim C.C, restricted to Y by Slices. -/
def retainedReturns (g : Fin a.g ↪ Fin a.r) (i : Fin a.r) := i ∈ Set.range g

/-- Claim C.D. Through paths missing the two exceptional sets survive. -/
def survivingForward (C : Closing D a) (lo hi : ℤ) (i : Fin a.W) :=
  (C.J.path i).toWalk.Avoids (C.X (lo-1) ∪ C.X hi)

namespace Closing
open Residual DirectedPaths OrderedReturns WallBridge.Blocks WallBridge.Lines

variable (C : Closing D a)

def layout (f : Fin a.η → ℕ) (g : Fin a.g ↪ Fin a.r) (h : Opposite C f g) :
    Layout C.timing a.η a.u a.g := by
  have hu : 0 < a.u := by
    rw [ClosingSizes.u,lineCount]
    have := a.width
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  let B : Fin a.η → Window a.p (a.u+4) := fun i ↦
    ⟨f i, by omega, by simpa [Nat.add_assoc] using h.1 i⟩
  refine ⟨B,fun i j hij ↦ ?_,?_,hu,g,?_⟩
  · simpa [B,Nat.add_assoc] using (h.2.1 i j hij).1
  · have mem (i x) (hx : x ∈ (B i).area C.path) : x ∈ Block C f i 0 := by
      obtain ⟨j,hj⟩ := hx
      refine ⟨(B i).idx j,?_,?_,hj⟩ <;> simp only [B,Window.idx] <;> omega
    exact fun i j hij x hx y hy ↦ (h.2.1 i j hij).2 x (mem i x hx) y (mem j y hy)
  · intro i j
    obtain ⟨x,⟨k,hk,hk',hm⟩,hx⟩ := h.2.2 i j
    refine ⟨x,hx,(((B i).central hu).mem (P := C.path) (i := k) hm).mpr ?_⟩
    simp only [B,Window.central]
    omega

theorem rails : Rails C.path (project C.J) where
  pos := C.P.pos
  arcs := by
    intro x y h
    obtain ⟨b,hb,hx,hy⟩ := (adjacency _ _ _).mp h
    exact (C.edges _ _).mpr ⟨b,C.forward.1.2 hb,hx,hy⟩
  first := by
    change C.J.starts ⊆ C.P.first
    exact C.forward.2.1.subset
  last := by
    rw [ends]
    exact C.forward.2.2.subset

omit [Fintype V] [Fintype E] in
private theorem slices {r m n : ℕ} (L : ArcLinkage D r) (ok : Fin r → Prop)
    {Y : Set V} {A : Linkage D.digraph m} {T : Linkage D.digraph n}
    (a : Fin m ↪ Fin r) (ha : ∀ i, ok (a i))
    (hc : ∀ i, IsClip (A.paths i) ((project L).paths (a i)) Y)
    (sub : Subfamily T A) :
    ∃ U : ArcLinkage D n, project U = T ∧ Slices Y U L ok := by
  obtain ⟨b,hb⟩ := sub
  have part (i) : (T.paths i).IsSubpath ((project L).paths (a (b i))) := by
    rw [hb]
    exact (hc _).1
  obtain ⟨U,eq,sub⟩ := sections L T _ part
  refine ⟨U,eq,b.trans a,fun i ↦ ⟨ha _,sub i,?_⟩⟩
  intro x
  change x ∈ ((project U).paths i).verts ↔ x ∈ Y ∧
    x ∈ ((project L).paths (a (b i))).verts
  rw [eq,hb,(hc _).2,and_comm]

private theorem traversals {L : ArcLinkage D a.u} {S : ArcLinkage D a.w}
    (T : Linkage D.digraph a.v) (Y : Set V) (hv : 0 < a.v)
    (hl : (track L).nodes ⊆ (C.P.graph.join (track C.R)).nodes) (hu : 0 < a.u)
    (sel : OrderedSelection (project L) T (project S))
    (ht : T.arcGraph ≤ C.path.graph ⊔ (project C.R).arcGraph)
    (hy : ∀ x, T.UsesVertex x → x ∈ Y) :
    ∃ (H : ArcLinkage D a.u) (U : ArcLinkage D a.v), (track U).nodes ⊆ Y ∧
      (track U).inside (C.P.graph.join (track C.R)) ∧ Visits L U ∧ Hulls L U H ∧
      Disjoint (track S).nodes ((track U).nodes ∪ (track H).nodes) := by
  let F := C.P.graph.join (track C.R)
  have adj : T.arcGraph ≤ graph D F := by
    intro x y h
    rcases ht h with h|h
    · obtain ⟨b,hb,hx,hy⟩ := (C.edges x y).mp h
      exact ⟨b,.inl hb,hx,hy⟩
    · obtain ⟨b,hb,hx,hy⟩ := (adjacency _ x y).mp h
      exact ⟨b,.inr hb,hx,hy⟩
  have lift (i : Fin a.v) : ∃ P : ArcPath D, P.toWalk.verts = (T.paths i).verts ∧
      ∀ b ∈ P.arcs, b ∈ F.edges := by
    let W : DirPath T.arcGraph := ⟨⟨(T.paths i).verts,(T.paths i).nonempty,by
      apply List.isChain_iff_getElem.mpr
      intro j hj
      have hz : j < ((T.paths i).verts.zip (T.paths i).verts.tail).length := by
        simp only [List.length_zip,List.length_tail,lt_min_iff]
        omega
      exact ⟨i,by simpa only [DirectedPaths.DirWalk.HasArc,List.getElem_zip,List.getElem_tail]
        using List.getElem_mem hz⟩⟩,(T.paths i).nodup⟩
    obtain ⟨P,_,_,hp,he⟩ := liftPath (D := D) (S := F.edges) (fun _ _ h ↦ adj h) W
    exact ⟨P,hp,he⟩
  choose p hp he using lift
  let U : ArcLinkage D a.v := ⟨p,fun i j hij ↦ by simpa [hp] using T.disjoint hij⟩
  have eq : project U = T := by
    have eqp : (project U).paths = T.paths := by
      funext i
      have he : ((project U).paths i).verts = (T.paths i).verts := hp i
      generalize (project U).paths i = x at he ⊢
      generalize T.paths i = y at he ⊢
      rcases x with ⟨⟨x,_,_⟩,_⟩
      rcases y with ⟨⟨y,_,_⟩,_⟩
      change x = y at he
      cases he
      rfl
    generalize project U = W at eqp ⊢
    cases W; cases T; cases eqp; rfl
  have ho : FenceTraversals.OrderedTraversals (project L) T := ⟨sel.1,sel.2.1⟩
  obtain ⟨J,hJ,hvtx⟩ := contacts _ _ hv ho
  obtain ⟨H,hH,hseg⟩ := sections L J id (fun i ↦ (hJ i).1)
  subst J
  rw [← eq] at ho hJ hvtx sel hy
  refine ⟨H,U,fun _ hx ↦ hy _ hx,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro x ⟨i,hx⟩
    change x ∈ (p i).toWalk.verts at hx
    by_cases hem : (p i).arcs = []
    · let j : Fin a.u := ⟨0,hu⟩
      obtain ⟨y,hy,ht⟩ := ho.1 j i
      change y ∈ (p i).toWalk.verts at ht
      simp only [Walk.verts,hem,List.map_nil,List.mem_singleton] at ht hx
      exact hl ⟨j,(ht.trans hx.symm) ▸ hy⟩
    rcases List.mem_cons.mp hx with rfl|ht
    · obtain ⟨b,l,hb⟩ := List.exists_cons_of_ne_nil hem
      have hf := (p i).follows
      rw [hb] at hf
      rw [← hf.1]
      exact (C.unionSub _ (he i b (by simp [hb]))).1
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      exact (C.unionSub _ (he i b hb)).2
  · rintro b ⟨i,hb⟩
    exact he i b hb
  · intro i
    exact ⟨ho.1 i,fun j k hjk _ hx _ hy ↦ precedes (ho.2 i j k hjk) hx hy⟩
  · intro i
    obtain ⟨hs,hf⟩ := WallBridge.Visits.hull_endpoints hJ i
    have finish : ((project H).paths i).finish = (H.path i).finish := by
      change (H.path i).toWalk.verts.getLast _ = _
      simp [walk_verts_eq]
    rw [finish] at hf
    exact ⟨hseg i,hs,hf,hvtx i⟩
  · apply Set.disjoint_left.mpr
    rintro x hx (hy|⟨i,hy⟩)
    · exact (sel.2.2 x hx).1 hy
    · exact (sel.2.2 x hx).2 i (((hJ i).2 x).mp hy)

end Closing

/-- Claim C.D (Choosing the lines). With the opposite blocks from Claim C.C, restrict
returns and surviving through paths to the smallest interval containing the middle blocks.
Inside Y one family supplies u lines, the other w spare paths missing both the hulls
and v disjoint ordered paths that visit every line. -/
theorem choosingLines :
    ∀ (C : Closing D a) f g, Opposite C f g →
      let middle := middleBlocks C f
      ∀ lo hi, IsLeast (C.d '' middle) lo → IsGreatest (C.d '' middle) hi →
        let Y := C.Y lo hi
        let returns := retainedReturns (a := a) g
        let forward := survivingForward C lo hi
        ∃ (L H : ArcLinkage D a.u) (S : ArcLinkage D a.w) (T : ArcLinkage D a.v),
          ((Slices Y L C.R returns ∧ Slices Y S C.J forward) ∨
           (Slices Y L C.J forward ∧ Slices Y S C.R returns)) ∧
          (track T).nodes ⊆ Y ∧ (track T).inside (C.P.graph.join (track C.R)) ∧
          Visits L T ∧ Hulls L T H ∧
          Disjoint (track S).nodes ((track T).nodes ∪ (track H).nodes) := by
  intro C f g opp middle lo hi hlo hhi Y returns forward
  have hw := a.width
  have hl := a.length
  have hu : 0 < a.u := by
    rw [ClosingSizes.u,lineCount]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hv : 0 < a.v := by
    rw [ClosingSizes.v,orderedCount]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hn : OrderedReturns.middleCount a.u a.v a.w = a.n := by
    rfl
  let e : Fin (OrderedReturns.middleCount a.u a.v a.w) ↪o Fin a.η := {
    toFun i := ⟨a.w+i.val,by rw [ClosingSizes.η]; omega⟩
    inj' := fun i j eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
    map_rel_iff' := by intro i j; exact Nat.add_le_add_iff_left }
  let B := C.layout f g opp
  have covers : WallBridge.Lines.Covers B e (C.timing.d ⁻¹' Set.Icc lo hi) := by
    rintro i x ⟨j,hj⟩
    have xm : x ∈ middle := by
      refine ⟨e i,?_,?_,(B.block (e i)).idx j,?_,?_,hj⟩
      · exact Nat.le_add_right ..
      · change a.w + i.val < a.w + a.n
        omega
      · change f (e i) + 0 ≤ f (e i) + j.val
        omega
      · change f (e i) + j.val + 0 < f (e i) + a.u + 4
        omega
    exact ⟨hlo.2 ⟨x,xm,rfl⟩,hhi.2 ⟨x,xm,rfl⟩⟩
  have hz : WallBridge.Sweep.z (a.u,a.v,a.w) = a.z := rfl
  have hk : WallBridge.Sweep.K (a.u,a.v,a.w) = a.K := rfl
  have min : DirectedPaths.RelMinimal (Residual.project C.R) (Residual.project C.J).arcGraph := by
    have eq : (Residual.project C.J).arcGraph = Residual.graph D (track C.J) := by
      ext x y
      exact Residual.adjacency C.J x y
    rw [eq]
    exact Residual.minimal (Residual.trackSubgraph C.J) C.needed.2
  obtain ⟨A,R,b,avoid,ac,rc,L',T,S',sel,side,inc,iny⟩ :=
    WallBridge.Lines.lines hu hv C.normal B e C.rails min
      (by rw [hk]; exact le_rfl) (by rw [hz]; exact le_rfl) lo hi covers
  obtain ⟨L,S,hL,hS,hs⟩ :
      ∃ (L : ArcLinkage D a.u) (S : ArcLinkage D a.w),
        Residual.project L = L' ∧ Residual.project S = S' ∧
        ((Slices Y L C.R returns ∧ Slices Y S C.J forward) ∨
         (Slices Y L C.J forward ∧ Slices Y S C.R returns)) := by
    have good (i) : returns (g i) := ⟨i,rfl⟩
    have miss (i) : forward (b i) := avoid i
    rcases side with ⟨l,s⟩|⟨l,s⟩
    · obtain ⟨L,hL,h⟩ := Closing.slices C.J forward (Y := Y) b miss ac l
      obtain ⟨S,hS,h'⟩ := Closing.slices C.R returns (Y := Y) g good rc s
      exact ⟨L,S,hL,hS,.inr ⟨h,h'⟩⟩
    · obtain ⟨L,hL,h⟩ := Closing.slices C.R returns (Y := Y) g good rc l
      obtain ⟨S,hS,h'⟩ := Closing.slices C.J forward (Y := Y) b miss ac s
      exact ⟨L,S,hL,hS,.inl ⟨h,h'⟩⟩
  rw [← hL,← hS] at sel
  have sub : (track L).nodes ⊆ (C.P.graph.join (track C.R)).nodes := by
    rintro x ⟨i,hx⟩
    rcases hs with ⟨⟨d,hd⟩,_⟩ | ⟨⟨d,hd⟩,_⟩
    · exact .inr ⟨d i,((hd i).2.2 x |>.mp hx).2⟩
    · exact .inl (C.forward.1.1 ⟨d i,((hd i).2.2 x |>.mp hx).2⟩)
  obtain ⟨H,U,hU⟩ := C.traversals T Y hv sub hu sel inc iny
  exact ⟨L,H,S,U,hs,hU⟩

end GroupOptimization.GroupConstrainedIP
