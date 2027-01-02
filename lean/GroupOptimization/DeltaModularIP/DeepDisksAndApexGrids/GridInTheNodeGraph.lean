import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.ProjectionsAndHulls

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

private lemma gridInTheNodeGraph_aux_ext {G : Graph α β}
    (simple : ∀ e f x y, G.IsLink e x y → G.IsLink f x y → e = f)
    {P T : GraphPath G} (eq : List.ofFn P.vertex = List.ofFn T.vertex) : P = T := by
  obtain ⟨n, v, e, m, h⟩ := P
  obtain ⟨n', v', e', m', h'⟩ := T
  have len := congrArg List.length eq
  simp only [List.length_ofFn, Nat.succ.injEq] at len
  subst n'
  have ve : v = v' := Function.Embedding.ext (congrFun (List.ofFn_injective eq))
  subst v'
  have ee : e = e' := funext fun i ↦ simple _ _ _ _ (h i) (h' i)
  subst e'
  rfl

private lemma gridInTheNodeGraph_aux_support {G : Graph α β} {F : SimpleGraph α}
    (sub : ∀ a b, G.Adj a b → F.Adj a b) (P : GraphPath G) (x y)
    (hx : P.first = x) (hy : P.last = y) :
    ∃ w : F.Path x y, w.val.support = List.ofFn P.vertex := by
  have chain : (List.ofFn P.vertex).IsChain F.Adj :=
    List.isChain_ofFn.mpr fun i hi ↦ sub _ _ (P.follows ⟨i, Nat.lt_of_succ_lt_succ hi⟩).adj
  have ne : List.ofFn P.vertex ≠ [] := by simp
  have start : (List.ofFn P.vertex).head ne = x := by
    simpa [GraphPath.first] using hx
  have finish : (List.ofFn P.vertex).getLast ne = y := (List.getLast_ofFn_succ _).trans hy
  let w := (SimpleGraph.Walk.ofSupport _ ne chain).copy start finish
  have support : w.support = List.ofFn P.vertex := by
    simp only [w, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
  exact ⟨⟨w, w.isPath_def.mpr (support.symm ▸ List.nodup_ofFn.mpr P.vertex.injective)⟩, support⟩

-- Take a spanning forest on the ambient labels, then choose one edge for each pair.
private lemma gridInTheNodeGraph_aux_tree {G : Graph α β} (c : Connected G) :
    ∃ Y ≤ G, IsTree Y ∧ Y.vertexSet = G.vertexSet := by
  let L := SimpleGraph.fromRel G.Adj
  obtain ⟨F, hF, ac, reach⟩ := L.exists_isAcyclic_reachable_eq_le
  let prop (s : Sym2 α) (e : β) := ∃ x y, s = s(x,y) ∧ G.IsLink e x y
  let pick (s : Sym2 α) : Option β :=
    if h : ∃ e, prop s e then some h.choose else none
  let Y : Graph α β := {
    vertexSet := G.vertexSet
    IsLink := fun e x y ↦ G.IsLink e x y ∧ F.Adj x y ∧ pick s(x,y) = some e
    isLink_symm := by
      intro e _
      exact ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
    eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h k ↦ h.1.left_eq_or_eq k.1
    left_mem_of_isLink := fun _ _ _ h ↦ h.1.left_mem }
  have back (a b) (h : F.Adj a b) : Y.Adj a b := by
    have adj : G.Adj a b := (hF h).2.elim id Graph.Adj.symm
    obtain ⟨e, he⟩ := adj
    have p : ∃ e, prop s(a,b) e := ⟨e, a, b, rfl, he⟩
    obtain ⟨u, v, eq, huv⟩ := p.choose_spec
    refine ⟨p.choose, ?_, h, by simp [pick, p]⟩
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    exact huv.symm
  have fwd (a b) (h : Y.Adj a b) : F.Adj a b := h.choose_spec.2.1
  have simple (e f x y) (h : Y.IsLink e x y) (k : Y.IsLink f x y) : e = f :=
    Option.some.inj (h.2.2.symm.trans k.2.2)
  refine ⟨Y, ⟨Set.Subset.rfl, fun _ _ _ h ↦ h.1⟩, ⟨⟨c.1, ?_⟩, fun _ _ h ↦ h.2.1.ne rfl⟩, rfl⟩
  intro x hx y hy
  have w : F.Reachable x y := by
    rw [reach, SimpleGraph.reachable_iff_reflTransGen]
    have h := flapsAndNodes_aux_connect c (x := x) (y := y) hx hy
    clear hx hy
    induction h with
    | refl => exact .refl
    | @tail a b _ adj ih =>
      by_cases eq : a = b
      · exact eq ▸ ih
      exact ih.tail ⟨eq, Or.inl adj⟩
  obtain ⟨P, l, r⟩ := GridPathFacts.path hx
    (Relation.ReflTransGen.mono back _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp w))
  refine ⟨P, ⟨l, r⟩, ?_⟩
  rintro T ⟨l', r'⟩
  obtain ⟨p, hp⟩ := gridInTheNodeGraph_aux_support fwd P x y l r
  obtain ⟨q, hq⟩ := gridInTheNodeGraph_aux_support fwd T x y l' r'
  rw [(ac.subsingleton_path x y).elim q p] at hq
  exact gridInTheNodeGraph_aux_ext simple (hq.symm.trans hp)

-- Give every subdivision vertex to the starting point of its wall edge.
private def gridInTheNodeGraph_aux_patch (R : RuralCompass α β ι) (S : Set (ℕ × ℕ)) :
    Set α :=
  {x | (∃ p ∈ S, p ∈ wallPoints R.H.h ∧ R.H.point p = x) ∨
    ∃ e : WallEdge R.H.h, e.p ∈ S ∧ x ∈ (R.H.path e).inner}

private lemma gridInTheNodeGraph_aux_sub (R : RuralCompass α β ι) (S) :
    R.K.induce (gridInTheNodeGraph_aux_patch R S) ≤ R.K := by
  apply Graph.induce_le
  rintro _ (⟨p, _, hp, rfl⟩ | ⟨e, _, ⟨⟨i, rfl⟩, _⟩⟩)
  · exact (flapsAndNodes_aux_compass R).2.2 p hp
  exact (R.H.path e).mem i

private lemma gridInTheNodeGraph_aux_disjoint (R : RuralCompass α β ι) {S T : Set (ℕ × ℕ)}
    (d : Disjoint S T) :
    Disjoint (gridInTheNodeGraph_aux_patch R S) (gridInTheNodeGraph_aux_patch R T) := by
  apply Set.disjoint_left.mpr
  rintro x (⟨p, hp, wp, rfl⟩ | ⟨e, he, h⟩) (⟨q, hq, wq, eq⟩ | ⟨f, hf, k⟩)
  · exact Set.disjoint_left.mp d hp (R.H.distinct wq wp eq ▸ hq)
  · exact Set.disjoint_left.mp (R.H.internal f) k ⟨_, wp, rfl⟩
  · exact Set.disjoint_left.mp (R.H.internal e) h ⟨_, wq, eq⟩
  by_cases eq : e = f
  · subst f
    exact Set.disjoint_left.mp d he hf
  exact Set.disjoint_left.mp (R.H.separate eq) h k

private lemma gridInTheNodeGraph_aux_route (R : RuralCompass α β ι)
    {S : Set (ℕ × ℕ)} (e : WallEdge R.H.h) (hp : e.p ∈ S)
    (i : Fin ((R.H.path e).length + 1)) (stop : i ≠ Fin.last _ ∨ e.q ∈ S) :
    ReflTransGen (R.K.induce (gridInTheNodeGraph_aux_patch R S)).Adj
      (R.H.point e.p) ((R.H.path e).vertex i) := by
  let P := R.H.path e
  have mem (j) (hj : j ≤ i) : P.vertex j ∈ gridInTheNodeGraph_aux_patch R S := by
    by_cases left : j = 0
    · subst j
      exact Or.inl ⟨_, hp, e.start, (R.H.ends e).1.symm⟩
    by_cases right : j = Fin.last P.length
    · subst j
      have hq := stop.resolve_left (fun h ↦ h (le_antisymm (Fin.le_last _) hj))
      exact Or.inl ⟨_, hq, e.finish, (R.H.ends e).2.symm⟩
    refine Or.inr ⟨e, hp, ⟨j, rfl⟩, ?_⟩
    rintro (h | h)
    · exact left (P.vertex.injective h)
    exact right (P.vertex.injective h)
  rw [← (R.H.ends e).1]
  suffices ∀ j ≤ i, ReflTransGen (R.K.induce (gridInTheNodeGraph_aux_patch R S)).Adj
      P.first (P.vertex j) from this i le_rfl
  intro j hj
  induction j using Fin.induction with
  | zero => exact .refl
  | succ j ih =>
    have prev := j.castSucc_lt_succ.le.trans hj
    exact (ih prev).tail ⟨_, P.follows j, mem _ prev, mem _ hj⟩

private lemma gridInTheNodeGraph_aux_step (R : RuralCompass α β ι)
    {S : Set (ℕ × ℕ)} (e : WallEdge R.H.h) (hp : e.p ∈ S) (hq : e.q ∈ S) :
    ReflTransGen (R.K.induce (gridInTheNodeGraph_aux_patch R S)).Adj
      (R.H.point e.p) (R.H.point e.q) := by
  rw [← (R.H.ends e).2]
  exact gridInTheNodeGraph_aux_route R e hp _ (.inr hq)

private lemma gridInTheNodeGraph_aux_join (R : RuralCompass α β ι)
    {S T : Set (ℕ × ℕ)} (e : WallEdge R.H.h) (hp : e.p ∈ S) (hq : e.q ∈ T) :
    Joined R.K (gridInTheNodeGraph_aux_patch R S) (gridInTheNodeGraph_aux_patch R T) := by
  let P := R.H.path e
  have ne : e.p ≠ e.q := by
    intro eq
    have := e.step
    simp only [Prod.ext_iff] at this eq
    omega
  have pos : 0 < P.length := by
    by_contra! h
    apply ne
    apply R.H.distinct e.start e.finish
    rw [← (R.H.ends e).1, ← (R.H.ends e).2]
    exact congrArg P.vertex (show (0 : Fin (P.length+1)) = Fin.last _ by simp [Fin.ext_iff]; omega)
  let j : Fin P.length := ⟨P.length-1, by omega⟩
  have last : j.succ = Fin.last P.length := Fin.ext (by simp [j]; omega)
  refine ⟨_, ?_, _, Or.inl ⟨_, hq, e.finish, ?_⟩, (P.follows j).adj⟩
  · by_cases h : j.castSucc = 0
    · rw [h]
      exact Or.inl ⟨_, hp, e.start, (R.H.ends e).1.symm⟩
    refine Or.inr ⟨e, hp, ⟨_, rfl⟩, ?_⟩
    rintro (eq | eq)
    · exact h (P.vertex.injective eq)
    exact j.castSucc_lt_last.ne (P.vertex.injective eq)
  rw [last]
  exact (R.H.ends e).2.symm

-- Each row of a rectangle is connected. Two adjacent interior columns
-- supply the alternating vertical steps between all its consecutive rows.
private lemma gridInTheNodeGraph_aux_rect (R : RuralCompass α β ι)
    (l r b t c : ℕ) (hc : l ≤ c ∧ c + 1 ≤ r ∧ 1 ≤ c ∧ c + 1 ≤ 2 * R.H.h)
    (hy : b ≤ t ∧ t ≤ R.H.h) :
    Connected (R.K.induce (gridInTheNodeGraph_aux_patch R (Set.Icc (l,b) (r,t)))) := by
  let S := Set.Icc (l,b) (r,t)
  let X := R.K.induce (gridInTheNodeGraph_aux_patch R S)
  let good (x y : ℕ) := (x,y) ∈ S ∧ (x,y) ∈ wallPoints R.H.h
  have middle (x y : ℕ) (hx : x = c ∨ x = c + 1) (hb : b ≤ y) (ht : y ≤ t) : good x y := by
    simp [good, S, Set.mem_Icc, Prod.le_def, wallPoints, Prod.ext_iff]
    omega
  have horiz (x z y : ℕ) (hx : good x y) (hz : good z y) :
      ReflTransGen X.Adj (R.H.point (x,y)) (R.H.point (z,y)) := by
    wlog le : x ≤ z generalizing x z
    · exact GridPathFacts.rev (this z x hz hx (by omega))
    induction z, le using Nat.le_induction with
    | base => exact .refl
    | succ z le ih =>
      have mid : good z y := by
        simp [good, S, Prod.le_def, wallPoints, Prod.ext_iff] at hx hz ⊢
        omega
      let e : WallEdge R.H.h := ⟨(z,y), (z+1,y), mid.2, hz.2, .inl rfl⟩
      exact (ih mid).trans (gridInTheNodeGraph_aux_step R e mid.1 hz.1)
  have vert (y) (hb : b ≤ y) (ht : y ≤ t) :
      ReflTransGen X.Adj (R.H.point (c,b)) (R.H.point (c,y)) := by
    induction y, hb using Nat.le_induction with
    | base => exact .refl
    | succ y hb ih =>
      obtain ⟨x, hx, odd⟩ : ∃ x : ℕ, (x = c ∨ x = c+1) ∧ Odd (x+y) := by
        by_cases h : (c+y)%2 = 0
        · exact ⟨c+1, Or.inr rfl, ⟨(c+y)/2, by omega⟩⟩
        exact ⟨c, Or.inl rfl, ⟨(c+y)/2, by omega⟩⟩
      have a := middle x y hx hb (by omega)
      have d := middle x (y+1) hx (by omega) ht
      let e : WallEdge R.H.h := ⟨(x,y), (x,y+1), a.2, d.2, .inr ⟨rfl, odd⟩⟩
      exact (((ih (by omega)).trans (horiz c x y (middle _ _ (.inl rfl) hb (by omega)) a)).trans
        (gridInTheNodeGraph_aux_step R e a.1 d.1)).trans
          (horiz x c _ d (middle _ _ (.inl rfl) (by omega) ht))
  have point (p) (hp : p ∈ S) (hw : p ∈ wallPoints R.H.h) :
      ReflTransGen X.Adj (R.H.point (c,b)) (R.H.point p) :=
    (vert p.2 hp.1.2 hp.2.2).trans (horiz c p.1 p.2
      (middle _ _ (.inl rfl) hp.1.2 hp.2.2) ⟨hp, hw⟩)
  have all (x) (hx : x ∈ X.vertexSet) : ReflTransGen X.Adj (R.H.point (c,b)) x := by
    rcases hx with ⟨p, hp, hw, rfl⟩ | ⟨e, hp, ⟨i, rfl⟩, ne⟩
    · exact point _ hp hw
    exact (point _ hp e.start).trans (gridInTheNodeGraph_aux_route R e hp i
      (.inl fun eq ↦ ne (Or.inr (congrArg (R.H.path e).vertex eq))))
  have base := middle c b (.inl rfl) le_rfl hy.1
  exact ⟨⟨_, Or.inl ⟨_, base.1, base.2, rfl⟩⟩, fun x hx y hy' ↦
    GridPathFacts.path hx ((GridPathFacts.rev (all x hx)).trans (all y hy'))⟩

private lemma gridInTheNodeGraph_aux_four (R : RuralCompass α β ι)
    (X : Graph α β) (sub : X ≤ R.K) (c : Connected X) (D : Bool × Bool → Set (ℕ × ℕ))
    (dis : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (con : ∀ i, Connected (R.K.induce (gridInTheNodeGraph_aux_patch R (D i))))
    (start : ∀ i, (X.vertexSet ∩ gridInTheNodeGraph_aux_patch R (D i)).Nonempty)
    (finish : ∀ i, (Set.range R.H.corner ∩ gridInTheNodeGraph_aux_patch R (D i)).Nonempty) :
    (X.vertexSet ∩ R.nodes).Nonempty := by
  obtain ⟨_, _, stay, corners, _⟩ := flapsAndNodes R
  by_contra empty
  obtain ⟨x, hx⟩ := c.1
  obtain ⟨A, ha⟩ := Set.mem_iUnion.mp (R.rural.vertices (sub.1 hx))
  have n : x ∉ R.nodes := fun h ↦ empty ⟨_, hx, h⟩
  have all : X.vertexSet ⊆ (R.flap A).vertexSet := by
    intro y hy
    obtain ⟨P, l, r⟩ := c.2 x hx y hy
    let T : GraphPath R.K := ⟨P.length, P.vertex, P.edge, fun i ↦ sub.1 (P.mem i),
      fun i ↦ (P.follows i).mono sub⟩
    rcases stay T (l.symm ▸ n : P.first ∉ R.nodes) A (l.symm ▸ ha : P.first ∈ _) with
      ⟨_, lies⟩ | ⟨i, _, h⟩
    · exact lies.1 ⟨Fin.last _, r⟩
    exact (empty ⟨_, P.mem i, Set.mem_iUnion.mpr ⟨A, h⟩⟩).elim
  have get (i) : ∃ z ∈ R.nd A, z ∈ gridInTheNodeGraph_aux_patch R (D i) := by
    obtain ⟨u, hu, h⟩ := start i
    obtain ⟨v, hv, h'⟩ := finish i
    obtain ⟨P, rfl, rfl⟩ := (con i).2 u h v h'
    have le := gridInTheNodeGraph_aux_sub R (D i)
    let T : GraphPath R.K := ⟨P.length, P.vertex, P.edge, fun k ↦ le.1 (P.mem k),
      fun k ↦ (P.follows k).mono le⟩
    rcases stay T (fun hn ↦ empty ⟨_, hu, hn⟩) A (all hu) with ⟨d, _⟩ | ⟨k, _, hk⟩
    · exact (Set.disjoint_left.mp d ⟨Fin.last _, rfl⟩ (corners hv)).elim
    exact ⟨_, hk, P.mem k⟩
  choose z hz mem using get
  have inj : Function.Injective z := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (gridInTheNodeGraph_aux_disjoint R (dis ne))
      (mem i) (eq.symm ▸ mem j)
  have fin : (R.nd A).Finite := R.finiteVertices.subset
    (fun _ h ↦ (R.rural.subgraph A).1 h.1)
  have bound := (Set.ncard_le_ncard (Set.range_subset_iff.mpr hz) fin).trans (R.rural.small A)
  rw [Set.ncard_range_of_injective inj] at bound
  simp at bound

-- Four disjoint rectangles run from the room to the four corners.
private lemma gridInTheNodeGraph_aux_room (R : RuralCompass α β ι) (x y : ℕ)
    (hx : 20 ≤ x ∧ x + 79 < 2 * R.H.h) (hy : 20 ≤ y ∧ y + 39 < R.H.h)
    (c : Connected (R.K.induce (gridInTheNodeGraph_aux_patch R
      (Set.Icc (x,y) (x+79,y+39))))) :
    (gridInTheNodeGraph_aux_patch R (Set.Icc (x,y) (x+79,y+39)) ∩ R.nodes).Nonempty := by
  let h := R.H.h
  let D (i : Bool × Bool) := Set.Icc
    (if i.1 then x+20 else 0, if i.2 then y+19 else 0)
    (if i.1 then 2*h+1 else x+3, if i.2 then h else y)
  apply gridInTheNodeGraph_aux_four R _ (gridInTheNodeGraph_aux_sub R _) c D
  · rintro ⟨a,b⟩ ⟨d,e⟩ ne
    apply Set.disjoint_left.mpr
    rintro ⟨u,v⟩ hu hv
    cases a <;> cases b <;> cases d <;> cases e <;>
      simp [D, Prod.le_def] at ne hu hv <;> omega
  · rintro ⟨a,b⟩
    refine gridInTheNodeGraph_aux_rect R _ _ _ _ (if a then x+20 else 2) ?_ ?_
    all_goals cases a <;> cases b <;> simp [h] <;> omega
  · rintro ⟨a,b⟩
    let p := (if a then x+20 else x+3, if b then y+19 else y)
    have data : p ∈ wallPoints R.H.h ∧ p ∈ Set.Icc (x,y) (x+79,y+39) ∧ p ∈ D (a,b) := by
      cases a <;> cases b <;> simp [p, D, h, wallPoints, Prod.ext_iff, Prod.le_def] <;> omega
    exact ⟨_, Or.inl ⟨_, data.2.1, data.1, rfl⟩, Or.inl ⟨_, data.2.2, data.1, rfl⟩⟩
  rintro ⟨a,b⟩
  let k : Fin 4 := if a then (if b then 2 else 1) else (if b then 3 else 0)
  refine ⟨_, ⟨k, rfl⟩, Or.inl ?_⟩
  cases a <;> cases b <;> simp [k, Wall.corner] <;>
    refine ⟨_, _, ?_, ?_, rfl⟩ <;> simp [D, h, wallPoints, Prod.ext_iff, Prod.le_def] <;> omega

private lemma gridInTheNodeGraph_aux_lift (R : RuralCompass α β ι) (t : ℤ)
    (X : Index t → Graph α β) (le : ∀ q, X q ≤ R.K) (con : ∀ q, Connected (X q))
    (dis : Pairwise fun i j ↦ Disjoint (X i).vertexSet (X j).vertexSet)
    (off : ∀ q, Disjoint (X q).vertexSet R.H.C)
    (node : ∀ q, ((X q).vertexSet ∩ R.nodes).Nonempty)
    (join : ∀ l : GridLink t, Joined R.K (X l.q).vertexSet (X l.q').vertexSet) :
    Nonempty (GridModel R t) := by
  have project (q) := (projectionsAndHulls R).2.2.2.1 (X q) (le q) (con q) (node q)
  have trees (q) : ∃ T ≤ R.nodeGraph, IsTree T ∧ T.vertexSet = (X q).vertexSet ∩ R.nodes := by
    obtain ⟨Y, hY, c, eq⟩ := (project q).1
    obtain ⟨T, hT, tree, eq'⟩ := gridInTheNodeGraph_aux_tree c
    exact ⟨T, hT.trans hY, tree, eq'.trans eq⟩
  choose Y sub tree eq using trees
  have edges (l : GridLink t) : ∃ e, Between R.K e (X l.q) (X l.q') := by
    obtain ⟨x, hx, y, hy, e, he⟩ := join l
    exact ⟨e, x, hx, y, hy, he⟩
  have nodes (l : GridLink t) : ∃ f, Between R.nodeGraph f (Y l.q) (Y l.q') := by
    have ne : l.q ≠ l.q' := by
      intro e
      have h := l.step
      rw [e] at h
      simp [Prod.ext_iff] at h
    obtain ⟨x, hx, y, hy, f, hf⟩ := (project l.q).2.1 _ (le _) (con _) (node _) (dis ne) (join l)
    exact ⟨f, x, (eq _).symm ▸ hx, y, (eq _).symm ▸ hy, hf⟩
  choose e he using edges
  choose f hf using nodes
  refine ⟨⟨X, e, le, con, dis, off, node, he, Y, f, sub, tree, eq, ?_, ?_, hf⟩⟩
  · intro i j ne
    rw [eq, eq]
    exact (dis ne).mono Set.inter_subset_left Set.inter_subset_left
  intro q
  rw [eq]
  exact (off q).mono Set.inter_subset_left Set.inter_subset_left

/-- Lemma D.22 (A grid in the node graph). The fixed rural compass admits disjoint
connected subgraphs X avoiding C, trees Y on their nodes, and corresponding joining
edges, giving the two grid models. Integer division takes the floor even for h below
20, with [t] empty whenever t is nonpositive. -/
theorem gridInTheNodeGraph (R : RuralCompass α β ι) :
    Nonempty (GridModel R (((R.H.h : ℤ) - 20) / 40)) := by
  let t := ((R.H.h : ℤ) - 20) / 40
  let x (q : Index t) := (80 * q.val.2 - 60).toNat
  let y (q : Index t) := (40 * q.val.1 - 20).toNat
  -- Fill the gaps between rooms up to the next room, assigning the last
  -- horizontal and vertical steps to the joining edges.
  let S (q : Index t) := Set.Icc (x q,y q) (x q + 79,y q + 39)
  let X (q : Index t) := R.K.induce (gridInTheNodeGraph_aux_patch R (S q))
  have bounds (q : Index t) : (20 ≤ x q ∧ x q + 79 < 2 * R.H.h) ∧
      (20 ≤ y q ∧ y q + 39 < R.H.h) := by
    have h := q.property
    simp only [Set.mem_Icc, Prod.le_def, t] at h
    unfold x y
    omega
  have con (q) : Connected (X q) := by
    have := bounds q
    exact gridInTheNodeGraph_aux_rect R _ _ _ _ (x q) (by omega) (by omega)
  refine gridInTheNodeGraph_aux_lift R t X (fun q ↦ gridInTheNodeGraph_aux_sub R (S q))
    con ?_ ?_ (fun q ↦ gridInTheNodeGraph_aux_room R _ _ (bounds q).1 (bounds q).2 (con q)) ?_
  · intro q p ne
    apply gridInTheNodeGraph_aux_disjoint R
    apply Set.disjoint_left.mpr
    rintro ⟨a,b⟩ hq hp
    have l := q.property.1
    have r := p.property.1
    simp only [S, x, y, Set.mem_Icc, Prod.le_def] at hq hp l r
    exact ne (Subtype.ext (Prod.ext (by omega) (by omega)))
  · intro q
    let W := {p : ℕ × ℕ | p.1 ≤ 1 ∨ 2 * R.H.h ≤ p.1 ∨ p.2 = 0 ∨ p.2 = R.H.h}
    have dis : Disjoint (S q) W := by
      apply Set.disjoint_left.mpr
      intro p hp hw
      have := bounds q
      simp only [S, W, Set.mem_ofPred_eq, Set.mem_Icc, Prod.le_def] at hp hw
      omega
    refine (gridInTheNodeGraph_aux_disjoint R dis).mono_right ?_
    intro z hz
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hz
    obtain ⟨per, h⟩ := Set.mem_iUnion.mp he
    have pts : e.p ∈ W ∧ e.q ∈ W := by
      have step := e.step
      simp only [WallEdge.OnPerimeter, W, Set.mem_ofPred_eq, Prod.ext_iff] at per step ⊢
      omega
    by_cases endpt : z ∈ ({(R.H.path e).first, (R.H.path e).last} : Set α)
    · rcases endpt with rfl | eq
      · exact Or.inl ⟨_, pts.1, e.start, (R.H.ends e).1.symm⟩
      exact Or.inl ⟨_, pts.2, e.finish, (R.H.ends e).2.symm.trans eq.symm⟩
    exact Or.inr ⟨e, pts.1, h, endpt⟩
  intro l
  have h := bounds l.q
  have lo := l.q.property.1
  simp only [Prod.le_def] at lo
  rcases l.step with v | u
  · have next : x l.q' = x l.q ∧ y l.q' = y l.q + 40 := by
      simp only [x, y, v, Prod.fst_add, Prod.snd_add]
      omega
    obtain ⟨a, ha, odd⟩ : ∃ a : ℕ, (a = x l.q ∨ a = x l.q + 1) ∧ Odd (a + (y l.q + 39)) := by
      by_cases he : (x l.q + y l.q)%2 = 0
      · exact ⟨_, Or.inl rfl, ⟨(x l.q + y l.q)/2 + 19, by omega⟩⟩
      exact ⟨_, Or.inr rfl, ⟨(x l.q + y l.q)/2 + 20, by omega⟩⟩
    have h' := bounds l.q'
    let e : WallEdge R.H.h := ⟨(a, y l.q + 39), (a, y l.q + 40),
      by simp [wallPoints, Prod.ext_iff]; omega, by simp [wallPoints, Prod.ext_iff]; omega,
      Or.inr ⟨rfl, odd⟩⟩
    exact gridInTheNodeGraph_aux_join R e (S := S l.q) (T := S l.q')
      (by simp [e, S, Prod.le_def]; omega) (by simp [e, S, Prod.le_def]; omega)
  have next : x l.q' = x l.q + 80 ∧ y l.q' = y l.q := by
    simp only [x, y, u, Prod.fst_add, Prod.snd_add]
    omega
  have h' := bounds l.q'
  let e : WallEdge R.H.h := ⟨(x l.q + 79, y l.q), (x l.q + 80, y l.q),
    by simp [wallPoints, Prod.ext_iff]; omega, by simp [wallPoints, Prod.ext_iff]; omega,
    Or.inl rfl⟩
  exact gridInTheNodeGraph_aux_join R e (S := S l.q) (T := S l.q')
    (by simp [e, S, Prod.le_def]) (by simp [e, S, Prod.le_def]; omega)

end GroupOptimization.DeltaModularIP
end
