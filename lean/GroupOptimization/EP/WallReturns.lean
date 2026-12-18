module

public import GroupOptimization.Statements.WallAccess
public import GroupOptimization.EP.GainGraph
public import GroupOptimization.Digraph.Menger

@[expose] public section

noncomputable section

namespace GroupOptimization.WallAccess

open GroupOptimization.GainGraphs
open scoped Classical BigOperators

variable {V E G : Type*} {D : GainMultidigraph V E G} {w : ℕ}

theorem mem_bandArcs [Fintype E] (W : InteriorWall D w) {e : E} {b n : ℕ} :
    e ∈ bandArcs W b n ↔ ∃ s, s.inBand b n ∧ e ∈ (W.path s).arcs := by
  simp [bandArcs]

theorem mem_wallArcs [Fintype E] (W : InteriorWall D w) {e : E} :
    e ∈ wallArcs W ↔ ∃ s, e ∈ (W.path s).arcs := by
  have hall (s : Segment w) : s.inBand 0 w := by
    cases s <;> simp [Segment.inBand, inRows]
  simp [mem_bandArcs, hall]

/-- In a positive walk both endpoints occur as endpoints of used arcs. -/
theorem positive_walk_incidence (P : Walk D) (hp : P.arcs ≠ []) {x : V}
    (hx : x ∈ P.verts) : ∃ e ∈ P.arcs, D.tail e = x ∨ D.head e = x := by
  rcases List.mem_cons.mp hx with rfl | h
  · obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hp
    have hf := P.follows
    rw [he] at hf
    exact ⟨e, he ▸ List.mem_cons_self, Or.inl hf.1⟩
  · obtain ⟨e, he, he'⟩ := List.mem_map.mp h
    exact ⟨e, he, Or.inr he'⟩

theorem segment_vertex_cases [AddCommGroup G] (P : Walk D) (hp : P.arcs ≠ []) {x : V} (hx : x ∈ P.verts) :
    x = P.start ∨ x = P.finish ∨ x ∈ P.verts.tail.dropLast := by
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hp
  have htail : P.verts.tail = es.map D.tail ++ [P.finish] := by
    rw [walk_verts_eq, he]
    rfl
  rcases List.mem_cons.mp hx with h | h
  · exact Or.inl h
  · change x ∈ P.verts.tail at h
    rw [htail] at h ⊢
    rcases List.mem_append.mp h with hi | hf
    · exact Or.inr (Or.inr (by simpa using hi))
    · exact Or.inr (Or.inl (List.mem_singleton.mp hf))

/-- The canonical atom of a branch vertex. -/
def nailAtom (a : Nail w) : Atom w := (a.1, if a.2 then 1 else 0)

theorem nail_inAtom (W : InteriorWall D w) (a : Nail w) : inAtom W (W.nail a) (nailAtom a) := by
  rcases a with ⟨c, t⟩
  cases t
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem inAtom_iff (W : InteriorWall D w) (x : V) (a : Atom w) :
    inAtom W x a ↔ (∃ n, x = W.nail n ∧ a = nailAtom n) ∨
      ∃ s, s.atom = a ∧ x ∈ (W.path s).toWalk.verts.tail.dropLast := by
  constructor
  · rintro (⟨h, hx⟩ | ⟨h, hx⟩ | h)
    · exact Or.inl ⟨(a.1,false), hx, Prod.ext rfl h⟩
    · exact Or.inl ⟨(a.1,true), hx, Prod.ext rfl h⟩
    · exact Or.inr h
  · rintro (⟨n, rfl, rfl⟩ | h)
    · exact nail_inAtom W n
    · exact Or.inr (Or.inr h)

theorem atom_unique (W : InteriorWall D w) {a b : Atom w} {x : V}
    (ha : inAtom W x a) (hb : inAtom W x b) : a = b := by
  rw [inAtom_iff] at ha hb
  rcases ha with ⟨n, rfl, rfl⟩ | ⟨s, rfl, hs⟩
  · rcases hb with ⟨m, hm, rfl⟩ | ⟨t, _, ht⟩
    · rw [W.nail.injective hm]
    · exact (W.avoidsNails t n ht).elim
  · rcases hb with ⟨m, rfl, _⟩ | ⟨t, rfl, ht⟩
    · exact (W.avoidsNails s m hs).elim
    · by_cases h : s = t
      · rw [h]
      · exact (W.interiors h hs ht).elim

/-- Recover arc identities along each step of a vertex walk. -/
private theorem chain_arcs {u : V} {vs : List V} (hc : (u :: vs).IsChain D.digraph.Adj) :
    ∃ xs, Follows D u xs ((u :: vs).getLast (by simp)) ∧ xs.map D.head = vs := by
  induction vs generalizing u with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨⟨e, he, he'⟩, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨xs, hxs, hmap⟩ := ih hc
    exact ⟨e :: xs, ⟨he, he' ▸ hxs⟩, by simp [he', hmap]⟩

theorem arcPath_of_dirPath (P : DirectedPaths.DirPath D.digraph) :
    ∃ Q : ArcPath D, Q.start = P.start ∧ Q.finish = P.finish ∧ Q.toWalk.verts = P.verts := by
  obtain ⟨⟨vs, hp, hc⟩, hn⟩ := P
  cases vs with
  | nil => contradiction
  | cons u vs =>
    obtain ⟨xs, hxs, he⟩ := chain_arcs hc
    let Q : Walk D := ⟨u, _, xs, hxs⟩
    have hv : Q.verts = u :: vs := by simp [Q, Walk.verts, he]
    exact ⟨⟨Q, hv ▸ hn⟩, rfl, rfl, hv⟩

theorem dirWalk_of_walk [AddCommGroup G] (P : Walk D) :
    ∃ Q : DirectedPaths.DirWalk D.digraph, Q.start = P.start ∧ Q.finish = P.finish ∧ Q.verts = P.verts := by
  have chain {a b : V} {xs : List E} (h : Follows D a xs b) :
      (a :: xs.map D.head).IsChain D.digraph.Adj := by
    induction xs generalizing a with
    | nil => exact .singleton _
    | cons e xs ih => exact List.isChain_cons_cons.mpr ⟨⟨e, h.1, rfl⟩, ih h.2⟩
  refine ⟨⟨P.verts, List.cons_ne_nil _ _, chain P.follows⟩, rfl, ?_, rfl⟩
  change P.verts.getLast _ = P.finish
  simp [walk_verts_eq]

/-- DirectedPaths's set-terminal Menger theorem, with the actual arc identity chosen for
each edge of the linkage. The hypothesis permits deletion of port vertices. -/
theorem arcMenger [Fintype V] [AddCommGroup G] (S T : Finset V) (k : ℕ)
    (survives : ∀ X : Finset V, X.card < k → ∃ P : Walk D,
      P.start ∈ S ∧ P.finish ∈ T ∧ P.Avoids X) :
    ∃ U : ArcLinkage D k, U.starts ⊆ S ∧ U.ends ⊆ T := by
  classical
  obtain ⟨L, hs, ht⟩ := (DirectedPaths.setMenger D.digraph S T k).mpr (by
    intro X hX
    obtain ⟨P, ha, hb, havoid⟩ := survives X hX
    obtain ⟨Q, h₁, h₂, h₃⟩ := dirWalk_of_walk P
    exact ⟨_, ha, _, hb, Q, h₁, h₂, fun v hv ↦ havoid v (h₃ ▸ hv)⟩)
  choose p hp hq hv using fun i ↦ arcPath_of_dirPath (L.paths i)
  let U : ArcLinkage D k := ⟨p, fun i j hij ↦ by simpa only [hv] using L.disjoint hij⟩
  refine ⟨U, ?_, ?_⟩
  · simpa [U, ArcLinkage.starts, hp, DirectedPaths.Linkage.starts] using hs
  · simpa [U, ArcLinkage.ends, hq, DirectedPaths.Linkage.ends] using ht

theorem arcMenger_exact [Fintype V] [AddCommGroup G] (S T : Finset V) (heq : S.card = T.card)
    (survives : ∀ X : Finset V, X.card < S.card → ∃ P : Walk D,
      P.start ∈ S ∧ P.finish ∈ T ∧ P.Avoids X) :
    ∃ U : ArcLinkage D S.card, U.starts = S ∧ U.ends = T := by
  classical
  obtain ⟨U, hs, ht⟩ := arcMenger S T _ survives
  refine ⟨U, Finset.eq_of_subset_of_card_le hs ?_, Finset.eq_of_subset_of_card_le ht ?_⟩
  · simp
  · simp [heq]

variable [AddCommGroup G]

def joinWalks (P Q : Walk D) (h : P.finish = Q.start) : Walk D where
  start := P.start
  finish := Q.finish
  arcs := P.arcs ++ Q.arcs
  follows := (follows_append _ _).mpr ⟨_, P.follows, h ▸ Q.follows⟩

theorem joinWalks_gain (P Q : Walk D) (h : P.finish = Q.start) :
    (joinWalks P Q h).gain = P.gain + Q.gain := by simp [Walk.gain, joinWalks]

omit [AddCommGroup G] in
theorem joinWalks_avoids (P Q : Walk D) (h : P.finish = Q.start) {X : Finset V}
    (hp : P.Avoids X) (hq : Q.Avoids X) : (joinWalks P Q h).Avoids X := by
  intro x hx
  simp only [joinWalks, Walk.verts, List.map_append, List.mem_cons, List.mem_append] at hx
  rcases hx with h | h | h
  · exact hp _ (List.mem_cons.mpr (Or.inl h))
  · exact hp _ (List.mem_cons_of_mem _ h)
  · exact hq _ (List.mem_cons_of_mem _ h)

/-- Prescribe a potential at the first vertex and integrate the gains of a
simple arc path. An update at its first vertex preserves every later equation
because that vertex does not repeat. -/
theorem path_integral (P : ArcPath D) (z : G) :
    ∃ φ : V → G, φ P.start = z ∧ φ P.finish = z + P.toWalk.gain ∧
      ∀ e ∈ P.arcs, φ (D.head e) = φ (D.tail e) + D.gain e := by
  classical
  obtain ⟨⟨u,v,es,hf⟩,hs⟩ := P
  change (u :: es.map D.head).Nodup at hs
  change ∃ φ : V → G, φ u = z ∧ φ v = z + (es.map D.gain).sum ∧ _
  induction es generalizing u z with
  | nil =>
    obtain rfl : u = v := hf
    exact ⟨fun _ ↦ z, rfl, by simp, by simp⟩
  | cons e es ih =>
    let Q : Walk D := ⟨D.head e, v, es, hf.2⟩
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hs
    change u ∉ Q.verts at hne
    obtain ⟨ψ,hψ,hv,heq⟩ := ih (z + D.gain e) _ hf.2 hnd
    let φ := Function.update ψ u z
    have same {x : V} (hx : x ∈ Q.verts) : φ x = ψ x :=
      Function.update_of_ne (show x ≠ u from fun he ↦ hne (he ▸ hx)) ..
    refine ⟨φ, Function.update_self .., ?_, ?_⟩
    · rw [same (finish_mem_verts Q), hv]
      simp [add_assoc]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [same (start_mem_verts Q), hf.1]
        simpa [φ, Q] using hψ
      · rw [same (head_mem_verts Q ha), same (tail_mem_verts Q ha)]
        exact heq a ha

/-- A nail potential extends over disjoint segment interiors. A segment
whose ends have the prescribed gain then has every individual arc zeroed. -/
theorem extend_nail_potential (W : InteriorWall D w) (π : Nail w → G) :
    ∃ φ : V → G, (∀ n, φ (W.nail n) = π n) ∧
      ∀ s, π s.ends.2 = π s.ends.1 + (W.path s).toWalk.gain →
        ∀ e ∈ (W.path s).arcs, (switched D φ).gain e = 0 := by
  classical
  choose ψ hstart hend hstep using fun s ↦ path_integral (W.path s) (π s.ends.1)
  let interior (s : Segment w) (x : V) := x ∈ (W.path s).toWalk.verts.tail.dropLast
  let φ (x : V) := if hn : ∃ n, W.nail n = x then π hn.choose
    else if hi : ∃ s, interior s x then ψ hi.choose x else 0
  have hn (n : Nail w) : φ (W.nail n) = π n := by
    have he : ∃ n', W.nail n' = W.nail n := ⟨n,rfl⟩
    simp only [φ, dite_eq_left he, W.nail.injective he.choose_spec]
  refine ⟨φ, hn, fun s hs ↦ ?_⟩
  have same {x : V} (hx : x ∈ (W.path s).toWalk.verts) : φ x = ψ s x := by
    rcases segment_vertex_cases _ (W.positive s) hx with rfl | rfl | hx
    · rw [hstart, (W.ends s).1, hn]
    · rw [hend, (W.ends s).2, hn, hs]
    · have hnone : ¬ ∃ n, W.nail n = x := by
        rintro ⟨n,rfl⟩
        exact W.avoidsNails _ _ hx
      have hi : ∃ t, interior t x := ⟨s,hx⟩
      have he : hi.choose = s := by
        by_contra h
        exact W.interiors h hi.choose_spec hx
      simp only [φ, dite_eq_right hnone, dite_eq_left hi, he]
  intro e he
  change D.gain e + φ (D.tail e) - φ (D.head e) = 0
  rw [same (tail_mem_verts _ he), same (head_mem_verts _ he), hstep _ _ he]
  abel

/-- Increment of the incoming-nail potential when the row index increases.
For an upward spoke the gain of the reverse traversal is negated. -/
private def rowIncrement (W : InteriorWall D w) (j : Col w) (k : ℕ) : G :=
  if hk : k+1 < w then
    let r : RowGap w := ⟨⟨k, by omega⟩,hk⟩
    if downward j then (W.path (.split r.val j)).toWalk.gain + (W.path (.spoke r j)).toWalk.gain
    else -((W.path (.split (nextRow r) j)).toWalk.gain + (W.path (.spoke r j)).toWalk.gain)
  else 0

private def rowIntegral (W : InteriorWall D w) (j : Col w) (k : ℕ) : G :=
  ∑ i ∈ Finset.range k, rowIncrement W j i

private theorem rowIntegral_step (W : InteriorWall D w) (j : Col w) (r : RowGap w) :
    rowIntegral W j (nextRow r).val = rowIntegral W j r.val.val +
      (if downward j then (W.path (.split r.val j)).toWalk.gain + (W.path (.spoke r j)).toWalk.gain
       else -((W.path (.split (nextRow r) j)).toWalk.gain + (W.path (.spoke r j)).toWalk.gain)) := by
  simp [rowIntegral, nextRow, Finset.sum_range_succ, rowIncrement, r.property]

theorem nextCol_ne (j : Col w) : nextCol j ≠ j := by
  obtain ⟨k,hk⟩ := j
  cases w with
  | zero => omega
  | succ w =>
    have : NeZero (2*(w+1)) := ⟨by omega⟩
    simp [nextCol, finRotate_apply]

theorem prefixLaw [Fintype V] (W : InteriorWall D w) : PrefixLaw W := by
  classical
  intro c h _ _
  let base (r : Fin w) (j : Col w) :=
    rowIntegral W j r.val - rowIntegral W j (if downward j then c else c+h-1)
  let π (n : Nail w) := base n.1.1 n.1.2 +
    (if n.2 then (W.path (.split n.1.1 n.1.2)).toWalk.gain else 0)
  obtain ⟨φ, hn, hφ⟩ := extend_nail_potential W π
  refine ⟨φ, ?_, ?_⟩
  · intro x hx
    obtain ⟨r,j,_,hr,rfl⟩ := (Finset.mem_filter.mp hx).2
    rw [hn]
    cases hj : downward j <;> simp_all [π,base]
  · intro s _ hcol e he
    apply hφ s _ e he
    cases s with
    | split r j => simp [π, Segment.ends]
    | ring r j => exact (nextCol_ne j hcol.symm).elim
    | spoke r j =>
      have step := rowIntegral_step W j r
      cases hj : downward j <;> simp [Segment.ends, π,base,hj] at step ⊢ <;> rw [step] <;> abel

omit [AddCommGroup G] in
def hitAtoms (W : InteriorWall D w) (X : Finset V) : Finset (Atom w) :=
  X.biUnion fun x ↦ Finset.univ.filter (inAtom W x)

omit [AddCommGroup G] in
theorem mem_hitAtoms (W : InteriorWall D w) {X : Finset V} {a : Atom w} :
    a ∈ hitAtoms W X ↔ ∃ x ∈ X, inAtom W x a := by simp [hitAtoms]

omit [AddCommGroup G] in
theorem card_hitAtoms (W : InteriorWall D w) (X : Finset V) :
    (hitAtoms W X).card ≤ X.card := by
  unfold hitAtoms
  calc
    _ ≤ X.card * 1 := Finset.card_biUnion_le_card_mul X (fun x ↦ Finset.univ.filter (inAtom W x)) 1 fun x _ ↦
      Finset.card_le_one.mpr fun _ ha _ hb ↦
        atom_unique W (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    _ = X.card := Nat.mul_one _

theorem atom_on_segment (W : InteriorWall D w) (s : Segment w) {x : V}
    (hx : x ∈ (W.path s).toWalk.verts) :
    ∃ a, inAtom W x a ∧ (a = nailAtom s.ends.1 ∨ a = nailAtom s.ends.2 ∨ a = s.atom) := by
  rcases segment_vertex_cases _ (W.positive s) hx with hx | hx | hx
  · rw [hx, (W.ends s).1]
    exact ⟨_,nail_inAtom _ _, Or.inl rfl⟩
  · rw [hx, (W.ends s).2]
    exact ⟨_,nail_inAtom _ _, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, Or.inr (Or.inr ⟨s,rfl,hx⟩), Or.inr (Or.inr rfl)⟩

omit [AddCommGroup G] in
theorem restrictWalk (S : Finset E) (P : Walk D) (h : ∀ e ∈ P.arcs, e ∈ S) :
    ∃ Q : Walk (onArcs D S), Q.start = P.start ∧ Q.finish = P.finish ∧
      Q.arcs.map Subtype.val = P.arcs ∧ Q.verts = P.verts := by
  have aux (xs : List E) {u v : V} (h : ∀ e ∈ xs, e ∈ S) (hf : Follows D u xs v) :
      ∃ ys : List S, ys.map Subtype.val = xs ∧ Follows (onArcs D S) u ys v := by
    induction xs generalizing u with
    | nil => exact ⟨[], rfl, hf⟩
    | cons e es ih =>
      obtain ⟨ys,hy,ht⟩ := ih (fun t hm ↦ h _ (.tail _ hm)) hf.2
      exact ⟨⟨e,h _ List.mem_cons_self⟩ :: ys, by simp [hy], hf.1, ht⟩
  obtain ⟨ys,hy,hf⟩ := aux P.arcs h P.follows
  refine ⟨⟨_,_,ys,hf⟩,rfl,rfl,hy,?_⟩
  change _ :: ys.map (fun e : S ↦ D.head e.val) = P.start :: P.arcs.map D.head
  rw [← hy, List.map_map]
  rfl

omit [AddCommGroup G] in
theorem follows_map {V' E' G' : Type*} {D' : GainMultidigraph V' E' G'}
    (f : V → V') (g : E → E') (hs : ∀ e, D'.tail (g e) = f (D.tail e))
    (ht : ∀ e, D'.head (g e) = f (D.head e)) {u v : V} {es : List E}
    (h : Follows D u es v) : Follows D' (f u) (es.map g) (f v) := by
  induction es generalizing u with
  | nil => exact congrArg f h
  | cons e es ih =>
    exact ⟨(hs e).trans (congrArg f h.1),ht e ▸ ih h.2⟩

def forgetWalk {S : Finset E} (P : Walk (onArcs D S)) : Walk D :=
  ⟨P.start,P.finish,P.arcs.map Subtype.val,
    follows_map id Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) P.follows⟩

omit [AddCommGroup G] in
theorem forgetWalk_verts {S : Finset E} (P : Walk (onArcs D S)) : (forgetWalk P).verts = P.verts := by
  simp [Walk.verts,forgetWalk,onArcs]

theorem forgetWalk_gain {S : Finset E} (P : Walk (onArcs D S)) : (forgetWalk P).gain = P.gain := by
  simp [Walk.gain,forgetWalk,onArcs]

/-- Reachability in the specified arc set after vertex deletions. -/
def CanReach (R : GainMultidigraph V E G) (X : Finset V) (x y : V) : Prop :=
  ∃ P : Walk R, P.start = x ∧ P.finish = y ∧ P.Avoids X

omit [AddCommGroup G] in
theorem CanReach.refl {x : V} {X : Finset V} (hx : x ∉ X) : CanReach D X x x :=
  ⟨⟨x,x,[],rfl⟩,rfl,rfl,by simpa [Walk.Avoids, Walk.verts] using hx⟩

omit [AddCommGroup G] in
theorem CanReach.trans {x y z : V} {X : Finset V}
    (h : CanReach D X x y) (h' : CanReach D X y z) : CanReach D X x z := by
  obtain ⟨P,hx,hy,hP⟩ := h
  obtain ⟨Q,hy',hz,hQ⟩ := h'
  exact ⟨joinWalks P Q (hy.trans hy'.symm),hx,hz,joinWalks_avoids _ _ _ hP hQ⟩

omit [AddCommGroup G] in
theorem CanReach.mono {S T : Finset E} (hst : S ⊆ T) {x y : V} {X : Finset V}
    (h : CanReach (onArcs D S) X x y) : CanReach (onArcs D T) X x y := by
  obtain ⟨P,hp,hq,hX⟩ := h
  obtain ⟨Q,hs,ht,_,hv⟩ := restrictWalk T (forgetWalk P) (by
    intro e he
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    exact hst f.property)
  exact ⟨Q,hs.trans hp,ht.trans hq,fun z hz ↦ hX z (hv.trans (forgetWalk_verts P) ▸ hz)⟩

theorem segment_reaches (W : InteriorWall D w) (s : Segment w) {S : Finset E} {X : Finset V}
    (hS : ∀ e ∈ (W.path s).arcs, e ∈ S)
    (hfresh : ∀ a ∈ hitAtoms W X,
      a ≠ nailAtom s.ends.1 ∧ a ≠ nailAtom s.ends.2 ∧ a ≠ s.atom) :
    CanReach (onArcs D S) X (W.nail s.ends.1) (W.nail s.ends.2) := by
  obtain ⟨Q,hs,he,_,hv⟩ := restrictWalk S (W.path s).toWalk hS
  refine ⟨Q,hs.trans (W.ends s).1,he.trans (W.ends s).2,fun x hx hxX ↦ ?_⟩
  obtain ⟨a,ha,hkind⟩ := atom_on_segment W s (hv ▸ hx)
  obtain ⟨h₁,h₂,h₃⟩ := hfresh a ((mem_hitAtoms W).mpr ⟨x,hxX,ha⟩)
  tauto

/-- Avoiding all hit atoms of one row or column suffices for any segment
whose two nails and interior have that same coordinate. -/
theorem reaches_on_coordinate {α : Type*} (W : InteriorWall D w) {b n : ℕ} {X : Finset V}
    [DecidableEq α] (f : Atom w → α) (i : α) (hi : i ∉ (hitAtoms W X).image f)
    (s : Segment w) (hs : s.inBand b n) (hn₁ : f (nailAtom s.ends.1) = i)
    (hn₂ : f (nailAtom s.ends.2) = i) (ha : f s.atom = i) [Fintype E] :
    CanReach (onArcs D (bandArcs W b n)) X (W.nail s.ends.1) (W.nail s.ends.2) := by
  apply segment_reaches W s (fun e he ↦ (mem_bandArcs W).mpr ⟨s,hs,he⟩)
  intro a hhit
  have hne : f a ≠ i := fun h ↦ hi (h ▸ Finset.mem_image_of_mem f hhit)
  exact ⟨fun h ↦ hne ((congrArg f h).trans hn₁),fun h ↦ hne ((congrArg f h).trans hn₂),
    fun h ↦ hne ((congrArg f h).trans ha)⟩

variable [Fintype E]

theorem ring_reaches (W : InteriorWall D w) {b n : ℕ} {X : Finset V}
    (r : Fin w) (hr : inRows b n r.val) (hclean : r ∉ (hitAtoms W X).image (·.1.1))
    (j k : Col w) :
    CanReach (onArcs D (bandArcs W b n)) X (W.nail ((r,j),false)) (W.nail ((r,k),false)) := by
  classical
  let R := onArcs D (bandArcs W b n)
  have sp (i : Col w) : CanReach R X (W.nail ((r,i),false)) (W.nail ((r,i),true)) :=
    reaches_on_coordinate W (·.1.1) r hclean (.split r i) hr rfl rfl rfl
  have step (i : Col w) : CanReach R X (W.nail ((r,i),false)) (W.nail ((r,nextCol i),false)) :=
    (sp i).trans (reaches_on_coordinate W (·.1.1) r hclean (.ring r i) hr rfl rfl rfl)
  have loop (m : ℕ) : CanReach R X (W.nail ((r,j),false)) (W.nail ((r,(nextCol^[m]) j),false)) := by
    induction m with
    | zero =>
      obtain ⟨P,hP,_,hX⟩ := sp j
      exact CanReach.refl (hP ▸ hX _ (start_mem_verts P))
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (step _)
  have : NeZero (2*w) := j.neZero
  have hturn : (nextCol^[(k-j).val]) j = k := by
    change ((finRotate (2*w))^[(k-j).val]) j = k
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    abel
  exact hturn ▸ loop (k-j).val

private theorem rows_chain (R : Fin w → Fin w → Prop) (r s : Fin w) (hrs : r.val ≤ s.val)
    (hrefl : R r r) (htrans : ∀ i j k, R i j → R j k → R i k)
    (hstep : ∀ t : RowGap w, r.val ≤ t.val.val → (nextRow t).val ≤ s.val → R t.val (nextRow t)) :
    R r s := by
  have go (k : ℕ) : ∀ v : Fin w, v.val = r.val + k → v.val ≤ s.val → R r v := by
    induction k with
    | zero =>
      intro v hv _
      have : v = r := Fin.ext (by omega)
      exact this ▸ hrefl
    | succ k ih =>
      intro v hv hle
      let t : RowGap w := ⟨⟨r.val+k,by omega⟩, by change r.val+k+1 < w; omega⟩
      have he : nextRow t = v := Fin.ext (by change r.val+k+1 = v.val; omega)
      exact he ▸ htrans r _ _ (ih t.val rfl (by change r.val+k ≤ s.val; omega))
        (hstep t (Nat.le_add_right ..) (he ▸ hle))
  exact go (s.val-r.val) s (by omega) le_rfl

private theorem on_spoke (W : InteriorWall D w) {X : Finset V} {b n : ℕ} (j : Col w)
    (hj : j ∉ (hitAtoms W X).image (·.1.2)) (r s : Fin w)
    (hr : inRows b n r.val) (hs : inRows b n s.val) (hrs : r.val ≤ s.val) :
    let R := onArcs D (bandArcs W b n)
    let v := fun t : Fin w ↦ W.nail ((t,j),false)
    if downward j then CanReach R X (v r) (v s) else CanReach R X (v s) (v r) := by
  classical
  dsimp only
  let R := onArcs D (bandArcs W b n)
  let lo (i : Fin w) := W.nail ((i,j),false)
  let hi (i : Fin w) := W.nail ((i,j),true)
  have sp (i : Fin w) (hit : inRows b n i.val) : CanReach R X (lo i) (hi i) :=
    reaches_on_coordinate W (·.1.2) j hj (.split i j) hit rfl rfl rfl
  have avoid (i : Fin w) (hit : inRows b n i.val) : lo i ∉ X := by
    obtain ⟨P,hp,_,hX⟩ := sp i hit
    exact hp ▸ hX _ (start_mem_verts P)
  have gap (t : RowGap w) (ht : r.val ≤ t.val.val) (ht' : (nextRow t).val ≤ s.val) :
      (Segment.spoke t j).inBand b n := by
    change inRows b n t.val.val ∧ inRows b n (t.val.val+1)
    simp only [inRows,nextRow] at *
    omega
  cases hd : downward j
  · simp only [Bool.false_eq_true, ite_false]
    apply rows_chain (fun x y ↦ CanReach R X (lo y) (lo x)) r s hrs
      (CanReach.refl (avoid r hr)) (fun _ _ _ h h' ↦ h'.trans h)
    intro t ht ht'
    have hb := gap t ht ht'
    apply (sp _ hb.2).trans
    simpa [lo,hi,Segment.ends,hd] using reaches_on_coordinate W (·.1.2) j hj
      (.spoke t j) hb (by simp [Segment.ends,hd,nailAtom]) (by simp [Segment.ends,hd,nailAtom]) rfl
  · simp only [ite_true]
    apply rows_chain (fun x y ↦ CanReach R X (lo x) (lo y)) r s hrs
      (CanReach.refl (avoid r hr)) (fun _ _ _ h h' ↦ h.trans h')
    intro t ht ht'
    have hb := gap t ht ht'
    apply (sp _ hb.1).trans
    simpa [lo,hi,Segment.ends,hd] using reaches_on_coordinate W (·.1.2) j hj
      (.spoke t j) hb (by simp [Segment.ends,hd,nailAtom]) (by simp [Segment.ends,hd,nailAtom]) rfl

omit [AddCommGroup G] [Fintype E] in
/-- Distinct ports on the same side of a zone have distinct spoke columns. -/
private theorem spare_port [Fintype V] (W : InteriorWall D w) (b n : ℕ) (t : Bool)
    (J : Finset V) (hJ : J ⊆ ports W b n t Finset.univ) (C : Finset (Col w))
    (hlt : C.card < J.card) :
    ∃ (r : Fin w) (j : Col w), W.nail ((r,j),t) ∈ J ∧ j ∉ C ∧
      r.val = (if downward j = t then b+n-1 else b) := by
  classical
  have rep (x : J) : ∃ (r : Fin w) (j : Col w),
      r.val = (if downward j = t then b+n-1 else b) ∧ x.val = W.nail ((r,j),t) := by
    obtain ⟨r,j,_,hr,hx⟩ := (Finset.mem_filter.mp (hJ x.property)).2
    exact ⟨r,j,hr,hx⟩
  choose r j hr hx using rep
  have inj : Function.Injective j := by
    intro x y he
    have hr' : r x = r y := Fin.ext (by rw [hr, hr, he])
    exact Subtype.ext (by rw [hx x,hx y,hr',he])
  obtain ⟨x,hc⟩ : ∃ x, j x ∉ C := by
    by_contra! hall
    let f (x : J) : C := ⟨j x,hall x⟩
    have small := Fintype.card_le_of_injective f (fun x y he ↦ inj (congrArg Subtype.val he))
    simp only [Fintype.card_coe] at small
    omega
  exact ⟨r x,j x,hx x ▸ x.property,hc,hr x⟩

theorem zoneRouting [Fintype V] (W : InteriorWall D w) : ZoneRouting W := by
  classical
  intro b n hn hbound J hJ I hI hcard hsize
  apply arcMenger_exact _ _ hcard
  intro X hx
  let H := hitAtoms W X
  let rows := H.image (·.1.1)
  let cols := H.image (·.1.2)
  have hrSize : rows.card < n := (Finset.card_image_le.trans (card_hitAtoms W X)).trans_lt
    (hx.trans_le hsize)
  have hcSize : cols.card < J.card := (Finset.card_image_le.trans (card_hitAtoms W X)).trans_lt hx
  obtain ⟨u,j,hj,cleanJ,hu⟩ := spare_port W b n false J hJ cols hcSize
  obtain ⟨v,k,hk,cleanK,hv⟩ := spare_port W b n true I hI cols (hcard ▸ hcSize)
  let f (i : Fin n) : Fin w := ⟨b+i.val, by omega⟩
  obtain ⟨i,hi⟩ : ∃ i, f i ∉ rows := by
    by_contra! hall
    let g (i : Fin n) : rows := ⟨f i, hall i⟩
    have inj : Function.Injective g := by
      intro i j he
      have he' := congrArg (fun t : rows ↦ t.val.val) he
      exact Fin.ext (Nat.add_left_cancel (show b+i.val = b+j.val from he'))
    have small := Fintype.card_le_of_injective g inj
    simp only [Fintype.card_fin, Fintype.card_coe] at small
    omega
  let r := f i
  have hr : inRows b n r.val := by change b ≤ b+i.val ∧ b+i.val < b+n; omega
  let R := onArcs D (bandArcs W b n)
  let entry (r : Fin w) (j : Col w) := W.nail ((r,j),false)
  have hu' : inRows b n u.val := by
    cases hd : downward j <;> simp [hd] at hu <;> unfold inRows <;> omega
  have hv' : inRows b n v.val := by
    cases hd : downward k <;> simp [hd] at hv <;> unfold inRows <;> omega
  have fromJ : CanReach R X (entry u j) (entry r j) := by
    cases hd : downward j
    · simp [hd] at hu
      simpa [hd, entry, R] using on_spoke W j cleanJ r u hr hu' (by obtain ⟨_,_⟩ := hr; omega)
    · simp [hd] at hu
      simpa [hd, entry, R] using on_spoke W j cleanJ u r hu' hr (by obtain ⟨_,_⟩ := hr; omega)
  have toI : CanReach R X (entry r k) (entry v k) := by
    cases hd : downward k
    · simp [hd] at hv
      simpa [hd, entry, R] using on_spoke W k cleanK v r hv' hr (by obtain ⟨_,_⟩ := hr; omega)
    · simp [hd] at hv
      simpa [hd, entry, R] using on_spoke W k cleanK r v hr hv' (by obtain ⟨_,_⟩ := hr; omega)
  have last : CanReach R X (entry v k) (W.nail ((v,k),true)) :=
    reaches_on_coordinate W (·.1.2) k cleanK (.split v k) hv' rfl rfl rfl
  obtain ⟨P,hP,hQ,hX⟩ := fromJ.trans ((ring_reaches W r hr hi j k).trans (toI.trans last))
  exact ⟨P,hP ▸ hj,hQ ▸ hk,hX⟩

end GroupOptimization.WallAccess
namespace GroupOptimization.WallAccess

open GroupOptimization.GainGraphs
open scoped Classical BigOperators

variable {A I V E G : Type*} {D : GainMultidigraph V E G}

variable {w : ℕ} [AddCommGroup G]

omit [AddCommGroup G] in
theorem segment_ends_injective : Function.Injective (@Segment.ends w) := by
  intro a b he
  cases a with
  | split r j =>
    cases b with
    | split s k => simpa [Segment.ends] using he
    | ring s k => simp [Segment.ends] at he
    | spoke s k => cases h : downward k <;> simp [Segment.ends,h] at he
  | ring r j =>
    cases b with
    | split s k => simp [Segment.ends] at he
    | ring s k => simp only [Segment.ends,Prod.mk.injEq] at he; congr <;> tauto
    | spoke s k =>
      cases h : downward k <;> simp [Segment.ends,h] at he <;>
        exact ((nextCol_ne j) (by grind)).elim
  | spoke r j =>
    cases b with
    | split s k => cases h : downward j <;> simp [Segment.ends,h] at he
    | ring s k =>
      cases h : downward j <;> simp [Segment.ends,h] at he <;>
        exact ((nextCol_ne k) (by grind)).elim
    | spoke s k =>
      cases h₁ : downward j <;> cases h₂ : downward k <;> simp [Segment.ends,h₁,h₂] at he <;>
        congr 1 <;> first | apply Subtype.ext; grind | grind

theorem tail_ne_finish (P : ArcPath D) {e : E} (he : e ∈ P.arcs) :
    D.tail e ≠ P.finish := by
  have hs := P.simple
  rw [walk_verts_eq,List.nodup_append] at hs
  exact fun h ↦ hs.2.2 _ (List.mem_map_of_mem (f := D.tail) he) _ List.mem_cons_self h

omit [AddCommGroup G] in
theorem head_ne_start (P : ArcPath D) {e : E} (he : e ∈ P.arcs) :
    D.head e ≠ P.start := by
  have hn := (List.nodup_cons.mp P.simple).1
  exact fun h ↦ hn (h ▸ List.mem_map_of_mem (f := D.head) he)

/-- Distinct wall segments meet only at nails that are endpoints of both. -/
theorem segment_contacts (W : InteriorWall D w) {s t : Segment w} (hne : s ≠ t) {v : V}
    (hs : v ∈ (W.path s).toWalk.verts) (ht : v ∈ (W.path t).toWalk.verts) :
    (v = (W.path s).start ∨ v = (W.path s).finish) ∧
    (v = (W.path t).start ∨ v = (W.path t).finish) := by
  have sep {a b : Segment w} (h : a ≠ b)
      (ha : v ∈ (W.path a).toWalk.verts.tail.dropLast) (hb : v ∈ (W.path b).toWalk.verts) : False := by
    rcases segment_vertex_cases _ (W.positive b) hb with hx | hx | h'
    · rw [hx,(W.ends b).1] at ha
      exact W.avoidsNails _ _ ha
    · rw [hx,(W.ends b).2] at ha
      exact W.avoidsNails _ _ ha
    · exact W.interiors h ha h'
  constructor
  · rcases segment_vertex_cases _ (W.positive s) hs with h | h | h
    exacts [Or.inl h,Or.inr h,(sep hne h ht).elim]
  · rcases segment_vertex_cases _ (W.positive t) ht with h | h | h
    exacts [Or.inl h,Or.inr h,(sep hne.symm h hs).elim]

theorem segment_arc_unique (W : InteriorWall D w) {s t : Segment w} {e : E}
    (hs : e ∈ (W.path s).arcs) (ht : e ∈ (W.path t).arcs) : s = t := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := segment_contacts W h (tail_mem_verts _ hs) (tail_mem_verts _ ht)
  obtain ⟨h₃,h₄⟩ := segment_contacts W h (head_mem_verts _ hs) (head_mem_verts _ ht)
  apply h
  apply segment_ends_injective
  apply Prod.ext <;> apply W.nail.injective
  · rw [← (W.ends s).1,← (W.ends t).1]
    exact (h₁.resolve_right (tail_ne_finish _ hs)).symm.trans (h₂.resolve_right (tail_ne_finish _ ht))
  · rw [← (W.ends s).2,← (W.ends t).2]
    exact (h₃.resolve_left (head_ne_start _ hs)).symm.trans (h₄.resolve_left (head_ne_start _ ht))

/-- A subdivision described by arc identities. The pattern may have parallel
arcs. Expanding a pattern path always uses the given host paths. -/
structure PathSubdivision (D : GainMultidigraph V E G) (A I : Type*) where
  branch : A ↪ V
  src : I → A
  dst : I → A
  path : I → ArcPath D
  ends : ∀ s, (path s).start = branch (src s) ∧ (path s).finish = branch (dst s)
  positive : ∀ s, (path s).arcs ≠ []
  avoids : ∀ s a, branch a ∉ (path s).toWalk.verts.tail.dropLast
  disjoint : Pairwise fun s t ↦
    (path s).toWalk.verts.tail.dropLast.Disjoint (path t).toWalk.verts.tail.dropLast

namespace PathSubdivision

variable (H : PathSubdivision D A I)

def pattern : GainMultidigraph A I G := ⟨⟨H.src,H.dst⟩,fun e ↦ (H.path e).toWalk.gain⟩

def expandWalk (P : Walk H.pattern) : Walk D where
  start := H.branch P.start
  finish := H.branch P.finish
  arcs := P.arcs.flatMap fun e ↦ (H.path e).arcs
  follows := by
    have exp {u v : A} {es : List I} (h : Follows H.pattern u es v) :
        Follows D (H.branch u) (es.flatMap fun e ↦ (H.path e).arcs) (H.branch v) := by
      induction es generalizing u with
      | nil => exact congrArg H.branch h
      | cons e es ih =>
        apply (follows_append _ _).mpr
        refine ⟨H.branch (H.dst e),?_,ih h.2⟩
        rw [← (H.ends e).2, ← (show H.src e = u from h.1), ← (H.ends e).1]
        exact (H.path e).follows
    exact exp P.follows

theorem expand_gain (P : Walk H.pattern) : (H.expandWalk P).gain = P.gain := by
  change ((P.arcs.flatMap _).map _).sum = (P.arcs.map _).sum
  induction P.arcs with
  | nil => rfl
  | cons e es ih => simp [ih,pattern,Walk.gain]

def middle (s : I) := (H.path s).toWalk.verts.tail.dropLast

private theorem tails_frame (s : I) : (H.path s).arcs.map D.tail = H.branch (H.src s) :: H.middle s := by
  obtain ⟨e,es,he⟩ := List.exists_cons_of_ne_nil (H.positive s)
  have hf := (H.path s).follows
  rw [he] at hf
  rw [he]
  simp only [List.map_cons,List.cons.injEq]
  exact ⟨hf.1.trans (H.ends s).1,by simp [middle, walk_verts_eq, he]⟩

/-- Interior vertices of a segment belong to the pattern vertex at its tail. -/
def Owned (a : A) (v : V) : Prop := v = H.branch a ∨ ∃ s, H.src s = a ∧ v ∈ H.middle s

omit [AddCommGroup G] in
theorem owned_unique {a b : A} {v : V} (ha : H.Owned a v) (hb : H.Owned b v) : a = b := by
  rcases ha with rfl | ⟨s,rfl,hs⟩ <;> rcases hb with h | ⟨t,rfl,ht⟩
  · exact H.branch.injective h
  · exact (H.avoids t a ht).elim
  · exact (H.avoids s b (h ▸ hs)).elim
  · by_cases eq : s = t
    · rw [eq]
    · exact (H.disjoint eq hs ht).elim

private theorem tails_owned (s : I) {v : V} (hv : v ∈ (H.path s).arcs.map D.tail) :
    H.Owned (H.src s) v := by
  rw [H.tails_frame] at hv
  exact (List.mem_cons.mp hv).elim Or.inl (fun h ↦ Or.inr ⟨s,rfl,h⟩)

theorem expanded_verts (P : Walk H.pattern) : (H.expandWalk P).verts =
    (P.arcs.flatMap fun s ↦ (H.path s).arcs.map D.tail) ++ [H.branch P.finish] := by
  simp [walk_verts_eq,expandWalk,List.map_flatMap]

theorem owner_of_visit (P : Walk H.pattern) {x : V} (hx : x ∈ (H.expandWalk P).verts) :
    ∃ a ∈ P.verts, H.Owned a x := by
  rw [H.expanded_verts] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp h
    exact ⟨_,tail_mem_verts P he,H.tails_owned e hv⟩
  · exact ⟨_,finish_mem_verts _,Or.inl (List.mem_singleton.mp h)⟩

theorem expand_simple (P : ArcPath H.pattern) : (H.expandWalk P.toWalk).verts.Nodup := by
  have hp := P.simple
  rw [walk_verts_eq,List.nodup_append] at hp
  rw [H.expanded_verts,List.nodup_append]
  refine ⟨List.nodup_flatMap.mpr ⟨fun s _ ↦ ?_,?_⟩,by simp,?_⟩
  · have hn := (H.path s).simple
    rw [walk_verts_eq,List.nodup_append] at hn
    exact hn.1
  · have h : P.arcs.Pairwise (fun s t ↦ H.src s ≠ H.src t) := List.pairwise_map.mp hp.1
    exact h.imp fun {s t} hst x hxs hxt ↦
      hst (H.owned_unique (H.tails_owned s hxs) (H.tails_owned t hxt))
  · intro x hx y hy he
    obtain ⟨s,hs,hx⟩ := List.mem_flatMap.mp hx
    obtain rfl := List.mem_singleton.mp hy
    have hsrc := H.owned_unique (H.tails_owned s hx) (Or.inl he)
    exact hp.2.2 _ (List.mem_map_of_mem (f := H.pattern.tail) hs) _ List.mem_cons_self hsrc

def expandPath (P : ArcPath H.pattern) : ArcPath D := ⟨H.expandWalk P.toWalk,H.expand_simple P⟩

theorem disjoint_expanded {P Q : Walk H.pattern} (hd : P.verts.Disjoint Q.verts) :
    (H.expandWalk P).verts.Disjoint (H.expandWalk Q).verts := by
  intro x hp hq
  obtain ⟨a,ha,hoa⟩ := H.owner_of_visit P hp
  obtain ⟨b,hb,hob⟩ := H.owner_of_visit Q hq
  exact hd ha (H.owned_unique hoa hob ▸ hb)

def expandLinkage {k : ℕ} (L : ArcLinkage H.pattern k) : ArcLinkage D k :=
  ⟨fun i ↦ H.expandPath (L.path i), fun _ _ hn ↦ H.disjoint_expanded (L.disjoint hn)⟩

theorem visit_cases (P : Walk H.pattern) {x : V} (hx : x ∈ (H.expandWalk P).verts) :
    (∃ a ∈ P.verts, x = H.branch a) ∨ ∃ s ∈ P.arcs, x ∈ H.middle s := by
  rw [H.expanded_verts] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨s,hs,hv⟩ := List.mem_flatMap.mp h
    rw [H.tails_frame] at hv
    rcases List.mem_cons.mp hv with he | hm
    · exact Or.inl ⟨_,tail_mem_verts P hs,he⟩
    · exact Or.inr ⟨s,hs,hm⟩
  · exact Or.inl ⟨_,finish_mem_verts P,List.mem_singleton.mp h⟩

end PathSubdivision

def InteriorWall.subdivision {w : ℕ} (W : InteriorWall D w) : PathSubdivision D (Nail w) (Segment w) :=
  ⟨W.nail,fun s ↦ s.ends.1,fun s ↦ s.ends.2,W.path,W.ends,W.positive,W.avoidsNails,W.interiors⟩

theorem interior_mem_iff (P : ArcPath D) (hP : P.arcs ≠ []) {x : V} :
    x ∈ P.toWalk.verts.tail.dropLast ↔ x ∈ P.toWalk.verts ∧ x ≠ P.start ∧ x ≠ P.finish := by
  constructor
  · intro hm
    have htail := List.mem_of_mem_dropLast hm
    refine ⟨List.mem_of_mem_tail htail,fun h ↦ (List.nodup_cons.mp P.simple).1 (h ▸ htail),?_⟩
    obtain ⟨e,es,he⟩ := List.exists_cons_of_ne_nil hP
    rw [walk_verts_eq,he] at hm
    simp only [List.map_cons,List.cons_append,List.tail_cons,List.dropLast_append_cons,
      List.dropLast_singleton,List.append_nil] at hm
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
    exact tail_ne_finish P (he ▸ List.mem_cons_of_mem _ hf)
  · rintro ⟨hv,hs,he⟩
    exact (segment_vertex_cases P.toWalk hP hv).resolve_left hs |>.resolve_left he

namespace PathSubdivision

variable (H : PathSubdivision D A I)

/-- Expanding an entire wall preserves disjoint interiors. A host interior
vertex belongs either to a pattern vertex or to one specific pattern arc. -/
def expandWall (W : InteriorWall H.pattern w) : InteriorWall D w := by
  classical
  have pos (s : Segment w) : (H.expandPath (W.path s)).arcs ≠ [] := by
    obtain ⟨e,es,he⟩ := List.exists_cons_of_ne_nil (W.positive s)
    change ((W.path s).arcs.flatMap _) ≠ []
    simp [he,H.positive]
  have inner {s : Segment w} {x : V} (hx : x ∈ (H.expandPath (W.path s)).toWalk.verts.tail.dropLast) :
      (∃ a ∈ (W.path s).toWalk.verts.tail.dropLast, x = H.branch a) ∨
      ∃ i ∈ (W.path s).arcs, x ∈ H.middle i := by
    obtain ⟨hv,hstart,hend⟩ := (interior_mem_iff _ (pos s)).mp hx
    rcases H.visit_cases _ hv with ⟨a,ha,rfl⟩ | h
    · apply Or.inl
      exact ⟨a,(interior_mem_iff _ (W.positive s)).mpr
        ⟨ha,fun he ↦ hstart (congrArg H.branch he),fun he ↦ hend (congrArg H.branch he)⟩,rfl⟩
    · exact Or.inr h
  refine ⟨W.nail.trans H.branch,fun s ↦ H.expandPath (W.path s),
    fun s ↦ ⟨congrArg H.branch (W.ends s).1,congrArg H.branch (W.ends s).2⟩,pos,?_,?_⟩
  · intro s n hx
    rcases inner hx with ⟨a,ha,he⟩ | ⟨i,_,hi⟩
    · exact W.avoidsNails _ n (H.branch.injective he ▸ ha)
    · exact H.avoids _ _ hi
  · intro s t hst x hx hy
    rcases inner hx with ⟨a,ha,rfl⟩ | ⟨i,hi,hxi⟩ <;> rcases inner hy with ⟨b,hb,he⟩ | ⟨j,hj,hxj⟩
    · exact W.interiors hst ha (H.branch.injective he ▸ hb)
    · exact H.avoids _ _ hxj
    · exact H.avoids _ _ (he ▸ hxi)
    · have hn : i ≠ j := fun eq ↦ hst (segment_arc_unique W hi (eq ▸ hj))
      exact H.disjoint hn hxi hxj

end PathSubdivision

/-- Make a path from its indexed vertices and its chosen arcs in traversal order. -/
def indexedPath {k : ℕ} (v : Fin (k+1) → V) (e : Fin k → E)
    (hs : ∀ i, D.tail (e i) = v i.castSucc) (ht : ∀ i, D.head (e i) = v i.succ)
    (hn : Function.Injective v) : ArcPath D := by
  have hf : Follows D (v 0) (List.ofFn e) (v (Fin.last k)) := by
    clear hn
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.ofFn_succ]
      exact ⟨hs 0, ht 0 ▸ ih (v ∘ Fin.succ) _ (fun i ↦ hs i.succ) (fun i ↦ ht i.succ)⟩
  refine ⟨⟨_,_,_,hf⟩,?_⟩
  change (v 0 :: (List.ofFn e).map D.head).Nodup
  have h : (List.ofFn e).map D.head = List.ofFn (v ∘ Fin.succ) := by
    rw [List.map_ofFn]; exact congrArg List.ofFn (funext ht)
  rw [h]
  exact List.ofFn_succ (f := v) ▸ List.nodup_ofFn.mpr hn

omit [AddCommGroup G] in
theorem indexedPath_verts {k : ℕ} (v : Fin (k+1) → V) (e : Fin k → E)
    (hs : ∀ i, D.tail (e i) = v i.castSucc) (ht : ∀ i, D.head (e i) = v i.succ)
    (hn : Function.Injective v) : (indexedPath v e hs ht hn).toWalk.verts = List.ofFn v := by
  change v 0 :: (List.ofFn e).map D.head = _
  rw [List.map_ofFn,List.ofFn_succ (f := v)]
  exact congrArg (v 0 :: ·) (congrArg List.ofFn (funext ht))

private abbrev WallEdge (q : ℕ) :=
  {ab : LinkageWall.WallVert q × LinkageWall.WallVert q // (LinkageWall.CylindricalWall q).Adj ab.1 ab.2}

private def subdivOfWall {q : ℕ} (T : LinkageWall.WallSubdivision D.digraph q) :
    PathSubdivision D (LinkageWall.WallVert q) (WallEdge q) := by
  let P (e : WallEdge q) := (arcPath_of_dirPath (T.arcPath e.property)).choose
  have hp (e : WallEdge q) := (arcPath_of_dirPath (T.arcPath e.property)).choose_spec
  refine ⟨T.branch,fun e ↦ e.val.1,fun e ↦ e.val.2,P,fun e ↦
    ⟨(hp e).1.trans (T.endpoints e.property).1,(hp e).2.1.trans (T.endpoints e.property).2⟩,?_,?_,?_⟩
  · intro e he
    have hv : (P e).toWalk.verts = (T.arcPath e.property).verts := (hp e).2.2
    have hlen := T.positiveLength e.property
    rw [← hv] at hlen
    simp [Walk.verts,he] at hlen
  · intro e a
    change T.branch a ∉ (P e).toWalk.verts.tail.dropLast
    rw [show (P e).toWalk.verts = _ from (hp e).2.2]
    exact T.avoidsBranch _ _
  · intro e f hn
    rw [show (P e).toWalk.verts = _ from (hp e).2.2,show (P f).toWalk.verts = _ from (hp f).2.2]
    exact T.disjointInteriors _ _ (fun h ↦ hn (Subtype.ext h))

omit [AddCommGroup G] in
private theorem subdivOfWall_verts {q : ℕ} (T : LinkageWall.WallSubdivision D.digraph q) (e : WallEdge q) :
    ((subdivOfWall T).path e).toWalk.verts = (T.arcPath e.property).verts :=
  (arcPath_of_dirPath (T.arcPath e.property)).choose_spec.2.2

/-- Positions on an original interior ring count the incoming and outgoing
nails separately. The last retained gap crosses all positions from the end
of the retained prefix to the wrap at position zero. -/
structure CropWindow where
  q : ℕ
  b : ℕ
  w : ℕ
  hb : 0 < b
  hw : 0 < w
  fits : b+w < q

namespace CropWindow

variable (C : CropWindow)

def row (r : Fin C.w) : Fin C.q := ⟨C.b+r.val, by have := C.fits; omega⟩

theorem interior_row (r : Fin C.w) : LinkageWall.lastHalf (C.row r) = 1 := by
  have := C.hb
  have := C.fits
  simp [LinkageWall.lastHalf,row,show 0 < C.b+r.val by omega,show C.b+r.val+1<C.q by omega]

def node (r : Fin C.w) (z : Fin (4*C.q)) : LinkageWall.WallVert C.q :=
  ⟨(C.row r,⟨z.val / 2,by omega⟩),⟨z.val%2,by rw [show LinkageWall.lastHalf _ = 1 from C.interior_row r]; omega⟩⟩

theorem node_inj {r s : Fin C.w} {z t : Fin (4*C.q)} (he : C.node r z = C.node s t) :
    r = s ∧ z = t := by
  have hr := congrArg (fun a : LinkageWall.WallVert C.q ↦ a.1.1.val) he
  have hcol := congrArg (fun a : LinkageWall.WallVert C.q ↦ a.1.2.val) he
  have hhalf := congrArg (fun a : LinkageWall.WallVert C.q ↦ a.2.val) he
  change C.b+r.val = C.b+s.val at hr
  change z.val/2 = t.val/2 at hcol
  change z.val%2 = t.val%2 at hhalf
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

def pos (a : Nail C.w) : Fin (4*C.q) :=
  ⟨2*a.1.2.val+a.2.toNat, by have := C.fits; cases a.2 <;> simp <;> omega⟩

theorem pos_lt (a : Nail C.w) : (C.pos a).val < 4*C.w := by
  simp only [pos]
  cases a.2 <;> simp <;> omega

def cropBranch : Nail C.w ↪ LinkageWall.WallVert C.q where
  toFun a := C.node a.1.1 (C.pos a)
  inj' := by
    rintro ⟨⟨r,j⟩,s⟩ ⟨⟨r',j'⟩,s'⟩ he
    obtain ⟨rfl,h⟩ := C.node_inj he
    have hv := congrArg Fin.val h
    change 2*j.val+s.toNat = 2*j'.val+s'.toNat at hv
    have h' : j = j' := Fin.ext (by cases s <;> cases s' <;> simp_all <;> omega)
    subst j'
    cases s <;> cases s' <;> simp_all

theorem endpoints_eq (r : Fin C.w) (j : Col C.w) (c : Fin C.q × Col C.q)
    (hr : c.1.val = C.b+r.val) (hj : c.2.val = j.val) :
    C.cropBranch ((r,j),false) = LinkageWall.inNail c ∧ C.cropBranch ((r,j),true) = LinkageWall.outNail c := by
  have eq {z : Fin (4*C.q)} {t : Fin (LinkageWall.lastHalf c.1+1)}
      (hz : z.val/2 = j.val) (ht : z.val%2 = t.val) :
      C.node r z = ⟨c,t⟩ := by
    apply Sigma.ext (Prod.ext (Fin.ext hr.symm) (Fin.ext (hz.trans hj.symm)))
    exact (Fin.heq_ext_iff (by rw [show c.1 = C.row r from Fin.ext hr]; rfl)).mpr ht
  constructor
  · apply eq <;> simp [pos]
  · apply eq
    · simp [pos]; omega
    · have he : c.1 = C.row r := Fin.ext hr
      simp [pos,he,C.interior_row]

theorem node_next (r : Fin C.w) (z t : Fin (4*C.q))
    (ht : t.val = (z.val+1)%(4*C.q)) : (LinkageWall.CylindricalWall C.q).Adj (C.node r z) (C.node r t) := by
  have hq := C.fits
  have hz := z.isLt
  have step : t.val = z.val+1 ∨ (t.val = 0 ∧ z.val+1 = 4*C.q) := by
    by_cases h : z.val+1 < 4*C.q
    · exact Or.inl (ht.trans (Nat.mod_eq_of_lt h))
    · have e : z.val+1 = 4*C.q := by omega
      exact Or.inr ⟨by simp [ht,e],e⟩
  by_cases even : z.val%2=0
  · have next : t.val = z.val+1 := by omega
    exact Or.inl ⟨Prod.ext rfl (Fin.ext (by change z.val/2=t.val/2; omega)),
      by change z.val%2+1=t.val%2; omega⟩
  · have ht0 : t.val%2 = 0 := by omega
    refine Or.inr ⟨Or.inl ⟨rfl,?_⟩,?_,?_⟩
    · change t.val/2 = (z.val/2+1)%(2*C.q)
      rcases step with hs | ⟨ht,hz⟩
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show z.val/2+1=2*C.q by omega,Nat.mod_self,ht]
    · apply Sigma.ext (by rfl)
      apply heq_of_eq
      apply Fin.ext
      change z.val%2 = LinkageWall.lastHalf (C.row r)
      rw [C.interior_row]
      omega
    · apply Sigma.ext (by rfl)
      apply heq_of_eq
      exact Fin.ext ht0

def steps : Segment C.w → ℕ
  | .split .. | .spoke .. => 1
  | .ring _ j => if j.val+1 = 2*C.w then 4*C.q - (2*j.val+1) else 1

theorem steps_pos (s : Segment C.w) : 0 < C.steps s := by
  cases s with
  | split _ _ | spoke _ _ => exact Nat.zero_lt_one
  | ring r j => have := C.fits; simp only [steps]; split <;> omega

theorem nextCol_val {w : ℕ} (j : Col w) :
    (nextCol j).val = if j.val+1 = 2*w then 0 else j.val+1 := by
  have := j.neZero
  have h₂ : 1 < 2*w := by have := j.isLt; omega
  rw [nextCol,finRotate_apply,Fin.val_add]
  rw [show (1 : Fin (2*w)).val = 1 by simp [Nat.mod_eq_of_lt h₂]]
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The position of vertex k of a segment in the original wall. -/
def label (s : Segment C.w) (k : ℕ) : Fin C.w × Fin (4*C.q) :=
  match s with
  | .spoke r j =>
    let a := if k=0 then (Segment.spoke r j).ends.1 else (Segment.spoke r j).ends.2
    (a.1.1, C.pos a)
  | .split r j => (r,⟨(2*j.val+k) % (4*C.q),Nat.mod_lt _ (by have := C.fits; omega)⟩)
  | .ring r j => (r,⟨(2*j.val+1+k) % (4*C.q),Nat.mod_lt _ (by have := C.fits; omega)⟩)

def vertex (s : Segment C.w) (k : ℕ) := C.node (C.label s k).1 (C.label s k).2

theorem first (s : Segment C.w) : C.vertex s 0 = C.cropBranch s.ends.1 := by
  have := C.fits
  cases s with
  | split r j | ring r j =>
    apply congrArg (C.node r)
    apply Fin.ext
    simp [label,pos,Segment.ends,Nat.mod_eq_of_lt (show 2*j.val < 4*C.q by omega),
      Nat.mod_eq_of_lt (show 2*j.val+1 < 4*C.q by omega)]
  | spoke r j => simp [vertex,label,cropBranch]

theorem last (s : Segment C.w) : C.vertex s (C.steps s) = C.cropBranch s.ends.2 := by
  have := C.fits
  cases s with
  | split r j =>
    apply congrArg (C.node r)
    exact Fin.ext (by simp [label,steps,pos,Segment.ends,Nat.mod_eq_of_lt (show 2*j.val+1 < 4*C.q by omega)])
  | ring r j =>
    apply congrArg (C.node r)
    apply Fin.ext
    simp only [label,steps,pos,Segment.ends,Bool.toNat_false,add_zero,nextCol_val]
    split
    · simp [show 2*j.val+1+(4*C.q-(2*j.val+1)) = 4*C.q by omega]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  | spoke r j => simp [vertex,steps,label,cropBranch]

theorem inc (s : Segment C.w) {k : ℕ} (hk : k < C.steps s) :
    (LinkageWall.CylindricalWall C.q).Adj (C.vertex s k) (C.vertex s (k+1)) := by
  cases s with
  | split r j | ring r j =>
    apply C.node_next
    dsimp [label]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  | spoke r j =>
    have h : k = 0 := by change k < 1 at hk; omega
    subst k
    rw [C.first,show 0+1 = C.steps (.spoke r j) from rfl,C.last]
    let c (i : Fin C.w) : Fin C.q × Col C.q :=
      (C.row i,⟨j.val,by have := C.fits; omega⟩)
    have he (i : Fin C.w) := C.endpoints_eq i j (c i) rfl rfl
    cases hd : downward j <;> simp only [Segment.ends,hd,Bool.false_eq_true,ite_false,ite_true]
    · rw [(he _).2,(he _).1]
      exact Or.inr ⟨Or.inr ⟨rfl,Or.inr ⟨by change j.val%2=1; simp [downward] at hd; omega,
        by dsimp [LinkageWall.outNail,LinkageWall.inNail,c,row,nextRow]; omega⟩⟩,rfl,rfl⟩
    · rw [(he _).2,(he _).1]
      exact Or.inr ⟨Or.inr ⟨rfl,Or.inl ⟨by change j.val%2=0; simpa [downward] using hd,
        by dsimp [LinkageWall.outNail,LinkageWall.inNail,c,row,nextRow]; omega⟩⟩,rfl,rfl⟩

theorem steps_lt (s : Segment C.w) : C.steps s < 4*C.q := by
  have := C.fits
  have := C.hw
  cases s with
  | split _ _ | spoke _ _ => change 1 < 4*C.q; omega
  | ring r j => simp only [steps]; split <;> omega

private theorem shift_mod_inj (a n k l : ℕ) (hk : k < n) (hl : l < n)
    (he : (a+k)%n = (a+l)%n) : k = l := by
  have hmm := Nat.ModEq.add_left_cancel' a (show a+k ≡ a+l [MOD n] from he)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl] using hmm

theorem vertex_inj (s : Segment C.w) :
    Function.Injective (fun i : Fin (C.steps s + 1) ↦ C.vertex s i.val) := by
  intro i k he
  apply Fin.ext
  have hi := i.isLt
  have hk := k.isLt
  have hlt := C.steps_lt s
  cases s with
  | split r j | ring r j =>
    have hv := congrArg Fin.val (C.node_inj he).2
    exact shift_mod_inj _ _ _ _ (by omega) (by omega) hv
  | spoke r j =>
    have hs : C.steps (.spoke r j) = 1 := rfl
    have ne : C.vertex (.spoke r j) 0 ≠ C.vertex (.spoke r j) 1 := by
      rw [C.first,← hs,C.last]
      intro h
      have h' := C.cropBranch.injective h
      cases hd : downward j <;> simp [Segment.ends,hd] at h'
    change C.vertex _ i.val = C.vertex _ k.val at he
    by_contra! hh
    rcases (show (i.val=0 ∧ k.val=1) ∨ (i.val=1 ∧ k.val=0) by omega) with h | h
    · exact ne (by simpa only [h.1,h.2] using he)
    · exact ne (by simpa only [h.1,h.2] using he.symm)

private def edge (s : Segment C.w) (i : Fin (C.steps s)) : WallEdge C.q :=
  ⟨(C.vertex s i.val,C.vertex s (i.val+1)),C.inc s i.isLt⟩

private def path (T : LinkageWall.WallSubdivision D.digraph C.q) (s : Segment C.w) :
    ArcPath (subdivOfWall T).pattern :=
  indexedPath (fun i ↦ C.vertex s i.val) (C.edge s) (fun _ ↦ rfl) (fun _ ↦ rfl) (C.vertex_inj s)

private theorem interior_index (T : LinkageWall.WallSubdivision D.digraph C.q) (s : Segment C.w)
    {x : LinkageWall.WallVert C.q} (hx : x ∈ (C.path T s).toWalk.verts.tail.dropLast) :
    ∃ k : ℕ, 0 < k ∧ k < C.steps s ∧ x = C.vertex s k := by
  have hp : (C.path T s).arcs ≠ [] := by
    change List.ofFn (C.edge s) ≠ []
    simp [(C.steps_pos s).ne']
  obtain ⟨hv,hs,ht⟩ := (interior_mem_iff _ hp).mp hx
  have hverts : (C.path T s).toWalk.verts = List.ofFn (fun i : Fin (C.steps s+1) ↦ C.vertex s i.val) :=
    indexedPath_verts (D := (subdivOfWall T).pattern) _ (C.edge s) (fun _ ↦ rfl) (fun _ ↦ rfl) _
  rw [hverts] at hv
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
  refine ⟨i.val,?_,?_,hi.symm⟩
  · by_contra! h
    exact hs (by change x = C.vertex s 0; simpa [Nat.eq_zero_of_le_zero h] using hi.symm)
  · by_contra! h
    have eq : i.val = C.steps s := by omega
    exact ht (by change x = C.vertex s (C.steps s); simpa [eq] using hi.symm)

/-- Only the final clockwise gap has interior pattern vertices. All of them
lie beyond the retained columns on its own row. -/
theorem long_gap (s : Segment C.w) (k : ℕ) (hk : 0 < k) (hk' : k < C.steps s) :
    ∃ (r : Fin C.w) (j : Col C.w), s = .ring r j ∧ j.val+1 = 2*C.w ∧
      (C.label s k).1 = r ∧ 4*C.w ≤ (C.label s k).2.val := by
  cases s with
  | split _ _ | spoke _ _ => change k < 1 at hk'; omega
  | ring r j =>
    simp only [steps] at hk'
    split at hk'
    · rename_i hj
      exact ⟨r,j,rfl,hj,rfl,by
        change 4*C.w ≤ (2*j.val+1+k)%(4*C.q)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega⟩
    · omega

private def model (T : LinkageWall.WallSubdivision D.digraph C.q) : InteriorWall (subdivOfWall T).pattern C.w where
  nail := C.cropBranch
  path := C.path T
  ends s := ⟨C.first s,C.last s⟩
  positive s := by change List.ofFn (C.edge s) ≠ []; simp [(C.steps_pos s).ne']
  avoidsNails s a hx := by
    obtain ⟨k,hk,hk',he⟩ := C.interior_index T s hx
    have hpos := congrArg Fin.val (C.node_inj he).2
    obtain ⟨_,_,_,_,_,hbound⟩ := C.long_gap s k hk hk'
    have := C.pos_lt a
    omega
  interiors := by
    intro s t hne x hx hy
    obtain ⟨k,hk,hk',he⟩ := C.interior_index T s hx
    obtain ⟨l,hl,hl',he'⟩ := C.interior_index T t hy
    have hr := (C.node_inj (he.symm.trans he')).1
    obtain ⟨r,j,rfl,hj,hrj,_⟩ := C.long_gap s k hk hk'
    obtain ⟨s,i,rfl,hi,hri,_⟩ := C.long_gap t l hl hl'
    have heq : r = s := hrj.symm.trans (hr.trans hri)
    have heq' : j = i := Fin.ext (by omega)
    exact hne (by rw [heq,heq'])

private theorem in_row (r : Fin C.w) : inRows C.b C.w (C.row r).val := by
  dsimp [inRows,row]
  omega

private theorem locate (r : Fin C.w) (a : LinkageWall.WallVert C.q) (hr : a.1.1 = C.row r) :
    ∃ z, C.node r z = a := by
  have ht := a.2.isLt
  have hhalf : LinkageWall.lastHalf a.1.1 = 1 := (congrArg LinkageWall.lastHalf hr).trans (C.interior_row r)
  have ht' : a.2.val < 2 := ht.trans_le (by omega)
  have hcol := a.1.2.isLt
  let z : Fin (4*C.q) := ⟨2*a.1.2.val+a.2.val,by omega⟩
  refine ⟨z, Sigma.ext (Prod.ext hr.symm (Fin.ext (by change (2*a.1.2.val+a.2.val)/2 = _; omega))) ?_⟩
  apply (Fin.heq_ext_iff (by change LinkageWall.lastHalf (C.row r)+1 = _; rw [hr])).mpr
  change (2*a.1.2.val+a.2.val)%2 = _
  omega

private theorem horiz_next {r : Fin C.w} {z t : Fin (4*C.q)}
    (h : (LinkageWall.CylindricalWall C.q).Adj (C.node r z) (C.node r t)) :
    t.val = (z.val+1)%(4*C.q) := by
  rcases h with ⟨hc,hh⟩ | ⟨hg,hout,hin⟩
  · have he := congrArg (fun a : Fin C.q × Col C.q ↦ a.2.val) hc
    change z.val/2=t.val/2 at he
    change z.val%2+1=t.val%2 at hh
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have h₁ := congrArg (fun a : LinkageWall.WallVert C.q ↦ a.2.val) hout
    have h₂ := congrArg (fun a : LinkageWall.WallVert C.q ↦ a.2.val) hin
    change z.val%2 = LinkageWall.lastHalf (C.row r) at h₁
    change t.val%2 = 0 at h₂
    rw [C.interior_row] at h₁
    rcases hg with ⟨_,hj⟩ | ⟨_,⟨_,hbad⟩ | ⟨_,hbad⟩⟩
    · change t.val/2 = (z.val/2+1)%(2*C.q) at hj
      by_cases he : z.val+1 = 4*C.q
      · rw [he,Nat.mod_self]
        rw [show z.val/2+1 = 2*C.q by omega,Nat.mod_self] at hj
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hj
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    all_goals change (C.row r).val+1=(C.row r).val at hbad; omega

private theorem horiz_slot (r : Fin C.w) (z : Fin (4*C.q)) :
    ∃ j : Col C.w, ∃ s : Segment C.w, (s = .split r j ∨ s = .ring r j) ∧
      ∃ i : Fin (C.steps s), C.vertex s i.val = C.node r z := by
  by_cases kept : z.val < 4*C.w
  · let j : Col C.w := ⟨z.val/2,by omega⟩
    by_cases he : z.val%2 = 0
    · refine ⟨j,.split r j,Or.inl rfl,⟨0,C.steps_pos _⟩,congrArg (C.node r) (Fin.ext ?_)⟩
      change (2*(z.val/2)+0)%(4*C.q)=z.val
      rw [show 2*(z.val/2)+0=z.val by omega,Nat.mod_eq_of_lt z.isLt]
    · refine ⟨j,.ring r j,Or.inr rfl,⟨0,C.steps_pos _⟩,congrArg (C.node r) (Fin.ext ?_)⟩
      change (2*(z.val/2)+1+0)%(4*C.q)=z.val
      rw [show 2*(z.val/2)+1+0=z.val by omega,Nat.mod_eq_of_lt z.isLt]
  · have hw := C.hw
    let j : Col C.w := ⟨2*C.w-1,by omega⟩
    have hj : j.val+1 = 2*C.w := by dsimp [j]; omega
    let k := z.val-(2*j.val+1)
    have he : 2*j.val+1+k=z.val := by dsimp [k]; omega
    refine ⟨j,.ring r j,Or.inr rfl,⟨k,?_⟩,congrArg (C.node r) (Fin.ext ?_)⟩
    · simp only [steps,ite_eq_left hj]
      omega
    · change (2*j.val+1+k)%(4*C.q)=z.val
      rw [he,Nat.mod_eq_of_lt z.isLt]

private theorem row_edges (r : Fin C.w) (e : WallEdge C.q) :
    (∃ j : Col C.w, ∃ s : Segment C.w, (s = .split r j ∨ s = .ring r j) ∧
      ∃ i : Fin (C.steps s), C.edge s i = e) ↔
    e.val.1.1.1 = C.row r ∧ e.val.2.1.1 = C.row r := by
  constructor
  · rintro ⟨j,s,rfl | rfl,i,rfl⟩ <;> exact ⟨rfl,rfl⟩
  · rintro ⟨hrow,hrow'⟩
    obtain ⟨z,hz⟩ := C.locate r e.val.1 hrow
    obtain ⟨t,ht⟩ := C.locate r e.val.2 hrow'
    have hstep := C.horiz_next (z := z) (t := t) (r := r) (by rw [hz,ht]; exact e.property)
    obtain ⟨j,s,hs,i,hi⟩ := C.horiz_slot r z
    refine ⟨j,s,hs,i,Subtype.ext (Prod.ext (hi.trans hz) ?_)⟩
    have h : (C.label s (i.val+1)).1 = r := by rcases hs with rfl | rfl <;> rfl
    have edge := C.inc s i.isLt
    rw [hi] at edge
    change C.vertex s (i.val+1) = _
    unfold vertex at edge ⊢
    rw [h] at edge
    have ht' := C.horiz_next edge
    change C.node _ _ = _
    rw [h,←ht]
    exact congrArg (C.node r) (Fin.ext (ht'.trans hstep.symm))

private theorem spoke_slot (e : WallEdge C.q) (hr : inRows C.b C.w e.val.1.1.1.val)
    (ht : inRows C.b C.w e.val.2.1.1.val) (hne : e.val.1.1.1 ≠ e.val.2.1.1)
    (keep : e.val.1.1.2.val < 2*C.w) :
    ∃ (r : RowGap C.w) (j : Col C.w) (i : Fin (C.steps (.spoke r j))), C.edge (.spoke r j) i = e := by
  rcases e with ⟨⟨a,b⟩,hadj⟩
  change a.1.1 ≠ b.1.1 at hne
  let j : Col C.w := ⟨a.1.2.val,keep⟩
  have ea {x y : LinkageWall.WallVert C.q} (he : x.1.1.val+1 = y.1.1.val)
      (hx : inRows C.b C.w x.1.1.val) (hy : inRows C.b C.w y.1.1.val) :
      ∃ r : RowGap C.w, x.1.1.val = C.b+r.val.val ∧ y.1.1.val = C.b+(nextRow r).val := by
    obtain ⟨h₁,h₂⟩ := hx
    obtain ⟨h₃,h₄⟩ := hy
    exact ⟨⟨⟨x.1.1.val-C.b,by omega⟩,by change x.1.1.val-C.b+1<C.w; omega⟩,
      by dsimp; omega,by dsimp [nextRow]; omega⟩
  rcases hadj with ⟨h,_⟩ | ⟨h,hs,ht'⟩
  · exact (hne (congrArg Prod.fst h)).elim
  rcases h with ⟨h,_⟩ | ⟨hcol,hdir⟩
  · exact (hne h).elim
  have hbj : b.1.2.val=j.val := congrArg Fin.val hcol.symm
  rcases hdir with ⟨hd,he⟩ | ⟨hd,he⟩
  · obtain ⟨r,ha,hb⟩ := ea he hr ht
    let s := Segment.spoke r j
    refine ⟨r,j,⟨0,C.steps_pos _⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change C.vertex s 0 = a
      rw [C.first]
      have hdown : downward j = true := by simp [downward,j,hd]
      simpa only [s,Segment.ends,hdown,ite_true] using ((C.endpoints_eq r.val j a.1 ha rfl).2.trans hs.symm)
    · change C.vertex s (C.steps s) = b
      rw [C.last]
      have hdown : downward j = true := by simp [downward,j,hd]
      simpa only [s,Segment.ends,hdown,ite_true] using ((C.endpoints_eq (nextRow r) j b.1 hb hbj).1.trans ht'.symm)
  · obtain ⟨r,hb,ha⟩ := ea he ht hr
    let s := Segment.spoke r j
    refine ⟨r,j,⟨0,C.steps_pos _⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change C.vertex s 0 = a
      rw [C.first]
      have hup : downward j = false := by simp [downward,j,hd]
      simpa only [s,Segment.ends,hup,Bool.false_eq_true,ite_false] using
        ((C.endpoints_eq (nextRow r) j a.1 ha rfl).2.trans hs.symm)
    · change C.vertex s (C.steps s) = b
      rw [C.last]
      have hup : downward j = false := by simp [downward,j,hd]
      simpa only [s,Segment.ends,hup,Bool.false_eq_true,ite_false] using
        ((C.endpoints_eq r.val j b.1 hb hbj).1.trans ht'.symm)

private theorem selected_edges (e : WallEdge C.q) :
    (∃ s : Segment C.w, ∃ i : Fin (C.steps s), C.edge s i = e) ↔
      inRows C.b C.w e.val.1.1.1.val ∧ inRows C.b C.w e.val.2.1.1.val ∧
        (e.val.1.1.1 = e.val.2.1.1 ∨ e.val.1.1.2.val < 2*C.w) := by
  constructor
  · rintro ⟨s,i,rfl⟩
    cases s with
    | split r j | ring r j => exact ⟨C.in_row r,C.in_row r,Or.inl rfl⟩
    | spoke r j =>
      have he : i.val=0 := by have := i.isLt; change i.val<1 at this; omega
      obtain hd | hd := Bool.eq_false_or_eq_true (downward j)
      all_goals
        simp only [edge,vertex,label,he,ite_true,zero_add,Nat.reduceEqDiff,ite_false,Segment.ends,hd,
          Bool.false_eq_true]
        refine ⟨C.in_row _,C.in_row _,Or.inr ?_⟩
        change (2*j.val+1)/2 < 2*C.w
        omega
  · rintro ⟨hr,ht,he⟩
    by_cases h : e.val.1.1.1 = e.val.2.1.1
    · let r : Fin C.w := ⟨e.val.1.1.1.val-C.b,by obtain ⟨_,_⟩ := hr; omega⟩
      have hw : e.val.1.1.1 = C.row r := Fin.ext (by dsimp [r,row]; obtain ⟨_,_⟩ := hr; omega)
      obtain ⟨j,s,_,i,hs⟩ := (C.row_edges r e).mpr ⟨hw,h.symm.trans hw⟩
      exact ⟨s,i,hs⟩
    · obtain ⟨r,j,i,hi⟩ := C.spoke_slot e hr ht h (he.resolve_left h)
      exact ⟨.spoke r j,i,hi⟩

end CropWindow

theorem quotient_card_gt_one [Fintype G] {K : AddSubgroup G} (hK : K ≠ ⊤) :
    1 < Fintype.card (G ⧸ K) := by
  obtain ⟨g,hg⟩ : ∃ g, g ∉ K := by
    by_contra! h
    exact hK (eq_top_iff.mpr fun g _ ↦ h g)
  have : Nontrivial (G ⧸ K) := ⟨⟨_,0,(QuotientAddGroup.eq_zero_iff g).not.mpr hg⟩⟩
  exact Fintype.one_lt_card

omit [AddCommGroup G] in
theorem band_subset_wall [Fintype E] (W : InteriorWall D w) (b n : ℕ) : bandArcs W b n ⊆ wallArcs W := by
  intro e he
  obtain ⟨s,_,hs⟩ := (mem_bandArcs W).mp he
  exact (mem_wallArcs W).mpr ⟨s,hs⟩

theorem band_gain_mem [Fintype E] (W : InteriorWall D w) {K : AddSubgroup G}
    (hk : ∀ e ∈ wallArcs W, D.gain e ∈ K) {b n : ℕ} (P : Walk (onArcs D (bandArcs W b n))) :
    P.gain ∈ K := by
  apply list_sum_mem
  intro g hg
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hg
  exact hk e.val (band_subset_wall W _ _ e.property)

theorem block_upper_bound [Fintype E] (W : InteriorWall D w) (K : AddSubgroup G)
    (hk : ∀ e ∈ wallArcs W, D.gain e ∈ K) (b n : ℕ) (J I : Finset V) :
    AddSubgroup.closure (totalDifferences (linkageTotals (onArcs D (bandArcs W b n)) J I)) ≤ K := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g,⟨L,_,_,rfl⟩,g',⟨L',_,_,rfl⟩,rfl⟩
  exact K.sub_mem (K.sum_mem fun i _ ↦ band_gain_mem W hk (L.path i).toWalk)
    (K.sum_mem fun i _ ↦ band_gain_mem W hk (L'.path i).toWalk)

theorem bandReturns_bot [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w)
    (hp : (⊥ : AddSubgroup G) ≠ ⊤) (h : ℕ)
    (hk : ∀ e ∈ wallArcs W, D.gain e ∈ (⊥ : AddSubgroup G)) :
    BandReturns W ⊥ h := by
  classical
  let l := Fintype.card (G ⧸ (⊥ : AddSubgroup G))-1
  have hn : 0 < l := by have := quotient_card_gt_one hp; dsimp [l]; omega
  have he : returnHeight (⊥ : AddSubgroup G) h = l := by simp [returnHeight,l]
  unfold BandReturns
  dsimp only
  rw [he]
  intro b hb I hI J hJ hc hle g hg
  obtain ⟨L,hs,ht⟩ := zoneRouting W b l hn hb J hJ I hI hc.symm (hc ▸ hle)
  obtain ⟨U,h₁,h₂⟩ : ∃ U : ArcLinkage (onArcs D (bandArcs W b l)) I.card, U.starts=J ∧ U.ends=I :=
    hc ▸ ⟨L,hs,ht⟩
  refine ⟨⟨U,⟨[],.nil⟩,by simp⟩,h₁,h₂,?_⟩
  have hgain (i : Fin I.card) : (U.path i).toWalk.gain=0 := band_gain_mem W hk _
  simpa [PathCycleFamily.totalGain,CyclePacking.totalGain,hgain] using (show g=0 from hg).symm

/-- Changing only gains preserves the indexed wall. -/
def reweight {G' : Type*} (D : GainMultidigraph V E G) (γ : E → G') : GainMultidigraph V E G' :=
  ⟨⟨D.tail,D.head⟩,γ⟩

def reweightWalk {G' : Type*} (γ : E → G') (P : Walk D) : Walk (reweight D γ) :=
  ⟨P.start,P.finish,P.arcs,by
    have h := follows_map (D := D) (D' := reweight D γ) id id (fun _ ↦ rfl) (fun _ ↦ rfl) P.follows
    simpa using h⟩

def reweightWall {G' : Type*} (γ : E → G') (W : InteriorWall D w) : InteriorWall (reweight D γ) w :=
  ⟨W.nail,fun s ↦ ⟨reweightWalk γ (W.path s).toWalk,(W.path s).simple⟩,W.ends,W.positive,
    W.avoidsNails,W.interiors⟩

private theorem prefix_on_circle {T : Type*} [AddCommGroup T] (f : Col w → T)
    (h : ∑ j, f j = 0) : ∃ π : Col w → T, ∀ j, π (nextCol j) = π j + f j := by
  classical
  let g (k : ℕ) := if hk : k<2*w then f ⟨k,hk⟩ else 0
  let p (k : ℕ) := ∑ i ∈ Finset.range k, g i
  have hp : p (2*w) = 0 := by
    simpa [p,← Fin.sum_univ_eq_sum_range,g] using h
  have step (j : Col w) : p (j.val+1) = p j.val + f j := by
    simp [p,Finset.sum_range_succ,g,j.isLt]
  refine ⟨fun j ↦ p j.val,fun j ↦ ?_⟩
  change p (nextCol j).val = p j.val + f j
  rw [CropWindow.nextCol_val,←step]
  split
  · rename_i he
    rw [he,hp]
    simp [p]
  · rfl

/-- In the quotient by the linkage differences, adjacent gap comparisons
make the gap label constant down its column. A two-ring turn forces the
sum around the ring to vanish. A column prefix then kills all core arcs. -/
theorem core_generation_le [Fintype V] [Fintype E] (W : InteriorWall D w) (U : AddSubgroup G)
    (c h : ℕ) (hpos : 0<h) (hfit : c+h ≤ w) (φ : V → G) (hφ : SpokePrefixes W c h φ)
    (C : Finset (Col w)) (r₀ r₁ : Fin w) (h₀ : inRows c h r₀.val) (h₁ : inRows c h r₁.val)
    (hface : ∀ t : RowGap w, inRows c h t.val.val → inRows c h (nextRow t).val →
      ∀ j, segmentGain W φ (.ring t.val j) - segmentGain W φ (.ring (nextRow t) j) ∈ U)
    (hturn : turnGain W φ C r₀ r₁ ∈ U) :
    (∀ r : Fin w, inRows c h r.val → (∑ j, segmentGain W φ (.ring r j)) ∈ U) ∧
    cycleGroup (onArcs D (bandArcs W c h)) ≤ U := by
  classical
  let μ := QuotientAddGroup.mk' U
  let base : Fin w := ⟨c,by omega⟩
  let g (j : Col w) := μ (segmentGain W φ (.ring base j))
  have equal (r : Fin w) (hr : inRows c h r.val) (j : Col w) :
      g j = μ (segmentGain W φ (.ring r j)) := by
    apply rows_chain (fun a b ↦ μ (segmentGain W φ (.ring a j)) = μ (segmentGain W φ (.ring b j)))
      base r hr.1 rfl (fun _ _ _ ↦ Eq.trans)
    intro t ht hu
    have hmem := hface t (by obtain ⟨_,_⟩ := hr; change c ≤ t.val.val at ht
                             change t.val.val+1 ≤ r.val at hu; exact ⟨ht,by omega⟩)
      (by obtain ⟨_,_⟩ := hr; change c ≤ t.val.val at ht
          change t.val.val+1 ≤ r.val at hu; exact ⟨by change c ≤ t.val.val+1; omega,by exact hu.trans_lt ‹_›⟩) j
    apply sub_eq_zero.mp
    rw [←map_sub μ]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have allzero : ∑ j, g j = 0 := calc
    _ = μ (turnGain W φ C r₀ r₁) := by
      rw [turnGain,map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split
      · exact equal r₀ h₀ j
      · exact equal r₁ h₁ j
    _ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hturn
  refine ⟨fun r hr ↦ (QuotientAddGroup.eq_zero_iff _).mp ?_,?_⟩
  · change μ _ = 0
    simpa only [map_sum,←equal r hr] using allzero
  obtain ⟨p,hp⟩ := prefix_on_circle g allzero
  let γ (e : E) := μ ((switched D φ).gain e)
  let Uwall := reweightWall γ W
  have gain (s : Segment w) : (Uwall.path s).toWalk.gain = μ (segmentGain W φ s) := by
    change ((W.path s).arcs.map (fun e ↦ μ ((switched D φ).gain e))).sum = μ _
    simp [segmentGain,map_list_sum,List.map_map,Function.comp_def]
  obtain ⟨ξ,_,hξ⟩ := extend_nail_potential Uwall (fun a ↦ p a.1.2)
  have zero {e : E} (he : e ∈ bandArcs W c h) : (switched (reweight D γ) ξ).gain e = 0 := by
    obtain ⟨s,hband,hs⟩ := (mem_bandArcs W).mp he
    apply hξ s _ e hs
    rw [gain]
    by_cases hcol : s.ends.1.1.2 = s.ends.2.1.2
    · have hz : segmentGain W φ s = 0 := by
        apply List.sum_eq_zero
        intro g hg
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
        exact hφ.2 s hband hcol _ ha
      rw [hcol,hz,map_zero,add_zero]
    · cases s with
      | split r j => contradiction
      | spoke t j => cases hd : downward j <;> simp [Segment.ends,hd] at hcol
      | ring r j => exact (hp j).trans (congrArg (p j + ·) (equal r hband j))
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨cy,rfl⟩
  let P := forgetWalk cy.toWalk
  let Q := reweightWalk γ P
  have hz : (Q.arcs.map (switched (reweight D γ) ξ).gain).sum = 0 := by
    apply List.sum_eq_zero
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact zero a.property
  have hq : Q.gain=0 := by
    rw [switched_sum_follows ξ Q.follows] at hz
    change Q.gain + ξ cy.start - ξ cy.finish = 0 at hz
    simpa [cy.closed] using hz
  have hP : (P.arcs.map (switched D φ).gain).sum = P.gain := by
    rw [switched_sum_follows φ P.follows]
    change _ + φ cy.start - φ cy.finish = _
    simp [cy.closed,Walk.gain]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change μ cy.toWalk.gain = 0
  rw [← forgetWalk_gain, ←hP]
  change (P.arcs.map (fun e ↦ μ ((switched D φ).gain e))).sum = 0 at hq
  simpa only [map_list_sum,List.map_map,Function.comp_def] using hq

/-- Change arc identities and gains while keeping each vertex fixed. -/
structure ArcRelabel (D : GainMultidigraph V E G) {E' G' : Type*}
    (R : GainMultidigraph V E' G') where
  arc : E → E'
  src : ∀ e, R.tail (arc e) = D.tail e
  dst : ∀ e, R.head (arc e) = D.head e

namespace ArcRelabel
variable {E' G' : Type*} {R : GainMultidigraph V E' G'} (f : ArcRelabel D R)

def walk (P : Walk D) : Walk R :=
  ⟨P.start,P.finish,P.arcs.map f.arc,follows_map id f.arc f.src f.dst P.follows⟩

theorem verts (P : Walk D) : (f.walk P).verts = P.verts := by
  simp [walk,Walk.verts,List.map_map,Function.comp_def,f.dst]

def path (P : ArcPath D) : ArcPath R := ⟨f.walk P.toWalk,f.verts _ ▸ P.simple⟩

def linkage {k} (L : ArcLinkage D k) : ArcLinkage R k := ⟨fun i ↦ f.path (L.path i),by
  intro i j hij
  simpa only [path,verts] using L.disjoint hij⟩

def cycle (C : SimpleCycle D) : SimpleCycle R := ⟨f.walk C.toWalk,C.closed,by
  simpa [walk] using C.nonempty,by
  simpa [walk,List.map_map,Function.comp_def,f.src] using C.nodupVerts⟩

theorem cycle_verts (C : SimpleCycle D) : (f.cycle C).verts=C.verts := by
  simp [cycle,walk,SimpleCycle.verts,List.map_map,Function.comp_def,f.src]

def family {k} (F : PathCycleFamily D k) : PathCycleFamily R k where
  linkage := f.linkage F.linkage
  packing := ⟨F.packing.cycles.map f.cycle,by simpa [cycle_verts,List.pairwise_map] using F.packing.disjoint⟩
  disjoint := by
    intro i C h
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp h
    simpa only [linkage,path,verts,cycle_verts] using F.disjoint i C hC

theorem walk_gain [AddCommGroup G'] (μ : G →+ G') (hm : ∀ e, R.gain (f.arc e) = μ (D.gain e))
    (P : Walk D) : (f.walk P).gain = μ P.gain := by
  simp [walk,Walk.gain,List.map_map,Function.comp_def,hm,map_list_sum]

theorem family_gain [AddCommGroup G'] (μ : G →+ G') (hm : ∀ e, R.gain (f.arc e) = μ (D.gain e))
    {k} (F : PathCycleFamily D k) : (f.family F).totalGain = μ F.totalGain := by
  simp [PathCycleFamily.totalGain,CyclePacking.totalGain,family,linkage,path,cycle,SimpleCycle.gain,
    List.map_map,Function.comp_def,walk_gain f μ hm,map_list_sum]

end ArcRelabel

/-- A set of arcs with no fork at any tail or head. -/
structure Wiring (D : GainMultidigraph V E G) where
  arcs : Finset E
  outgoing : Set.InjOn D.tail arcs
  incoming : Set.InjOn D.head arcs

namespace Wiring
variable (T : Wiring D)
def tails := T.arcs.image D.tail
def heads := T.arcs.image D.head
def sources := T.tails \ T.heads
def sinks := T.heads \ T.tails
def gain := ∑ e ∈ T.arcs, D.gain e

/-- Exact decomposition. The auxiliary integer gain counts sources visited
by a path at its first vertex. Its sum over the selected arcs is the number
of all sources, so the decomposition saturates every terminal. -/
theorem decompose [Fintype V] :
    ∃ F : PathCycleFamily (onArcs D T.arcs) T.sources.card,
      F.linkage.starts = T.sources ∧ F.linkage.ends = T.sinks ∧ F.totalGain = T.gain := by
  classical
  let R := onArcs D T.arcs
  let p (v : V) : ℤ := if v ∈ T.sources then 1 else 0
  let D' := reweight R (fun e ↦ (R.gain e, p (R.tail e)-p (R.head e)))
  have hs : Function.Injective D'.tail := fun a b hab ↦ Subtype.ext (T.outgoing a.property b.property hab)
  have ht : Function.Injective D'.head := fun a b hab ↦ Subtype.ext (T.incoming a.property b.property hab)
  have src : Finset.univ.image D'.tail = T.tails := by ext; simp [D',R,reweight,onArcs,tails]
  have dst : Finset.univ.image D'.head = T.heads := by ext; simp [D',R,reweight,onArcs,heads]
  obtain ⟨k,_,F,h₁,h₂,hg⟩ := family_of_selected_arcs (D := D') Finset.univ hs.injOn ht.injOn
  rw [src,dst] at h₁ h₂
  change F.linkage.starts ⊆ T.sources at h₁
  change F.linkage.ends ⊆ T.sinks at h₂
  have flux (P : Walk D') : P.gain.2 = p P.start - p P.finish := by
    have aux {u v : V} {xs : List T.arcs} (hw : Follows D' u xs v) :
        (xs.map (fun e ↦ p (R.tail e) - p (R.head e))).sum = p u - p v := by
      induction xs generalizing u with
      | nil => change u=v at hw; simp [hw]
      | cons e es ih =>
        have h : R.tail e=u := hw.1
        simp only [List.map_cons,List.sum_cons,ih hw.2,h]
        change _ - p (R.head e) + (p (R.head e) - _) = _
        abel
    change (AddMonoidHom.snd G ℤ) (P.arcs.map D'.gain).sum = _
    rw [map_list_sum,List.map_map]
    exact aux P.follows
  have fluxPath (i : Fin k) : ((F.linkage.path i).toWalk.gain).2 = 1 := by
    have ha := h₁ (Finset.mem_image_of_mem (fun i ↦ (F.linkage.path i).start) (Finset.mem_univ i))
    have hb := h₂ (Finset.mem_image_of_mem (fun i ↦ (F.linkage.path i).finish) (Finset.mem_univ i))
    have hc : (F.linkage.path i).finish ∉ T.sources := fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hb).1
    rw [flux]
    simp [p,ha,hc]
  have fluxCycle (C : SimpleCycle D') : C.gain.2 = 0 := by
    rw [SimpleCycle.gain,flux,C.closed,sub_self]
  have fstFlux : F.totalGain.2 = (k : ℤ) := by
    change (AddMonoidHom.snd G ℤ) F.totalGain = _
    simp only [PathCycleFamily.totalGain,CyclePacking.totalGain,map_add,map_sum,map_list_sum,List.map_map]
    simp [Function.comp_def,fluxPath,fluxCycle]
  have allFlux : (∑ e : T.arcs, D'.gain e).2 = (T.sources.card : ℤ) := by
    change (AddMonoidHom.snd G ℤ) _ = _
    rw [map_sum]
    change ∑ e : T.arcs, (p (D'.tail e) - p (D'.head e)) = _
    rw [Finset.sum_sub_distrib,← Finset.sum_image hs.injOn,← Finset.sum_image ht.injOn,src,dst]
    have hhx (x : V) (hx : x ∈ T.heads) : x ∉ T.sources := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
    have hh : ∑ x ∈ T.heads, p x = 0 := Finset.sum_eq_zero fun x hx ↦ by simp [p,hhx x hx]
    rw [hh,sub_zero]
    simp [p,Finset.inter_eq_right.mpr
      (show T.sources ⊆ T.tails from Finset.sdiff_subset)]
  have hc : k=T.sources.card := by exact_mod_cast fstFlux.symm.trans ((congrArg Prod.snd hg).trans allFlux)
  have hcard : T.sources.card = T.sinks.card := by
    have ha := Finset.card_image_of_injective Finset.univ hs
    have hb := Finset.card_image_of_injective Finset.univ ht
    rw [src] at ha
    rw [dst] at hb
    simp only [sources,sinks,Finset.card_sdiff,Finset.inter_comm T.heads T.tails,ha,hb]
  let f : ArcRelabel D' R := ⟨id,fun _ ↦ rfl,fun _ ↦ rfl⟩
  subst k
  refine ⟨f.family F,Finset.eq_of_subset_of_card_le h₁ (by rw [ArcLinkage.starts_card]),
    Finset.eq_of_subset_of_card_le h₂ (by rw [ArcLinkage.ends_card,hcard]),?_⟩
  rw [f.family_gain (AddMonoidHom.fst G ℤ) (fun _ ↦ rfl),hg,map_sum]
  change ∑ e : T.arcs, D.gain e.val = ∑ e ∈ T.arcs, D.gain e
  exact Finset.sum_coe_sort T.arcs D.gain

def nodes := T.tails ∪ T.heads

def Ranked : Prop := ∃ f : V → ℕ, ∀ e ∈ T.arcs, f (D.tail e) < f (D.head e)

theorem noCycle_of_ranked (h : T.Ranked) (C : SimpleCycle (onArcs D T.arcs)) : False := by
  obtain ⟨f,hf⟩ := h
  have step {u v : V} {xs : List T.arcs} (h : Follows (onArcs D T.arcs) u xs v) :
      f u ≤ f v ∧ (xs ≠ [] → f u < f v) := by
    induction xs generalizing u with
    | nil => exact ⟨(congrArg f h).le,fun hn ↦ (hn rfl).elim⟩
    | cons e es ih =>
      have ha : D.tail e.val = u := h.1
      have hb := (hf e.val e.property).trans_le (ih h.2).1
      exact ha ▸ ⟨hb.le,fun _ ↦ hb⟩
  exact lt_irrefl _ (C.closed ▸ (step C.follows).2 C.nonempty)

theorem familyIn [Fintype V] {B : Finset E} (hsub : T.arcs ⊆ B) :
    ∃ F : PathCycleFamily (onArcs D B) T.sources.card, F.linkage.starts=T.sources ∧
      F.linkage.ends=T.sinks ∧ F.totalGain=T.gain ∧ (T.Ranked → F.packing.cycles=[]) := by
  obtain ⟨F,hs,ht,hg⟩ := T.decompose
  let f : ArcRelabel (onArcs D T.arcs) (onArcs D B) := ⟨fun e ↦ ⟨e.val,hsub e.property⟩,
    fun _ ↦ rfl,fun _ ↦ rfl⟩
  refine ⟨f.family F,hs,ht,?_,?_⟩
  · simpa using (f.family_gain (AddMonoidHom.id G) (fun _ ↦ rfl) F).trans (congrArg id hg)
  · intro hr
    have hn : F.packing.cycles = [] := List.eq_nil_iff_forall_not_mem.mpr
      fun C _ ↦ T.noCycle_of_ranked hr C
    simp [ArcRelabel.family,hn]

theorem linkageIn [Fintype V] {B : Finset E} (hsub : T.arcs ⊆ B) (hr : T.Ranked) :
    T.gain ∈ linkageTotals (onArcs D B) T.sources T.sinks := by
  obtain ⟨F,hs,ht,hg,hz⟩ := T.familyIn hsub
  exact ⟨F.linkage,hs,ht,by simpa [PathCycleFamily.totalGain,CyclePacking.totalGain,hz hr] using hg⟩

def map {E' G' : Type*} {R : GainMultidigraph V E' G'} (f : ArcRelabel D R) : Wiring R where
  arcs := T.arcs.image f.arc
  outgoing := by
    intro a ha b hb he
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hb
    exact congrArg f.arc (T.outgoing ha' hb' ((f.src _).symm.trans (he.trans (f.src _))))
  incoming := by
    intro a ha b hb he
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hb
    exact congrArg f.arc (T.incoming ha' hb' ((f.dst _).symm.trans (he.trans (f.dst _))))

variable {E' G' : Type*} {R : GainMultidigraph V E' G'}
theorem map_tails (f : ArcRelabel D R) : (T.map f).tails=T.tails := by
  simp [tails,map,Finset.image_image,Function.comp_def,f.src]

theorem map_heads (f : ArcRelabel D R) : (T.map f).heads=T.heads := by
  simp [heads,map,Finset.image_image,Function.comp_def,f.dst]

theorem map_gain [AddCommGroup G'] (f : ArcRelabel D R) (μ : G →+ G')
    (hm : ∀ e, R.gain (f.arc e)=μ (D.gain e)) : (T.map f).gain = μ T.gain := by
  have inj : Set.InjOn f.arc T.arcs := fun a ha b hb hab ↦
    T.outgoing ha hb ((f.src a).symm.trans ((congrArg R.tail hab).trans (f.src b)))
  simp [gain,map,Finset.sum_image inj,hm,map_sum]

theorem map_ranked (f : ArcRelabel D R) (h : T.Ranked) : (T.map f).Ranked := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  simpa [f.src,f.dst] using hp a ha

/-- Two pieces can meet only where a sink of the first is a source of the second. -/
def Before (U : Wiring D) : Prop :=
  ∀ v ∈ T.nodes, v ∈ U.nodes → v ∈ T.sinks ∧ v ∈ U.sources

theorem tail_node {v} (hv : v ∈ T.tails) : v ∈ T.nodes := Finset.mem_union_left _ hv
theorem head_node {v} (hv : v ∈ T.heads) : v ∈ T.nodes := Finset.mem_union_right _ hv

def append (U : Wiring D) (h : T.Before U) : Wiring D where
  arcs := T.arcs ∪ U.arcs
  outgoing := by
    have apart (a b) (ha : a ∈ T.arcs) (hb : b ∈ U.arcs) : D.tail a ≠ D.tail b := by
      intro he
      have h₁ : D.tail a ∈ T.tails := Finset.mem_image_of_mem _ ha
      have h₂ : D.tail a ∈ U.tails := he ▸ Finset.mem_image_of_mem _ hb
      exact (Finset.mem_sdiff.mp (h _ (T.tail_node h₁) (U.tail_node h₂)).1).2 h₁
    intro a ha b hb he
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    exacts [T.outgoing ha hb he,(apart _ _ ha hb he).elim,(apart _ _ hb ha he.symm).elim,U.outgoing ha hb he]
  incoming := by
    have apart (a b) (ha : a ∈ T.arcs) (hb : b ∈ U.arcs) : D.head a ≠ D.head b := by
      intro he
      have h₁ : D.head a ∈ T.heads := Finset.mem_image_of_mem _ ha
      have h₂ : D.head a ∈ U.heads := he ▸ Finset.mem_image_of_mem _ hb
      exact (Finset.mem_sdiff.mp (h _ (T.head_node h₁) (U.head_node h₂)).2).2 h₂
    intro a ha b hb he
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    exacts [T.incoming ha hb he,(apart _ _ ha hb he).elim,(apart _ _ hb ha he.symm).elim,U.incoming ha hb he]

theorem append_gain (U : Wiring D) (h : T.Before U) : (T.append U h).gain=T.gain+U.gain := by
  apply Finset.sum_union
  refine Finset.disjoint_left.mpr fun e he hu ↦ ?_
  have hs : D.tail e ∈ T.tails := Finset.mem_image_of_mem _ he
  exact (Finset.mem_sdiff.mp (h _ (T.tail_node hs) (U.tail_node (Finset.mem_image_of_mem _ hu))).1).2 hs

theorem append_boundary (U : Wiring D) (h : T.Before U) :
    (T.append U h).sources=T.sources ∪ (U.sources \ T.sinks) ∧
    (T.append U h).sinks=U.sinks ∪ (T.sinks \ U.sources) := by
  have sep (v) : (v ∈ T.tails ∨ v ∈ T.heads) → (v ∈ U.tails ∨ v ∈ U.heads) →
      (v ∈ T.heads ∧ v ∉ T.tails) ∧ (v ∈ U.tails ∧ v ∉ U.heads) := by
    simpa only [Before,nodes,sinks,sources,Finset.mem_union,Finset.mem_sdiff] using h v
  constructor <;> ext v <;> specialize sep v <;>
    simp only [sources,sinks,tails,heads,append,Finset.image_union,Finset.mem_sdiff,Finset.mem_union] at * <;> tauto

theorem append_ranked (U : Wiring D) (h : T.Before U) (hT : T.Ranked) (hU : U.Ranked) :
    (T.append U h).Ranked := by
  obtain ⟨p,hp⟩ := hT
  obtain ⟨q,hq⟩ := hU
  let M := T.tails.sup p
  refine ⟨fun v ↦ if v ∈ U.nodes then M+1+q v else p v,fun e he ↦ ?_⟩
  rcases Finset.mem_union.mp he with he | he
  · have hs : D.tail e ∈ T.tails := Finset.mem_image_of_mem _ he
    have hn : D.tail e ∉ U.nodes := fun H ↦ (Finset.mem_sdiff.mp (h _ (T.tail_node hs) H).1).2 hs
    simp only [if_neg hn]
    split
    · have : p (D.tail e) ≤ M := Finset.le_sup hs
      omega
    · exact hp e he
  · simp only [if_pos (U.tail_node (Finset.mem_image_of_mem _ he)),if_pos (U.head_node (Finset.mem_image_of_mem _ he))]
    exact Nat.add_lt_add_left (hq e he) _

theorem ranked_of_order {es : List E} (ho : es.Pairwise (fun e f ↦ D.head f ≠ D.tail e))
    (hn : ∀ e ∈ es, D.tail e ≠ D.head e) :
    ∃ p : V → ℕ, ∀ e ∈ es, p (D.tail e) < p (D.head e) := by
  induction es with
  | nil => exact ⟨fun _ ↦ 0,by simp⟩
  | cons a es ih =>
    obtain ⟨ha,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨p,hp⟩ := ih ho (fun e he ↦ hn e (.tail _ he))
    refine ⟨fun x ↦ if x=D.tail a then 0 else p x+1,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp [(hn _ List.mem_cons_self).symm]
    · simp only [if_neg (ha _ he)]
      split <;> have := hp e he <;> omega

def ofLinkage {k} (L : ArcLinkage D k) : Wiring D :=
  ⟨L.allArcs.toFinset,fun _ ha _ hb ↦ List.inj_on_of_nodup_map L.allArcs_src_nodup
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb),
    fun _ ha _ hb ↦ List.inj_on_of_nodup_map L.allArcs_dst_nodup
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)⟩

theorem ofLinkage_ranked {k} (L : ArcLinkage D k) : (ofLinkage L).Ranked := by
  obtain ⟨p,hp⟩ := ranked_of_order L.ordered_arcs.1 L.ordered_arcs.2
  exact ⟨p,fun e he ↦ hp e (List.mem_toFinset.mp he)⟩

theorem ofLinkage_gain {k} (L : ArcLinkage D k) : (ofLinkage L).gain = ∑ i, (L.path i).toWalk.gain := by
  rw [gain,ofLinkage,List.sum_toFinset _ (L.allArcs_src_nodup.of_map _)]
  simp [ArcLinkage.allArcs,List.flatMap,List.sum_flatten,List.map_map,List.sum_ofFn,Walk.gain]

theorem ofLinkage_boundary {k} (L : ArcLinkage D k) (hd : Disjoint L.starts L.ends) :
    (ofLinkage L).sources=L.starts ∧ (ofLinkage L).sinks=L.ends := by
  let Z := ofLinkage L
  have ts (x : V) : x ∈ Z.tails ↔ ∃ i, x ∈ (L.path i).arcs.map D.tail := by
    simp [Z,ofLinkage,tails]
    aesop
  have hs (x : V) : x ∈ Z.heads ↔ ∃ i, x ∈ (L.path i).arcs.map D.head := by
    simp [Z,ofLinkage,heads]
    aesop
  have visits (x : V) : (x ∈ Z.tails ∨ x ∈ L.ends) ↔ (x ∈ Z.heads ∨ x ∈ L.starts) := by
    have h₁ : (∃ i, x ∈ (L.path i).toWalk.verts) ↔ x ∈ Z.tails ∨ x ∈ L.ends := by
      simp only [walk_verts_eq,List.mem_append,List.mem_singleton,ts,ArcLinkage.ends,Finset.mem_image,
        Finset.mem_univ,true_and,exists_or,eq_comm]
    have h₂ : (∃ i, x ∈ (L.path i).toWalk.verts) ↔ x ∈ Z.heads ∨ x ∈ L.starts := by
      simp only [Walk.verts,List.mem_cons,hs,ArcLinkage.starts,Finset.mem_image,Finset.mem_univ,
        true_and,exists_or,eq_comm,or_comm]
    exact h₁.symm.trans h₂
  have ht (x : V) (h : x ∈ Z.tails) : x ∉ L.ends := by
    obtain ⟨i,hi⟩ := (ts _).mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    intro hx
    obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hx
    exact L.tail_ne_finish (ArcLinkage.mem_allArcs.mpr ⟨i,he⟩) j heq.symm
  have hh (x : V) (h : x ∈ Z.heads) : x ∉ L.starts := by
    obtain ⟨i,hi⟩ := (hs _).mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    intro hx
    obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hx
    by_cases he' : i=j
    · subst j
      exact head_ne_start _ he heq.symm
    · exact L.disjoint he' (head_mem_verts _ he) (heq ▸ start_mem_verts (L.path j).toWalk)
  constructor <;> ext x <;> have h := visits x <;> have h₁ := ht x <;> have h₂ := hh x <;>
    have h₃ : x ∈ L.starts → x ∈ L.ends → False := fun ha hb ↦ Finset.disjoint_left.mp hd ha hb <;>
    change _ ↔ _ <;> simp only [sources,sinks,Finset.mem_sdiff] <;> dsimp only [Z] at * <;> tauto

end Wiring
/-- Membership in a band incident set witnesses an actual segment containing
the vertex. Its indexed atom lies on a row of the band. -/
theorem incident_band [Fintype E] (W : InteriorWall D w) (b n : ℕ) {x : V} :
    x ∈ incidentVerts (onArcs D (bandArcs W b n)) ↔
      ∃ s, s.inBand b n ∧ x ∈ (W.path s).toWalk.verts := by
  constructor
  · rintro (⟨⟨e, he⟩, rfl⟩ | ⟨⟨e, he⟩, rfl⟩)
    · obtain ⟨s, hs, h⟩ := (mem_bandArcs W).mp he
      exact ⟨s,hs,tail_mem_verts _ h⟩
    · obtain ⟨s, hs, h⟩ := (mem_bandArcs W).mp he
      exact ⟨s,hs,head_mem_verts _ h⟩
  · rintro ⟨s,hb,hs⟩
    obtain ⟨e, he, h | h⟩ := positive_walk_incidence _ (W.positive s) hs
    · exact Or.inl ⟨⟨e, (mem_bandArcs W).mpr ⟨s,hb,he⟩⟩, h⟩
    · exact Or.inr ⟨⟨e, (mem_bandArcs W).mpr ⟨s,hb,he⟩⟩, h⟩

theorem band_rows {s : Segment w} {b n : ℕ} (hs : s.inBand b n) :
    inRows b n s.ends.1.1.1.val ∧ inRows b n s.ends.2.1.1.val ∧ inRows b n s.cell.1.val := by
  cases s with
  | split _ _ | ring _ _ => exact ⟨hs,hs,hs⟩
  | spoke t j =>
    cases hd : downward j
    · simpa only [Segment.ends,hd,Bool.false_eq_true,ite_false,Segment.cell] using And.intro hs.2 (And.intro hs.1 hs.1)
    · simpa only [Segment.ends,hd,ite_true,Segment.cell] using And.intro hs.1 (And.intro hs.2 hs.1)

theorem band_vertex_atom [Fintype E] (W : InteriorWall D w) (b n : ℕ) {x : V}
    (hx : x ∈ incidentVerts (onArcs D (bandArcs W b n))) :
    ∃ a, inAtom W x a ∧ inRows b n a.1.1.val := by
  obtain ⟨s,hs,hv⟩ := (incident_band W b n).mp hx
  obtain ⟨a,ha,hn | hn | hn⟩ := atom_on_segment W s hv
  · exact ⟨a,ha,hn ▸ (band_rows hs).1⟩
  · exact ⟨a,ha,hn ▸ (band_rows hs).2.1⟩
  · cases s <;> exact ⟨a,ha,hn ▸ (band_rows hs).2.2⟩

def atNails (W : InteriorWall D w) (r : Fin w) (t : Bool) (C : Finset (Col w)) : Finset V :=
  C.image fun j ↦ W.nail ((r,j),t)

theorem atNails_card (W : InteriorWall D w) (r : Fin w) (t : Bool) (C : Finset (Col w)) :
    (atNails W r t C).card=C.card := Finset.card_image_of_injective _ (by
  intro a b h; exact congrArg (·.1.2) (W.nail.injective h))

theorem port_disjoint [Fintype V] (W : InteriorWall D w) (a n b m : ℕ) (C C' : Finset (Col w)) :
    Disjoint (ports W a n false C) (ports W b m true C') := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨_,_,_,_,hx⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨_,_,_,_,hy⟩ := (Finset.mem_filter.mp hy).2
  exact Bool.false_ne_true (congrArg Prod.snd (W.nail.injective (hx.symm.trans hy)))

def ports_mono [Fintype V] (W : InteriorWall D w) (b n : ℕ) (t : Bool) {C C' : Finset (Col w)}
    (h : C ⊆ C') : ports W b n t C ⊆ ports W b n t C' := by
  intro x hx
  obtain ⟨r,j,hj,hr,he⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,j,h hj,hr,he⟩

/-- A run of consecutive rows, parametrized in the direction of travel. -/
structure Zone (w : ℕ) (dir : Bool) where
  offset : ℕ
  height : ℕ
  pos : 0 < height
  fits : offset+height ≤ w

namespace Zone
variable {dir : Bool} (Z Y : Zone w dir)
def low := if dir then Z.offset else w-(Z.offset+Z.height)
def firstRow : Fin w := ⟨if dir then Z.offset else w-1-Z.offset,by
  have := Z.fits; have := Z.pos; split <;> omega⟩
def lastRow : Fin w := ⟨if dir then Z.offset+Z.height-1 else w-(Z.offset+Z.height),by
  have := Z.fits; have := Z.pos; split <;> omega⟩

theorem bounds : Z.low+Z.height ≤ w := by
  have := Z.fits; cases dir <;> simp [low] <;> omega

def concat (adj : Z.offset+Z.height=Y.offset) : Zone w dir :=
  ⟨Z.offset,Z.height+Y.height,by have := Z.pos; omega,by have := Y.fits; omega⟩

theorem port_eq [Fintype V] (W : InteriorWall D w) (C : Finset (Col w)) (hd : ∀ j∈C, downward j=dir)
    (t : Bool) : ports W Z.low Z.height t C = atNails W (if t then Z.lastRow else Z.firstRow) t C := by
  ext x
  have hZ := Z.fits
  have hp := Z.pos
  have hr (j : Col w) (hj : j∈C) : (if downward j=t then Z.low+Z.height-1 else Z.low) =
      (if t then Z.lastRow else Z.firstRow).val := by
    rw [hd j hj]
    cases t <;> cases dir <;> simp [low,lastRow,firstRow] <;> omega
  constructor
  · intro hx
    obtain ⟨r,j,hj,he,rfl⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨j,hj,by rw [Fin.ext (he.trans (hr _ hj))]⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,j,hj,(hr _ hj).symm,rfl⟩

def seam (adj : Z.offset+Z.height=Y.offset) : RowGap w :=
  ⟨⟨if dir then Z.offset+Z.height-1 else w-1-Y.offset,by
    have := Z.fits; have := Z.pos; have := Y.fits; have := Y.pos; split <;> omega⟩,by
    change (if dir then Z.offset+Z.height-1 else w-1-Y.offset)+1 < w
    have := Z.fits; have := Z.pos; have := Y.fits; have := Y.pos; split <;> omega⟩

theorem seam_ends (adj : Z.offset+Z.height=Y.offset) {j : Col w} (hj : downward j=dir) :
    (Segment.spoke (Z.seam Y adj) j).ends = (((Z.lastRow,j),true),((Y.firstRow,j),false)) := by
  have := Z.fits; have := Z.pos; have := Y.fits; have := Y.pos
  cases dir <;> simp [Segment.ends,hj,seam,lastRow,firstRow,nextRow,Fin.ext_iff] <;> omega

theorem seam_in_concat (adj : Z.offset+Z.height=Y.offset) (j : Col w) :
    (Segment.spoke (Z.seam Y adj) j).inBand (Z.concat Y adj).low (Z.height+Y.height) := by
  have := Z.fits; have := Z.pos; have := Y.fits; have := Y.pos
  cases dir <;> simp [Segment.inBand,inRows,seam,nextRow,concat,low] <;> omega

theorem row_separation (adj : Z.offset+Z.height=Y.offset) :
    (∀ i, inRows Z.low Z.height i → ¬inRows Y.low Y.height i) ∧
    ¬inRows Z.low Z.height Y.firstRow.val ∧ ¬inRows Y.low Y.height Z.lastRow.val := by
  have := Z.fits; have := Z.pos; have := Y.fits; have := Y.pos
  constructor
  · intro i hi hi'
    cases dir <;> simp [inRows,low,firstRow,lastRow] at * <;> omega
  constructor <;> intro hi <;> cases dir <;> simp [inRows,low,firstRow,lastRow] at * <;> omega

theorem subzones (adj : Z.offset+Z.height=Y.offset) {s : Segment w}
    (hs : s.inBand Z.low Z.height ∨ s.inBand Y.low Y.height) :
    s.inBand (Z.concat Y adj).low (Z.height+Y.height) := by
  have := Z.fits; have := Z.pos; have := Y.fits; have := Y.pos
  cases dir <;> cases s <;> simp [Segment.inBand,inRows,concat,low,nextRow] at * <;> omega

end Zone

/-- A linkage represented by its selected arcs in the full wall. This lets
adjacent routing zones be joined without choosing their terminal pairings. -/
structure BandFlow [Fintype E] (W : InteriorWall D w) (b n : ℕ) (J I : Finset V) where
  wires : Wiring D
  inside : wires.arcs ⊆ bandArcs W b n
  ranked : wires.Ranked
  starts : wires.sources = J
  ends : wires.sinks = I

/-- A band support that can also carry disjoint cycles. -/
structure BandPiece [Fintype E] (W : InteriorWall D w) (b n : ℕ) (J I : Finset V) where
  wires : Wiring D
  inside : wires.arcs ⊆ bandArcs W b n
  starts : wires.sources = J
  ends : wires.sinks = I

def BandFlow.piece [Fintype E] {W : InteriorWall D w} {b n} {J I : Finset V}
    (F : BandFlow W b n J I) : BandPiece W b n J I := ⟨F.wires,F.inside,F.starts,F.ends⟩

def BandPiece.reindex [Fintype E] {W : InteriorWall D w} {b n b' n'} {J I J' I' : Finset V}
    (F : BandPiece W b n J I) (hb : b=b') (hn : n=n') (hj : J=J') (hi : I=I') : BandPiece W b' n' J' I' :=
  ⟨F.wires,by rw [←hb,←hn]; exact F.inside,F.starts.trans hj,F.ends.trans hi⟩

theorem bandFlow_of_linkage [Fintype E] (W : InteriorWall D w) (b n : ℕ) {J I : Finset V}
    (hd : Disjoint J I) {k} (L : ArcLinkage (onArcs D (bandArcs W b n)) k)
    (ha : L.starts=J) (hb : L.ends=I) :
    ∃ F : BandFlow W b n J I, F.wires.gain=∑ i, (L.path i).toWalk.gain := by
  let f : ArcRelabel (onArcs D (bandArcs W b n)) D := ⟨Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let T := Wiring.ofLinkage L
  obtain ⟨hp,hq⟩ := Wiring.ofLinkage_boundary L (ha ▸ hb ▸ hd)
  refine ⟨⟨T.map f,?_,T.map_ranked f (Wiring.ofLinkage_ranked L),?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact a.property
  · simpa only [Wiring.sources,Wiring.map_tails,Wiring.map_heads] using hp.trans ha
  · simpa only [Wiring.sinks,Wiring.map_tails,Wiring.map_heads] using hq.trans hb
  · exact (T.map_gain f (AddMonoidHom.id G) (fun _ ↦ rfl)).trans (Wiring.ofLinkage_gain L)

theorem zoneFlow [Fintype V] [Fintype E] (W : InteriorWall D w) {dir} (Z : Zone w dir)
    (J I : Finset V) (ha : J ⊆ ports W Z.low Z.height false Finset.univ)
    (hb : I ⊆ ports W Z.low Z.height true Finset.univ) (hc : J.card=I.card) (hl : J.card≤Z.height) :
    Nonempty (BandFlow W Z.low Z.height J I) := by
  obtain ⟨L,hj,hi⟩ := zoneRouting W _ _ Z.pos Z.bounds J ha I hb hc hl
  exact ⟨(bandFlow_of_linkage W _ _ ((port_disjoint W ..).mono ha hb) L hj hi).choose⟩

theorem Wiring.node_incident (T : Wiring D) {B : Finset E} (hs : T.arcs ⊆ B) {x : V} (hx : x ∈ T.nodes) :
    x ∈ incidentVerts (onArcs D B) := by
  rcases Finset.mem_union.mp hx with ha | ha
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact Or.inl ⟨⟨e,hs he⟩,rfl⟩
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact Or.inr ⟨⟨e,hs he⟩,rfl⟩

theorem Wiring.append_nodes (T U : Wiring D) (h : T.Before U) :
    (T.append U h).nodes=T.nodes ∪ U.nodes := by
  ext v
  simp only [Wiring.nodes,Wiring.tails,Wiring.heads,Wiring.append,Finset.image_union,Finset.mem_union]
  tauto

theorem Wiring.mem_node_iff (T : Wiring D) {x : V} :
    x ∈ T.nodes ↔ ∃ e ∈ T.arcs, D.tail e=x ∨ D.head e=x := by
  simp [Wiring.nodes,Wiring.tails,Wiring.heads,←exists_or,←and_or_left]

namespace Zone
variable {d : Bool} (W : InteriorWall D w) (Z Y : Zone w d) (adj : Z.offset+Z.height=Y.offset)
    (C : Finset (Col w)) (hd : ∀ j∈C, downward j=d)

def seamGain := ∑ j ∈ C, (W.path (.spoke (Z.seam Y adj) j)).toWalk.gain

include hd in
theorem seamWires :
    ∃ B : Wiring D, B.Ranked ∧ B.sources=atNails W Z.lastRow true C ∧
      B.sinks=atNails W Y.firstRow false C ∧ B.gain=Z.seamGain W Y adj C ∧
      ∀ e ∈ B.arcs, ∃ j ∈ C, e ∈ (W.path (.spoke (Z.seam Y adj) j)).arcs := by
  let f := C.equivFin.symm
  let s (j : Col w) := Segment.spoke (Z.seam Y adj) j
  have ends (j : C) := Z.seam_ends Y adj (hd j.val j.property)
  have start (j : C) : (W.path (s j)).start = W.nail ((Z.lastRow,j.val),true) := by
    rw [(W.ends _).1]; simp only [s,ends]
  have finish (j : C) : (W.path (s j)).finish = W.nail ((Y.firstRow,j.val),false) := by
    rw [(W.ends _).2]; simp only [s,ends]
  let L : ArcLinkage D C.card := ⟨fun i ↦ W.path (s (f i)),by
    intro i k hik x ha hb
    have hne : s (f i) ≠ s (f k) := fun he ↦ hik (f.injective (Subtype.ext (Segment.spoke.inj he).2))
    obtain ⟨h₁,h₂⟩ := segment_contacts W hne ha hb
    have eqcol {r r' : Fin w} {t t' : Bool} :
        W.nail ((r,(f i).val),t) = W.nail ((r',(f k).val),t') → False :=
      fun H ↦ hik (f.injective (Subtype.ext (congrArg (·.1.2) (W.nail.injective H))))
    rw [start,finish] at h₁ h₂
    rcases h₁ with rfl | rfl <;> exact h₂.elim eqcol eqcol⟩
  have ha : L.starts = atNails W Z.lastRow true C := by
    ext x
    simp only [ArcLinkage.starts,L,atNails,start,Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨_,(f i).property,hi⟩,fun ⟨j,hj,he⟩ ↦ ⟨f.symm ⟨j,hj⟩,by simpa using he⟩⟩
  have hb : L.ends = atNails W Y.firstRow false C := by
    ext x
    simp only [ArcLinkage.ends,L,atNails,finish,Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨_,(f i).property,hi⟩,fun ⟨j,hj,he⟩ ↦ ⟨f.symm ⟨j,hj⟩,by simpa using he⟩⟩
  have dis : Disjoint L.starts L.ends := by
    rw [ha,hb]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    exact Bool.false_ne_true (congrArg Prod.snd (W.nail.injective he))
  obtain ⟨hs,ht⟩ := Wiring.ofLinkage_boundary L dis
  refine ⟨.ofLinkage L,Wiring.ofLinkage_ranked L,hs.trans ha,ht.trans hb,?_,?_⟩
  · rw [Wiring.ofLinkage_gain]
    exact (Equiv.sum_comp f (fun j : C ↦ (W.path (s j.val)).toWalk.gain)).trans (Finset.sum_coe_sort C (fun j ↦ (W.path (s j)).toWalk.gain))
  · intro e he
    obtain ⟨i,hi⟩ := ArcLinkage.mem_allArcs.mp (List.mem_toFinset.mp he)
    exact ⟨_,(f i).property,hi⟩

theorem seamGain_mem [Fintype E] {K : AddSubgroup G} (hk : ∀ e∈wallArcs W,D.gain e∈K) :
    Z.seamGain W Y adj C ∈ K := by
  apply K.sum_mem
  intro j _
  apply list_sum_mem
  intro g hg
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
  exact hk _ ((mem_wallArcs W).mpr ⟨_,he⟩)

include hd in
/-- Join two bands and the intervening spoke paths. Unused terminals of
either band remain terminals of the union. -/
theorem joinPieces [Fintype E] {J I J' I' : Finset V} (P : BandPiece W Z.low Z.height J I)
    (Q : BandPiece W Y.low Y.height J' I')
    (hin : atNails W Z.lastRow true C ⊆ I) (hout : atNails W Y.firstRow false C ⊆ J') :
    ∃ F : BandPiece W (Z.concat Y adj).low (Z.height+Y.height)
      (J ∪ (J' \ atNails W Y.firstRow false C)) (I' ∪ (I \ atNails W Z.lastRow true C)),
      F.wires.gain=P.wires.gain+Z.seamGain W Y adj C+Q.wires.gain ∧
      (P.wires.Ranked → Q.wires.Ranked → F.wires.Ranked) := by
  classical
  obtain ⟨B,hr,hs,ht,hg,hE⟩ := Z.seamWires W Y adj C hd
  let X := atNails W Z.lastRow true C
  let X' := atNails W Y.firstRow false C
  have sep := Z.row_separation Y adj
  have apart : Disjoint P.wires.nodes Q.wires.nodes := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,hz⟩ := band_vertex_atom W _ _ (P.wires.node_incident P.inside hx)
    obtain ⟨b,hb,hy⟩ := band_vertex_atom W _ _ (Q.wires.node_incident Q.inside hy)
    exact sep.1 _ hz ((atom_unique W ha hb).symm ▸ hy)
  have contact {b n} (H : Wiring D) (inside : H.arcs ⊆ bandArcs W b n)
      (avoid : ¬inRows b n Z.lastRow.val ∨ ¬inRows b n Y.firstRow.val) {x}
      (hx : x∈H.nodes) (hy : x∈B.nodes) :
      (x∈X ∧ inRows b n Z.lastRow.val) ∨ (x∈X' ∧ inRows b n Y.firstRow.val) := by
    obtain ⟨t,hband,hx⟩ := (incident_band W b n).mp (H.node_incident inside hx)
    obtain ⟨e,he,hh⟩ := B.mem_node_iff.mp hy
    obtain ⟨j,hj,hf⟩ := hE e he
    let s := Segment.spoke (Z.seam Y adj) j
    have hy : x∈(W.path s).toWalk.verts := hh.elim (fun h ↦ h ▸ tail_mem_verts _ hf)
      (fun h ↦ h ▸ head_mem_verts _ hf)
    have ends := Z.seam_ends Y adj (hd j hj)
    have hne : t≠s := by
      rintro rfl
      have ha := band_rows hband
      simp only [s,ends] at ha
      exact avoid.elim (fun h ↦ h ha.1) (fun h ↦ h ha.2.1)
    have hit := (segment_contacts W hne hx hy).2
    rw [(W.ends s).1,(W.ends s).2] at hit
    change x=W.nail (Segment.ends (.spoke (Z.seam Y adj) j)).1 ∨ x=W.nail (Segment.ends (.spoke (Z.seam Y adj) j)).2 at hit
    rw [ends] at hit
    obtain ⟨a,ha,hrow⟩ := band_vertex_atom W b n ((incident_band W b n).mpr ⟨t,hband,hx⟩)
    rcases hit with rfl | rfl
    · exact Or.inl ⟨Finset.mem_image_of_mem _ hj,by rw [atom_unique W ha (nail_inAtom _ _)] at hrow; exact hrow⟩
    · exact Or.inr ⟨Finset.mem_image_of_mem _ hj,by rw [atom_unique W ha (nail_inAtom _ _)] at hrow; exact hrow⟩
  have hPB : P.wires.Before B := by
    intro x hx hy
    have h := (contact _ P.inside (.inr sep.2.1) hx hy).resolve_right (fun h ↦ sep.2.1 h.2)
    rw [P.ends,hs]; exact ⟨hin h.1,h.1⟩
  let PB := P.wires.append B hPB
  have bd := P.wires.append_boundary B hPB
  have hdIJ : Disjoint I J' := by
    refine Finset.disjoint_left.mpr fun x hx hy ↦ Finset.disjoint_left.mp apart
      (P.wires.head_node (Finset.mem_sdiff.mp (P.ends ▸ hx)).1)
      (Q.wires.tail_node (Finset.mem_sdiff.mp (Q.starts ▸ hy)).1)
  have bs : PB.sources=J := by rw [bd.1,P.starts,P.ends,hs,Finset.sdiff_eq_empty_iff_subset.mpr hin,Finset.union_empty]
  have be : PB.sinks=X' ∪ (I \ X) := by rw [bd.2,P.ends,hs,ht]
  have hBQ : PB.Before Q.wires := by
    intro x hx hy
    rw [Wiring.append_nodes] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.disjoint_left.mp apart hx hy).elim
    · have h := (contact _ Q.inside (.inl sep.2.2) hy hx).resolve_left (fun h ↦ sep.2.2 h.2)
      rw [be,Q.starts]; exact ⟨Finset.mem_union_left _ h.1,hout h.1⟩
  let R := PB.append Q.wires hBQ
  have br := PB.append_boundary Q.wires hBQ
  refine ⟨⟨R,?_,?_,?_⟩,?_,fun hpr hqr ↦ PB.append_ranked _ hBQ (P.wires.append_ranked _ hPB hpr hr) hqr⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨s,hi,he⟩ := (mem_bandArcs W).mp (P.inside he)
        exact (mem_bandArcs W).mpr ⟨s,Z.subzones Y adj (.inl hi),he⟩
      · obtain ⟨j,_,he⟩ := hE _ he
        exact (mem_bandArcs W).mpr ⟨_,Z.seam_in_concat Y adj j,he⟩
    · obtain ⟨s,hi,he⟩ := (mem_bandArcs W).mp (Q.inside he)
      exact (mem_bandArcs W).mpr ⟨s,Z.subzones Y adj (.inr hi),he⟩
  · rw [br.1,bs,be,Q.starts]
    ext x
    have hx : x∈I → x∈J' → False := fun ha hb ↦ Finset.disjoint_left.mp hdIJ ha hb
    simp only [Finset.mem_union,Finset.mem_sdiff,X']; tauto
  · rw [br.2,be,Q.starts,Q.ends]
    ext x
    have hx : x∈I → x∈J' → False := fun ha hb ↦ Finset.disjoint_left.mp hdIJ ha hb
    have hy : x∈X' → x∈J' := fun h ↦ hout h
    simp only [Finset.mem_union,Finset.mem_sdiff,X] at *; tauto
  · rw [Wiring.append_gain,Wiring.append_gain,hg]

include hd in
theorem joinFlows [Fintype E] {J I J' I' : Finset V} (P : BandFlow W Z.low Z.height J I)
    (Q : BandFlow W Y.low Y.height J' I')
    (hin : atNails W Z.lastRow true C ⊆ I) (hout : atNails W Y.firstRow false C ⊆ J') :
    ∃ F : BandFlow W (Z.concat Y adj).low (Z.height+Y.height)
      (J ∪ (J' \ atNails W Y.firstRow false C)) (I' ∪ (I \ atNails W Z.lastRow true C)),
      F.wires.gain=P.wires.gain+Z.seamGain W Y adj C+Q.wires.gain := by
  obtain ⟨F,hF,rank⟩ := Z.joinPieces W Y adj C hd P.piece Q.piece hin hout
  exact ⟨⟨F.wires,F.inside,rank P.ranked Q.ranked,F.starts,F.ends⟩,hF⟩

end Zone
def nailSet (r : Fin w) (t : Bool) (C : Finset (Col w)) : Finset (Nail w) :=
  C.image fun j ↦ ((r,j),t)

theorem nailSet_image (W : InteriorWall D w) (r : Fin w) (t : Bool) (C : Finset (Col w)) :
    (nailSet r t C).image W.nail = atNails W r t C := by simp [nailSet,atNails,Finset.image_image,Function.comp_def]

theorem expand_band_linkage [Fintype E] (W : InteriorWall D w) {b n : ℕ} {k}
    (L : ArcLinkage W.subdivision.pattern k) (hd : Disjoint L.starts L.ends)
    (hin : ∀ i, ∀ s ∈ (L.path i).arcs, s.inBand b n) :
    ∃ F : BandFlow W b n (L.starts.image W.nail) (L.ends.image W.nail),
      F.wires.gain=∑ i, (L.path i).toWalk.gain := by
  let Q := W.subdivision.expandLinkage L
  have ha : Q.starts=L.starts.image W.nail := by
    simp [Q,PathSubdivision.expandLinkage,PathSubdivision.expandPath,PathSubdivision.expandWalk,
      ArcLinkage.starts,InteriorWall.subdivision,Finset.image_image,Function.comp_def]
  have hb : Q.ends=L.ends.image W.nail := by
    simp [Q,PathSubdivision.expandLinkage,PathSubdivision.expandPath,PathSubdivision.expandWalk,
      ArcLinkage.ends,InteriorWall.subdivision,Finset.image_image,Function.comp_def]
  have hdis : Disjoint Q.starts Q.ends := by
    rw [ha,hb]; exact (Finset.disjoint_image W.nail.injective).mpr hd
  obtain ⟨hs,ht⟩ := Wiring.ofLinkage_boundary Q hdis
  refine ⟨⟨.ofLinkage Q,?_,Wiring.ofLinkage_ranked Q,hs.trans ha,ht.trans hb⟩,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := ArcLinkage.mem_allArcs.mp (List.mem_toFinset.mp he)
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hi
    exact (mem_bandArcs W).mpr ⟨s,hin i _ hs,h⟩
  · exact (Wiring.ofLinkage_gain Q).trans (Finset.sum_congr rfl fun i _ ↦ W.subdivision.expand_gain _)

theorem realize_segments [Fintype E] (W : InteriorWall D w) {b n : ℕ}
    (T : Wiring W.subdivision.pattern) (hr : T.Ranked) (hin : ∀ s∈T.arcs, s.inBand b n) :
    ∃ F : BandFlow W b n (T.sources.image W.nail) (T.sinks.image W.nail), F.wires.gain=T.gain := by
  letI : DecidableEq (Nail w) := Classical.decEq _
  obtain ⟨L,hs,ht,hg⟩ := T.linkageIn (Finset.Subset.refl _) hr
  let f : ArcRelabel (onArcs W.subdivision.pattern T.arcs) W.subdivision.pattern :=
    ⟨Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let U := f.linkage L
  have h₁ : U.starts=T.sources := hs
  have h₂ : U.ends=T.sinks := ht
  have sep : Disjoint U.starts U.ends := by
    rw [h₁,h₂]; exact Finset.disjoint_left.mpr fun x hx hy ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  obtain ⟨F,hF⟩ := expand_band_linkage W U sep (b := b) (n := n) (by
    intro i s hs
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
    exact hin _ e.property)
  have eqgain (i : Fin T.sources.card) : (U.path i).toWalk.gain=(L.path i).toWalk.gain :=
    f.walk_gain (AddMonoidHom.id G) (fun _ ↦ rfl) _
  refine ⟨⟨F.wires,F.inside,F.ranked,F.starts.trans (congrArg _ h₁),F.ends.trans (congrArg _ h₂)⟩,hF.trans ((Finset.sum_congr rfl fun i _ ↦ eqgain i).trans hg)⟩

theorem switch_wiring (W : InteriorWall D w) (T : Wiring W.subdivision.pattern) (φ : V → G) :
    (∑ s∈T.arcs,segmentGain W φ s) = T.gain + ∑ x∈T.sources,φ (W.nail x) - ∑ x∈T.sinks,φ (W.nail x) := by
  letI : DecidableEq (Nail w) := Classical.decEq _
  let p (a : Nail w) := φ (W.nail a)
  have eqg (s : Segment w) : segmentGain W φ s = W.subdivision.pattern.gain s +
      p (W.subdivision.pattern.tail s) - p (W.subdivision.pattern.head s) := by
    rw [segmentGain,switched_sum_follows φ (W.path s).follows,(W.ends _).1,(W.ends _).2]
    rfl
  simp only [eqg,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Finset.sum_image T.outgoing,← Finset.sum_image T.incoming]
  change T.gain + ∑ x ∈ T.tails, p x - ∑ x ∈ T.heads, p x = _
  have h₁ := Finset.sum_sdiff (f := p) (Finset.inter_subset_left : T.tails ∩ T.heads ⊆ T.tails)
  have h₂ := Finset.sum_sdiff (f := p) (Finset.inter_subset_right : T.tails ∩ T.heads ⊆ T.heads)
  have s₁ : T.tails \ (T.tails ∩ T.heads) = T.sources := by ext; simp [Wiring.sources]
  have s₂ : T.heads \ (T.tails ∩ T.heads) = T.sinks := by ext; simp [Wiring.sinks]
  rw [s₁] at h₁
  rw [s₂] at h₂
  rw [←h₁,←h₂]
  change _ = T.gain + (∑ x∈T.sources,p x) - ∑ x∈T.sinks,p x
  abel

theorem switch_linkage (W : InteriorWall D w) {k} (L : ArcLinkage W.subdivision.pattern k)
    (hd : Disjoint L.starts L.ends) (φ : V → G) :
    (∑ i, ((L.path i).arcs.map (segmentGain W φ)).sum) =
      (∑ i, (L.path i).toWalk.gain) + ∑ x∈L.starts,φ (W.nail x) - ∑ x∈L.ends,φ (W.nail x) := by
  let T := Wiring.ofLinkage L
  obtain ⟨hs,ht⟩ := Wiring.ofLinkage_boundary L hd
  have h := switch_wiring W T φ
  rw [hs,ht,Wiring.ofLinkage_gain] at h
  change ∑ s∈L.allArcs.toFinset,_ = _ at h
  rw [List.sum_toFinset _ (L.allArcs_src_nodup.of_map _)] at h
  simpa [ArcLinkage.allArcs,List.flatMap,List.sum_flatten,List.sum_ofFn] using h

theorem spokeGain_zero [Fintype V] (W : InteriorWall D w) {b n} {φ : V → G} (hh : SpokePrefixes W b n φ)
    (s : Segment w) (hs : s.inBand b n) (hc : s.ends.1.1.2=s.ends.2.1.2) : segmentGain W φ s=0 := by
  apply List.sum_eq_zero
  intro g hg
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
  exact hh.2 _ hs hc _ he

def ringRank (gap j : Col w) : ℕ :=
  if j.val ≤ gap.val then j.val + (2*w-1-gap.val) else j.val-1-gap.val

theorem ringRank_step {gap j : Col w} (hne : j≠gap) : ringRank gap j < ringRank gap (nextCol j) := by
  have hu := gap.isLt
  have hv := j.isLt
  have hab : j.val≠gap.val := fun h ↦ hne (Fin.ext h)
  simp only [ringRank,CropWindow.nextCol_val]
  split_ifs <;> omega

theorem nextCol_injective : Function.Injective (@nextCol w) := (finRotate _).injective

theorem rowWires (W : InteriorWall D w) (r : Fin w) (A B H : Finset (Col w))
    (ha : Disjoint A (H.image nextCol)) (hb : Disjoint B H)
    (heq : A ∪ H.image nextCol = B ∪ H) (gap : Col w) (hgap : gap ∉ H) :
    ∃ T : Wiring W.subdivision.pattern, T.Ranked ∧ T.sources=nailSet r false A ∧
      T.sinks=nailSet r true B ∧ T.arcs=(A ∪ H.image nextCol).image (.split r) ∪ H.image (.ring r) := by
  classical
  let X := A ∪ H.image nextCol
  let S : Finset (Segment w) := X.image (.split r) ∪ H.image (.ring r)
  have mem (s : Segment w) : s∈S ↔ (∃ j∈X,s=.split r j) ∨ (∃ j∈H,s=.ring r j) := by
    simp [S,eq_comm]
  let T : Wiring W.subdivision.pattern := ⟨S,by
    intro a ha b hb h
    change a.ends.1=b.ends.1 at h
    rcases (mem a).mp ha with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;>
      rcases (mem b).mp hb with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;> simp [Segment.ends] at h <;> simp_all,
    by
    intro a ha b hb h
    change a.ends.2=b.ends.2 at h
    rcases (mem a).mp ha with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;>
      rcases (mem b).mp hb with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;> simp [Segment.ends] at h <;>
      first | contradiction | (congr 1; exact nextCol_injective h) | simp_all⟩
  have ts : T.tails=nailSet r false X ∪ nailSet r true H := by
    simp [Wiring.tails,T,S,Finset.image_union,Finset.image_image,nailSet,Function.comp_def,
      InteriorWall.subdivision,PathSubdivision.pattern,Segment.ends]
    ext; simp
  have hs : T.heads=nailSet r true X ∪ nailSet r false (H.image nextCol) := by
    simp [Wiring.heads,T,S,Finset.image_union,Finset.image_image,nailSet,Function.comp_def,
      InteriorWall.subdivision,PathSubdivision.pattern,Segment.ends]
    ext; simp
  have occ {j} : j∈X ↔ j∈B ∨ j∈H := by rw [show X=B∪H from heq]; exact Finset.mem_union
  have occ' {j} : j∈X ↔ j∈A ∨ j∈H.image nextCol := Finset.mem_union
  have hit (z : Fin w) (j : Col w) (t u : Bool) (C : Finset (Col w)) :
      ((z,j),u) ∈ nailSet r t C ↔ r=z ∧ t=u ∧ j∈C := by simp [nailSet,and_left_comm,and_comm,and_assoc]
  refine ⟨T,⟨fun a ↦ 2*ringRank gap a.1.2 + a.2.toNat,?_⟩,?_,?_,rfl⟩
  · intro e he
    rcases (mem e).mp he with ⟨j,_,rfl⟩ | ⟨j,hj,rfl⟩
    · change 2*ringRank gap j+0<2*ringRank gap j+1; omega
    · change 2*ringRank gap j+1<2*ringRank gap (nextCol j)+0
      have := ringRank_step (show j≠gap from fun h ↦ hgap (h ▸ hj)); omega
  · ext ⟨⟨z,j⟩,t⟩
    have h₁ := occ (j := j)
    have h₂ := occ' (j := j)
    have h₃ : j∈A → j∈H.image nextCol → False := fun h h' ↦ Finset.disjoint_left.mp ha h h'
    cases t <;> simp only [Wiring.sources,ts,hs,Finset.mem_sdiff,Finset.mem_union,hit,Bool.false_eq_true,Bool.true_eq_false,eq_self,true_and,and_true,false_and,and_false,false_or,or_false] <;> tauto
  · ext ⟨⟨z,j⟩,t⟩
    have h₁ := occ (j := j)
    have h₂ := occ' (j := j)
    have h₃ : j∈B → j∈H → False := fun h h' ↦ Finset.disjoint_left.mp hb h h'
    cases t <;> simp only [Wiring.sinks,ts,hs,Finset.mem_sdiff,Finset.mem_union,hit,Bool.false_eq_true,Bool.true_eq_false,eq_self,true_and,and_true,false_and,and_false,false_or,or_false] <;> tauto

def nailSum (W : InteriorWall D w) (φ : V → G) (r : Fin w) (t : Bool) (C : Finset (Col w)) :=
  ∑ x ∈ nailSet r t C,φ (W.nail x)

theorem oneRowFlow [Fintype V] [Fintype E] (W : InteriorWall D w) {c h} {φ : V → G}
    (hh : SpokePrefixes W c h φ) (r : Fin w) (hr : inRows c h r.val)
    (A B H : Finset (Col w)) (ha : Disjoint A (H.image nextCol)) (hb : Disjoint B H)
    (heq : A ∪ H.image nextCol=B ∪ H) (gap : Col w) (hgap : gap∉H) :
    ∃ F : BandFlow W r.val 1 (atNails W r false A) (atNails W r true B),
      F.wires.gain+nailSum W φ r false A-nailSum W φ r true B=∑ j∈H,segmentGain W φ (.ring r j) := by
  classical
  obtain ⟨T,rank,src,dst,ha'⟩ := rowWires W r A B H ha hb heq gap hgap
  have mem (s : Segment w) (hs : s∈T.arcs) : (∃ j,s=.split r j) ∨ (∃ j,s=.ring r j) := by
    rw [ha'] at hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs; exact Or.inl ⟨j,rfl⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs; exact Or.inr ⟨j,rfl⟩
  obtain ⟨F,hF⟩ := realize_segments W T rank (b := r.val) (n := 1) (by
    intro s hs; rcases mem s hs with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> exact ⟨le_rfl,by omega⟩)
  have h₁ := F.starts.trans ((congrArg (Finset.image W.nail) src).trans (nailSet_image ..))
  have h₂ := F.ends.trans ((congrArg (Finset.image W.nail) dst).trans (nailSet_image ..))
  refine ⟨⟨F.wires,F.inside,F.ranked,h₁,h₂⟩,?_⟩
  have sw := switch_wiring W T φ
  rw [src,dst] at sw
  change F.wires.gain + _ - _ = _
  rw [hF,show T.gain+nailSum W φ r false A-nailSum W φ r true B = _ from sw.symm,ha']
  have dis : Disjoint ((A ∪ H.image nextCol).image (Segment.split r)) (H.image (Segment.ring r)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hv'
    contradiction
  have is : Function.Injective (Segment.split r) := fun _ _ h ↦ (Segment.split.inj h).2
  have ir : Function.Injective (Segment.ring r) := fun _ _ h ↦ (Segment.ring.inj h).2
  rw [Finset.sum_union dis,Finset.sum_image is.injOn,Finset.sum_image ir.injOn]
  have hz (j : Col w) := spokeGain_zero W hh (.split r j) hr rfl
  simp [hz]

theorem nailSum_eq (W : InteriorWall D w) (φ : V → G) (r : Fin w) (t : Bool) (C : Finset (Col w)) :
    nailSum W φ r t C = ∑ j∈C, φ (W.nail ((r,j),t)) := by
  have hi : Function.Injective (fun j : Col w ↦ ((r,j),t)) := fun _ _ h ↦ congrArg (·.1.2) h
  exact Finset.sum_image hi.injOn

theorem next_downward (j : Col w) : downward (nextCol j) = !downward j := by
  have hj := j.isLt
  cases he : downward j <;> simp [downward,CropWindow.nextCol_val] at he ⊢ <;> split <;> omega

theorem next_val_mod (j : Col w) : (nextCol j).val=(j.val+1)%(2*w) := by
  rw [CropWindow.nextCol_val]; split
  · rename_i he; simp [he]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem next_two_val (j : Col w) : (nextCol (nextCol j)).val=(j.val+2)%(2*w) := by
  rw [next_val_mod,next_val_mod,Nat.mod_add_mod]

theorem next_two_ne (hw : 1<w) (j : Col w) : nextCol (nextCol j) ≠ j := by
  intro he
  have h := congrArg Fin.val he
  simp only [CropWindow.nextCol_val] at h
  split_ifs at h <;> omega

/-- Two consecutive rows indexed in either travel direction. -/
structure RowPair (w : ℕ) (dir : Bool) where
  offset : ℕ
  fits : offset+2 ≤ w

namespace RowPair
variable {d : Bool} (P : RowPair w d)
def left : Zone w d := ⟨P.offset,1,by decide,by have := P.fits; omega⟩
def right : Zone w d := ⟨P.offset+1,1,by decide,by have := P.fits; omega⟩
def both := P.left.concat P.right rfl
abbrev r := P.left.firstRow
abbrev s := P.right.firstRow
abbrev gap := P.left.seam P.right rfl

theorem distinct : P.r ≠ P.s := by
  intro he
  have hu := P.fits
  have he := congrArg Fin.val he
  cases d <;> simp [r,s,left,right,Zone.firstRow] at he <;> omega

theorem low_left : P.left.low=P.r.val := by
  have := P.fits; cases d <;> simp [left,r,Zone.low,Zone.firstRow] <;> omega
theorem low_right : P.right.low=P.s.val := by
  have := P.fits; cases d <;> simp [right,s,Zone.low,Zone.firstRow] <;> omega
theorem last_left : P.left.lastRow=P.r := by
  apply Fin.ext; have := P.fits; cases d <;> simp [left,r,Zone.lastRow,Zone.firstRow] <;> omega
theorem last_right : P.right.lastRow=P.s := by
  apply Fin.ext; have := P.fits; cases d <;> simp [right,s,Zone.lastRow,Zone.firstRow] <;> omega

theorem rows : inRows P.both.low 2 P.r.val ∧ inRows P.both.low 2 P.s.val := by
  have := P.fits
  cases d <;> simp [both,r,s,left,right,Zone.concat,Zone.low,Zone.firstRow,inRows] <;> omega

theorem seam_ends (j : Col w) : (Segment.spoke P.gap j).ends =
    if downward j=d then (((P.r,j),true),((P.s,j),false))
    else (((P.s,j),true),((P.r,j),false)) := by
  have := P.fits
  cases d <;> cases h : downward j <;> simp [Segment.ends,h,gap,left,right,Zone.seam,r,s,Zone.firstRow,nextRow,Fin.ext_iff] <;> omega

theorem gap_core {c h} (hr : inRows c h P.r.val) (hs : inRows c h P.s.val) (j : Col w) :
    (Segment.spoke P.gap j).inBand c h := by
  have := P.fits
  cases d <;> simp [Segment.inBand,gap,left,right,Zone.seam,r,s,Zone.firstRow,nextRow,inRows] at * <;> omega

theorem dividedFlow [Fintype V] [Fintype E] (W : InteriorWall D w) {c h φ}
    (hp : SpokePrefixes W c h φ) (hr : inRows c h P.r.val) (hs : inRows c h P.s.val)
    {A B M : Finset (Col w)} (hd : ∀ j∈M, downward j=d)
    (L : BandFlow W P.r.val 1 (atNails W P.r false A) (atNails W P.r true M))
    (R : BandFlow W P.s.val 1 (atNails W P.s false M) (atNails W P.s true B)) :
    ∃ F : BandFlow W P.both.low 2 (atNails W P.r false A) (atNails W P.s true B),
      F.wires.gain+nailSum W φ P.r false A-nailSum W φ P.s true B =
      (L.wires.gain+nailSum W φ P.r false A-nailSum W φ P.r true M) +
      (R.wires.gain+nailSum W φ P.s false M-nailSum W φ P.s true B) := by
  let L' : BandFlow W P.left.low P.left.height (atNails W P.r false A) (atNails W P.r true M) :=
    ⟨L.wires,by rw [P.low_left]; exact L.inside,L.ranked,L.starts,L.ends⟩
  let R' : BandFlow W P.right.low P.right.height (atNails W P.s false M) (atNails W P.s true B) :=
    ⟨R.wires,by rw [P.low_right]; exact R.inside,R.ranked,R.starts,R.ends⟩
  obtain ⟨F,hF⟩ := P.left.joinFlows W P.right rfl M hd L' R'
    (by rw [P.last_left]) (Finset.Subset.refl _)
  have h₁ := F.starts
  have h₂ := F.ends
  change _ = _ ∪ (_ \ atNails W P.s false M) at h₁
  simp only [Finset.sdiff_self,Finset.union_empty] at h₁
  refine ⟨⟨F.wires,F.inside,F.ranked,h₁,h₂.trans (by rw [P.last_left,Finset.sdiff_self,Finset.union_empty])⟩,?_⟩
  change F.wires.gain=L.wires.gain+P.left.seamGain W P.right rfl M+R.wires.gain at hF
  have zero (j : Col w) (hj : j∈M) := spokeGain_zero W hp (.spoke P.gap j) (P.gap_core hr hs j)
    (by rw [P.seam_ends,if_pos (hd _ hj)])
  have edge (j : Col w) (hj : j∈M) : (W.path (.spoke P.gap j)).toWalk.gain =
      φ (W.nail ((P.s,j),false))-φ (W.nail ((P.r,j),true)) := by
    have e := zero j hj
    rw [segmentGain,switched_sum_follows _ (W.path _).follows,(W.ends _).1,(W.ends _).2,
      P.seam_ends,if_pos (hd _ hj)] at e
    change (W.path (.spoke P.gap j)).toWalk.gain + φ (W.nail ((P.r,j),true))-φ (W.nail ((P.s,j),false))=0 at e
    exact eq_sub_of_add_eq (sub_eq_zero.mp e)
  have eqg : P.left.seamGain W P.right rfl M=nailSum W φ P.s false M-nailSum W φ P.r true M := by
    simp only [Zone.seamGain,nailSum_eq,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl edge
  change F.wires.gain + _ - _ = _
  rw [hF,eqg]; abel

theorem straight [Fintype V] [Fintype E] (W : InteriorWall D w) {c h φ}
    (hp : SpokePrefixes W c h φ) (hr : inRows c h P.r.val) (hs : inRows c h P.s.val)
    (C : Finset (Col w)) (hd : ∀ j∈C, downward j=d) (u : Col w) :
    ∃ F : BandFlow W P.both.low 2 (atNails W P.r false C) (atNails W P.s true C),
      F.wires.gain+nailSum W φ P.r false C-nailSum W φ P.s true C=0 := by
  have row (i : Fin w) (hi : inRows c h i.val) := oneRowFlow W hp i hi C C ∅
    (by simp) (by simp) (by simp) u (by simp)
  obtain ⟨L,hL⟩ := row P.r hr
  obtain ⟨R,hR⟩ := row P.s hs
  obtain ⟨F,hF⟩ := P.dividedFlow W hp hr hs hd L R
  exact ⟨F,by rw [hF,hL,hR]; simp⟩

theorem pole [Fintype V] [Fintype E] (W : InteriorWall D w) {c h φ}
    (hp : SpokePrefixes W c h φ) (hr : inRows c h P.r.val) (hs : inRows c h P.s.val)
    (C : Finset (Col w)) (hn : C.Nonempty) (sp : Spaced d C) :
    ∃ L R : BandFlow W P.both.low 2 (atNails W P.r false C) (atNails W P.s true C),
      L.wires.gain-R.wires.gain=turnGain W φ C P.r P.s := by
  classical
  obtain ⟨a,ha⟩ := hn
  let N := C.image nextCol
  let M := N.image nextCol
  let H := C ∪ N
  let Q := Finset.univ \ H
  have hw : 1<w := by have := P.fits; omega
  have hdN {j} (hj : j∈N) : downward j = !d := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj; rw [next_downward,sp.1 _ hi]
  have hdM (j) (hj : j∈M) : downward j=d := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj; rw [next_downward,hdN hi,Bool.not_not]
  have cn {j} (hc : j∈C) (hn : j∈N) : False := by
    have hh := (sp.1 _ hc).symm.trans (hdN hn); cases d <;> contradiction
  have nm {j} (hn : j∈N) (hm : j∈M) : False := by
    have hh := (hdM _ hm).symm.trans (hdN hn); cases d <;> contradiction
  have cm {j} (hc : j∈C) (hm : j∈M) : False := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact sp.2 i hi _ hc (next_two_ne hw i).symm 2 (by decide) (by decide) (next_two_val _).symm
  have nH : H.image nextCol=N∪M := Finset.image_union ..
  have nQ : Q.image nextCol=Finset.univ \ (N∪M) := by
    ext j
    obtain ⟨i,rfl⟩ := (finRotate (2*w)).surjective j
    change nextCol i ∈ Q.image nextCol ↔ nextCol i ∈ Finset.univ \ (N∪M)
    have im (S : Finset (Col w)) : nextCol i∈S.image nextCol ↔ i∈S :=
      ⟨fun h ↦ by obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h; exact nextCol_injective he ▸ hj,
       fun h ↦ Finset.mem_image_of_mem _ h⟩
    rw [←nH,Finset.mem_sdiff,im,im]
    simp [Q]
  have hL := oneRowFlow W hp P.r hr C M H
    (by rw [nH]; refine Finset.disjoint_left.mpr fun j hj h ↦ (Finset.mem_union.mp h).elim (cn hj) (cm hj))
    (Finset.disjoint_left.mpr fun j hm hj ↦ (Finset.mem_union.mp hj).elim (fun h ↦ cm h hm) (fun h ↦ nm h hm))
    (by rw [nH]; dsimp [H]; ac_rfl) (nextCol (nextCol a)) (by
      have h : nextCol (nextCol a) ∈ M := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
      exact fun hv ↦ (Finset.mem_union.mp hv).elim (fun hc ↦ cm hc h) (fun hn ↦ nm hn h))
  have hR := oneRowFlow W hp P.s hs M C Q
    (by rw [nQ]; exact Finset.disjoint_left.mpr fun j hm hj ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ hm))
    (Finset.disjoint_left.mpr fun j hc hj ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left _ hc))
    (by rw [nQ]; ext j
        have h₁ := @cn j
        have h₂ := @nm j
        simp only [Q,H,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]; tauto)
    a (fun hj ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left _ ha))
  obtain ⟨L,hL⟩ := hL
  obtain ⟨R,hR⟩ := hR
  obtain ⟨T,hT⟩ := P.dividedFlow W hp hr hs hdM L R
  obtain ⟨T',hT'⟩ := P.straight W hp hr hs C sp.1 a
  rw [hL,hR] at hT
  have hturn : turnGain W φ C P.r P.s =
      (∑ j∈H,segmentGain W φ (.ring P.r j)) + ∑ j∈Q,segmentGain W φ (.ring P.s j) := by
    rw [turnGain,←Finset.sum_sdiff (Finset.subset_univ H)]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [if_pos (Finset.mem_union.mp hj)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [if_neg (fun he ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union.mpr he))]
  refine ⟨T,T',?_⟩
  rw [hturn,←hT]
  calc
    _ = (T.wires.gain+nailSum W φ P.r false C-nailSum W φ P.s true C) -
        (T'.wires.gain+nailSum W φ P.r false C-nailSum W φ P.s true C) := by abel
    _ = _ := by rw [hT',sub_zero]

inductive Detour where
  | early | mixed | late

def detourArcs (a : Col w) (mode : Detour) : List (Segment w) :=
  let j := nextCol a
  let z := nextCol j
  match mode with
  | .early => [.split P.r a,.ring P.r a,.split P.r j,.ring P.r j,.split P.r z,.spoke P.gap z,.split P.s z]
  | .mixed => [.split P.r a,.spoke P.gap a,.split P.s a,.ring P.s a,.split P.s j,.spoke P.gap j,
               .split P.r j,.ring P.r j,.split P.r z,.spoke P.gap z,.split P.s z]
  | .late => [.split P.r a,.spoke P.gap a,.split P.s a,.ring P.s a,.split P.s j,.ring P.s j,.split P.s z]

theorem split_ends (r : Fin w) (j : Col w) : (Segment.split r j).ends=(((r,j),false),((r,j),true)) := rfl
theorem ring_ends (r : Fin w) (j : Col w) : (Segment.ring r j).ends=(((r,j),true),((r,nextCol j),false)) := rfl

def detourPath (W : InteriorWall D w) (a : Col w) (ha : downward a=d) (mode : Detour) :
    ArcPath W.subdivision.pattern := by
  let j := nextCol a
  let z := nextCol j
  have hj : downward j ≠ d := by simp [j,next_downward,ha]
  have hz : downward z=d := by simp [z,j,next_downward,ha]
  have e₁ := P.seam_ends a
  have e₂ := P.seam_ends j
  have e₃ := P.seam_ends z
  rw [if_pos ha] at e₁
  rw [if_neg hj] at e₂
  rw [if_pos hz] at e₃
  have hja : j ≠ a := nextCol_ne _
  have hza : z ≠ a := next_two_ne (by have := P.fits; omega) _
  have hzj : z ≠ j := nextCol_ne _
  dsimp only [z,j] at e₂ e₃ hja hza hzj
  refine ⟨⟨((P.r,a),false),((P.s,z),true),P.detourArcs a mode,?_⟩,?_⟩
  · cases mode <;> simp only [detourArcs,Follows,InteriorWall.subdivision,PathSubdivision.pattern,
      e₁,e₂,e₃,split_ends,ring_ends,j,z,eq_self,and_self]
  · cases mode <;> simp [Walk.verts,detourArcs,InteriorWall.subdivision,PathSubdivision.pattern,
      e₁,e₂,e₃,split_ends,ring_ends,P.distinct,Ne.symm P.distinct,j,z,hja,hza,hzj,
      Ne.symm hja,Ne.symm hza,Ne.symm hzj]

def straightPath (W : InteriorWall D w) (j : Col w) (hj : downward j=d) : ArcPath W.subdivision.pattern := by
  have he := P.seam_ends j
  rw [if_pos hj] at he
  refine ⟨⟨((P.r,j),false),((P.s,j),true),[.split P.r j,.spoke P.gap j,.split P.s j],?_⟩,?_⟩
  · simp [Follows,InteriorWall.subdivision,PathSubdivision.pattern,he,split_ends]
  · simp [Walk.verts,InteriorWall.subdivision,PathSubdivision.pattern,he,split_ends,P.distinct]

theorem detour_visits (W : InteriorWall D w) (a : Col w) (ha : downward a=d) (mode : Detour)
    {v : Nail w} (hv : v ∈ (P.detourPath W a ha mode).toWalk.verts) :
    v.1.2=a ∨ v.1.2=nextCol a ∨ v.1.2=nextCol (nextCol a) := by
  cases mode <;> simp [detourPath,detourArcs,Walk.verts,InteriorWall.subdivision,PathSubdivision.pattern,
    P.seam_ends,split_ends,ring_ends,ha,next_downward] at hv <;> rcases v with ⟨⟨r,i⟩,t⟩ <;>
    simp only [Prod.mk.injEq] at hv <;> aesop

theorem straight_visits (W : InteriorWall D w) (j : Col w) (hj : downward j=d)
    {v : Nail w} (hv : v ∈ (P.straightPath W j hj).toWalk.verts) : v.1.2=j := by
  simp [straightPath,Walk.verts,InteriorWall.subdivision,PathSubdivision.pattern,P.seam_ends,split_ends,hj] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rfl

def detourGain (W : InteriorWall D w) (φ : V → G) (a : Col w) (m : Detour) : G :=
  segmentGain W φ (.ring (match m with | .early => P.r | _ => P.s) a) +
  segmentGain W φ (.ring (match m with | .late => P.s | _ => P.r) (nextCol a))

theorem detourFlow [Fintype V] [Fintype E] (W : InteriorWall D w) {c h φ}
    (hp : SpokePrefixes W c h φ) (hr : inRows c h P.r.val) (hs : inRows c h P.s.val)
    (a : Col w) (ha : downward a=d) (X : Finset (Col w)) (hx : ∀ i∈X, downward i=d)
    (hex : ∀ i∈X, i≠a ∧ i≠nextCol a ∧ i≠nextCol (nextCol a)) (m : Detour) :
    ∃ F : BandFlow W P.both.low 2 (atNails W P.r false (insert a X))
        (atNails W P.s true (insert (nextCol (nextCol a)) X)),
      F.wires.gain+nailSum W φ P.r false (insert a X)-nailSum W φ P.s true (insert (nextCol (nextCol a)) X) =
        P.detourGain W φ a m := by
  classical
  let f := X.equivFin.symm
  let p := P.detourPath W a ha m
  let q (i : Fin X.card) := P.straightPath W (f i).val (hx _ (f i).property)
  have dp (i : Fin X.card) : p.toWalk.verts.Disjoint (q i).toWalk.verts := by
    intro v hv hv'
    have h := P.detour_visits W a ha m hv
    have h' := P.straight_visits W _ _ hv'
    rw [h'] at h
    have ex := hex _ (f i).property
    exact h.elim ex.1 (fun h ↦ h.elim ex.2.1 ex.2.2)
  let L : ArcLinkage W.subdivision.pattern (X.card+1) := ⟨Fin.cons p q,by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact dp _
    · exact (dp _).symm
    · rename_i i j
      intro v hv hv'
      exact hij (congrArg Fin.succ (f.injective (Subtype.ext
        ((P.straight_visits W _ (hx _ (f i).property) hv).symm.trans (P.straight_visits W _ (hx _ (f j).property) hv')))))⟩
  have img (r : Fin w) (t : Bool) (j : Col w) :
      Finset.univ.image (Fin.cons ((r,j),t) (fun i ↦ ((r,(f i).val),t))) = nailSet r t (insert j X) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      cases i using Fin.cases with
      | zero => exact Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
      | succ i => exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (f i).property)
    · intro hv
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (X.card+1)))
      · exact Finset.mem_image.mpr ⟨(f.symm ⟨k,hk⟩).succ,Finset.mem_univ _,by simp⟩
  have fst : L.starts = nailSet P.r false (insert a X) := by
    rw [←img]; ext v; simp only [ArcLinkage.starts,Finset.mem_image,Finset.mem_univ,true_and];
    apply exists_congr; intro i; cases i using Fin.cases <;> rfl
  have lst : L.ends = nailSet P.s true (insert (nextCol (nextCol a)) X) := by
    rw [←img]; ext v; simp only [ArcLinkage.ends,Finset.mem_image,Finset.mem_univ,true_and];
    apply exists_congr; intro i; cases i using Fin.cases <;> rfl
  have hd : Disjoint L.starts L.ends := by
    rw [fst,lst]; refine Finset.disjoint_left.mpr fun v ha hb ↦ ?_
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hb
    exact Bool.false_ne_true (congrArg Prod.snd he).symm
  obtain ⟨F,hF⟩ := expand_band_linkage W L hd (b := P.both.low) (n := 2) (by
    intro i e he
    have hgap := P.gap_core P.rows.1 P.rows.2
    cases i using Fin.cases with
    | zero =>
      change e∈P.detourArcs a m at he
      cases m <;> simp only [detourArcs,List.mem_cons,List.not_mem_nil,or_false] at he <;>
        repeat' first | (rcases he with rfl | he) | (subst e)
      all_goals first | exact P.rows.1 | exact P.rows.2 | exact hgap _
    | succ i =>
      change e∈[Segment.split P.r _,.spoke P.gap _,.split P.s _] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      exacts [P.rows.1,hgap _,P.rows.2])
  have st := F.starts.trans ((congrArg (Finset.image W.nail) fst).trans (nailSet_image ..))
  have en := F.ends.trans ((congrArg (Finset.image W.nail) lst).trans (nailSet_image ..))
  refine ⟨⟨F.wires,F.inside,F.ranked,st,en⟩,?_⟩
  have sw := switch_linkage W L hd φ
  rw [fst,lst,←hF] at sw
  change F.wires.gain + _ - _ = _
  rw [←show _=F.wires.gain+nailSum W φ P.r false (insert a X)-
      nailSum W φ P.s true (insert (nextCol (nextCol a)) X) from sw,Fin.sum_univ_succ]
  have r0 (j) := spokeGain_zero W hp (.split P.r j) hr rfl
  have s0 (j) := spokeGain_zero W hp (.split P.s j) hs rfl
  have g0 (j) := spokeGain_zero W hp (.spoke P.gap j) (P.gap_core hr hs j) (by rw [P.seam_ends]; split <;> rfl)
  have each (i : Fin X.card) : ((L.path i.succ).arcs.map (segmentGain W φ)).sum=0 := by
    change ([Segment.split P.r _,.spoke P.gap _,.split P.s _].map (segmentGain W φ)).sum=0
    simp [r0,s0,g0]
  simp only [each,Finset.sum_const_zero,add_zero]
  change ((P.detourArcs a m).map _).sum=_
  cases m <;> simp [detourArcs,detourGain,r0,s0,g0]

end RowPair
def BandFlow.reindex [Fintype E] {W : InteriorWall D w} {b n b' n' : ℕ} {J I J' I' : Finset V}
    (F : BandFlow W b n J I) (hb : b=b') (hn : n=n') (hj : J=J') (hi : I=I') : BandFlow W b' n' J' I' :=
  ⟨F.wires,by rw [←hb,←hn]; exact F.inside,F.ranked,F.starts.trans hj,F.ends.trans hi⟩

theorem BandFlow.realizes [Fintype E] [Fintype V] {W : InteriorWall D w} {b n} {J I : Finset V}
    (F : BandFlow W b n J I) : F.wires.gain∈linkageTotals (onArcs D (bandArcs W b n)) J I := by
  simpa only [F.starts,F.ends] using F.wires.linkageIn F.inside F.ranked

namespace Zone
variable {d : Bool} (Z Y : Zone w d)
theorem eq_of_endpoints (ho : Z.offset=Y.offset) (hh : Z.height=Y.height) : Z=Y := by
  cases Z; cases Y; congr

theorem concat_last (adj : Z.offset+Z.height=Y.offset) : (Z.concat Y adj).lastRow=Y.lastRow := by
  apply Fin.ext
  cases d <;> simp [concat,lastRow] <;> omega

def ofPhysical (d : Bool) (b n : ℕ) (hn : 0<n) (hb : b+n≤w) : Zone w d :=
  ⟨if d then b else w-(b+n),n,hn,by split <;> omega⟩

theorem low_physical (d : Bool) (b n : ℕ) (hn : 0<n) (hb : b+n≤w) :
    (ofPhysical d b n hn hb).low=b := by cases d <;> simp [low,ofPhysical] <;> omega

theorem forwardFlow [Fintype V] [Fintype E] (W : InteriorWall D w) {A B : Finset (Col w)}
    (ha : ∀ j∈A, downward j=d) (hb : ∀ j∈B,downward j=d) (hc : A.card=B.card) (hs : A.card≤Z.height) :
    Nonempty (BandFlow W Z.low Z.height (atNails W Z.firstRow false A) (atNails W Z.lastRow true B)) := by
  apply zoneFlow W Z
  · rw [←show ports W Z.low Z.height false A = atNails W Z.firstRow false A from Z.port_eq W A ha false]
    exact ports_mono W _ _ _ (Finset.subset_univ _)
  · rw [←show ports W Z.low Z.height true B = atNails W Z.lastRow true B from Z.port_eq W B hb true]
    exact ports_mono W _ _ _ (Finset.subset_univ _)
  · simpa [atNails_card] using hc
  · simpa [atNails_card] using hs

theorem transit [Fintype E] (W : InteriorWall D w) (adj : Z.offset+Z.height=Y.offset)
    (C : Finset (Col w)) (hd : ∀ j∈C,downward j=d) {J I : Finset V}
    (P : BandFlow W Z.low Z.height J (atNails W Z.lastRow true C))
    (Q : BandFlow W Y.low Y.height (atNails W Y.firstRow false C) I) :
    ∃ F : BandFlow W (Z.concat Y adj).low (Z.height+Y.height) J I,
      F.wires.gain=P.wires.gain+Z.seamGain W Y adj C+Q.wires.gain := by
  obtain ⟨F,hF⟩ := Z.joinFlows W Y adj C hd P Q (Finset.Subset.refl _) (Finset.Subset.refl _)
  exact ⟨F.reindex rfl rfl (by simp) (by simp),hF⟩

end Zone

theorem differences_neg {Λ : Set G} {g : G} (hg : g∈totalDifferences Λ) : -g∈totalDifferences Λ := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hg
  exact ⟨b,hb,a,ha,neg_sub ..⟩

namespace RowPair
variable {d : Bool} (P : RowPair w d)
theorem both_last : P.both.lastRow=P.s := (P.left.concat_last P.right rfl).trans P.last_right

/-- Equal-terminal comparisons on two adjacent core rows extend through
the same two buffers and the same sets of bridging spokes. -/
theorem extendComparison [Fintype V] [Fintype E] (W : InteriorWall D w) {b l h : ℕ}
    (hb : b+blockHeight l h ≤ w) (h₁ : inRows (b+l) h P.r.val) (h₂ : inRows (b+l) h P.s.val)
    (C A B : Finset (Col w)) (hc : ∀ j∈C,downward j=d) (ha : ∀ j∈A,downward j=d)
    (hd : ∀ j∈B,downward j=d) (hn : C.Nonempty) (hsize : C.card≤l)
    (hA : A.card=C.card) (hB : B.card=C.card)
    (L R : BandFlow W P.both.low 2 (atNails W P.r false A) (atNails W P.s true B)) :
    L.wires.gain-R.wires.gain ∈ totalDifferences (linkageTotals (onArcs D (bandArcs W b (blockHeight l h)))
      (ports W b (blockHeight l h) false C) (ports W b (blockHeight l h) true C)) := by
  let n := blockHeight l h
  have hl := hn.card_pos
  have hn' : 0<n := by dsimp [n,blockHeight]; omega
  let Whole := Zone.ofPhysical d b n hn' hb
  have hwb : b+(l+h+l) ≤ w := hb
  have lo : Whole.offset+l≤P.offset := by
    have := P.fits
    change (if d then b else w-(b+(l+h+l)))+l ≤ P.offset
    cases d <;> simp [r,s,left,right,Zone.firstRow,inRows] at h₁ h₂ ⊢ <;> omega
  have hi : P.offset+2+l≤Whole.offset+n := by
    have := P.fits
    change P.offset+2+l ≤ (if d then b else w-(b+(l+h+l)))+(l+h+l)
    cases d <;> simp [r,s,left,right,Zone.firstRow,inRows] at h₁ h₂ ⊢ <;> omega
  have fit : Whole.offset+n≤w := Whole.fits
  let Z : Zone w d := ⟨Whole.offset,P.offset-Whole.offset,by omega,by omega⟩
  let Y : Zone w d := ⟨P.offset+2,(Whole.offset+n)-(P.offset+2),by omega,by omega⟩
  have adj : Z.offset+Z.height=P.both.offset := by change Whole.offset+(P.offset-Whole.offset)=P.offset; omega
  let ZP := Z.concat P.both adj
  have adj' : ZP.offset+ZP.height=Y.offset := by change Whole.offset+((P.offset-Whole.offset)+(1+1))=P.offset+2; omega
  let all := ZP.concat Y adj'
  have eq : all=Whole := by
    have hh : all.height=Whole.height := by
      change (P.offset-Whole.offset+(1+1))+(Whole.offset+n-(P.offset+2))=n
      omega
    exact all.eq_of_endpoints Whole rfl hh
  obtain ⟨F⟩ := Z.forwardFlow W hc ha hA.symm (by change C.card≤P.offset-Whole.offset; omega)
  obtain ⟨G⟩ := Y.forwardFlow W hd hc hB (by change B.card≤Whole.offset+n-(P.offset+2); omega)
  let seam₁ := Z.seamGain W P.both adj A
  let seam₂ := ZP.seamGain W Y adj' B
  have one (T : BandFlow W P.both.low 2 (atNails W P.r false A) (atNails W P.s true B)) :
      F.wires.gain+seam₁+T.wires.gain+seam₂+G.wires.gain ∈ linkageTotals (onArcs D (bandArcs W b n))
        (ports W b n false C) (ports W b n true C) := by
    let T' := T.reindex rfl (show 2=P.both.height from rfl)
      (show atNails W P.r false A=atNails W P.both.firstRow false A from rfl)
      (show atNails W P.s true B=atNails W P.both.lastRow true B by rw [P.both_last])
    obtain ⟨U,hU⟩ := Z.transit P.both W adj A ha F T'
    let U' := U.reindex rfl (show Z.height+P.both.height=ZP.height from rfl) rfl
      (show atNails W P.both.lastRow true B=atNails W ZP.lastRow true B by rw [Z.concat_last])
    obtain ⟨H,hH⟩ := ZP.transit Y W adj' B hd U' G
    have hlo : all.low=b := eq ▸ Zone.low_physical d b n hn' hb
    have hhead : all.firstRow=Z.firstRow := rfl
    have htail : all.lastRow=Y.lastRow := ZP.concat_last Y adj'
    have step (t : Bool) := all.port_eq W C hc t
    rw [hlo,show all.height=n from congrArg Zone.height eq,hhead,htail] at step
    let H' := H.reindex hlo (congrArg Zone.height eq) (step false).symm (step true).symm
    have hgain : H'.wires.gain=F.wires.gain+seam₁+T.wires.gain+seam₂+G.wires.gain := by
      change H.wires.gain=_
      change H.wires.gain=U.wires.gain+seam₂+G.wires.gain at hH
      rw [hH,hU]; rfl
    exact hgain ▸ H'.realizes
  exact ⟨_,one L,_,one R,by abel⟩

end RowPair
def parityCol (d : Bool) (i : Fin w) : Col w := ⟨2*i.val+(!d).toNat,by cases d <;> simp <;> omega⟩

theorem parityCol_inj (d : Bool) : Function.Injective (parityCol (w := w) d) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [parityCol] at h'
  exact Fin.ext (by omega)

theorem parityCol_downward (d : Bool) (i : Fin w) : downward (parityCol d i)=d := by
  cases d <;> simp [downward,parityCol]

theorem spare_columns (d : Bool) (t : ℕ) (a : Col w) (h : t+3≤w) :
    ∃ X : Finset (Col w), X.card=t ∧ (∀ j∈X,downward j=d) ∧
    (∀ j∈X, j≠a ∧ j≠nextCol a ∧ j≠nextCol (nextCol a)) := by
  classical
  let A := Finset.univ.image (parityCol (w := w) d)
  let B : Finset (Col w) := {a,nextCol a,nextCol (nextCol a)}
  have hc : A.card=w := by simp [A,Finset.card_image_of_injective _ (parityCol_inj _)]
  have hb : B.card≤3 := Finset.card_le_three
  have hcard := Finset.le_card_sdiff B A
  obtain ⟨X,hX,hc'⟩ := Finset.exists_subset_card_eq (s := A \ B) (n := t) (by omega)
  refine ⟨X,hc',?_,?_⟩
  · intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (hX hj)).1
    exact parityCol_downward _ _
  · intro j hj; simpa [B] using (Finset.mem_sdiff.mp (hX hj)).2

namespace RowPair
variable {d : Bool} (P : RowPair w d)
def ofGap (d : Bool) (t : RowGap w) : RowPair w d :=
  ⟨if d then t.val.val else w-2-t.val.val,by have := t.property; split <;> omega⟩

theorem ofGap_rows (d : Bool) (t : RowGap w) :
    (ofGap d t).r=(if d then t.val else nextRow t) ∧ (ofGap d t).s=(if d then nextRow t else t.val) := by
  have := t.property
  cases d <;> simp [ofGap,r,s,left,right,Zone.firstRow,nextRow,Fin.ext_iff] <;> omega

theorem face [Fintype E] [Fintype V] (W : InteriorWall D w) {c h b l φ}
    (hc : c=b+l) (hb : b+blockHeight l h≤w) (hp : SpokePrefixes W c h φ)
    (hr : inRows c h P.r.val) (hs : inRows c h P.s.val)
    (C : Finset (Col w)) (hn : C.Nonempty) (hd : ∀ j∈C, downward j=d) (hl : C.card≤l)
    (hw : C.card+3≤w) (j : Col w) :
    segmentGain W φ (.ring P.r j)-segmentGain W φ (.ring P.s j) ∈
    totalDifferences (linkageTotals (onArcs D (bandArcs W b (blockHeight l h)))
      (ports W b (blockHeight l h) false C) (ports W b (blockHeight l h) true C)) := by
  classical
  obtain ⟨a,ha,hj⟩ : ∃ a, downward a=d ∧ (j=a ∨ j=nextCol a) := by
    by_cases hj : downward j=d
    · exact ⟨j,hj,Or.inl rfl⟩
    · obtain ⟨a,he⟩ := (finRotate (2*w)).surjective j
      change nextCol a=j at he
      refine ⟨a,?_,Or.inr he.symm⟩
      rw [←he,next_downward] at hj
      cases d <;> cases h : downward a <;> simp_all
  obtain ⟨X,hcard,hX,hex⟩ := spare_columns d (C.card-1) a (by omega)
  let A := insert a X
  let z := nextCol (nextCol a)
  let B := insert z X
  have hz : downward z=d := by simp [z,next_downward,ha]
  have hA : A.card=C.card := by
    rw [show A=insert a X from rfl,Finset.card_insert_of_notMem (fun H ↦ (hex _ H).1 rfl),hcard]
    have := hn.card_pos; omega
  have hB : B.card=C.card := by
    rw [show B=insert z X from rfl,Finset.card_insert_of_notMem (fun H ↦ (hex _ H).2.2 rfl),hcard]
    have := hn.card_pos; omega
  have hf {k : Col w} (hk : downward k=d) : ∀ j∈insert k X, downward j=d := by
    intro j h; exact (Finset.mem_insert.mp h).elim (fun he ↦ he ▸ hk) (hX j)
  let Δ := totalDifferences (linkageTotals (onArcs D (bandArcs W b (blockHeight l h)))
      (ports W b (blockHeight l h) false C) (ports W b (blockHeight l h) true C))
  have diff (u v : Detour) : P.detourGain W φ a u - P.detourGain W φ a v ∈ Δ := by
    obtain ⟨U,hU⟩ := P.detourFlow W hp hr hs a ha X hX hex u
    obtain ⟨V,hV⟩ := P.detourFlow W hp hr hs a ha X hX hex v
    have hm := P.extendComparison W hb (hc ▸ hr) (hc ▸ hs) C A B hd (hf ha) (hf hz) hn hl hA hB U V
    have he : P.detourGain W φ a u-P.detourGain W φ a v=U.wires.gain-V.wires.gain := by
      rw [←hU,←hV]; abel
    exact he ▸ hm
  rcases hj with rfl | rfl
  · simpa [detourGain] using diff .early .mixed
  · simpa [detourGain] using diff .mixed .late

end RowPair

theorem blockLaw [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w) (K : AddSubgroup G)
    (h : ℕ) (hh : 2≤h) (room : 2*(Fintype.card (G ⧸ K)-1)+5 ≤ w)
    (hk : ∀ e∈wallArcs W,D.gain e∈K) : BlockLaw W K h := by
  classical
  let l := Fintype.card (G ⧸ K)-1
  let n := blockHeight l h
  unfold BlockLaw
  dsimp only
  intro b hb gen d C hn hl sp
  let c := b+l
  change b+n≤w at hb
  change C.card≤l at hl
  change 2*l+5≤w at room
  have hfit : c+h≤w := by dsimp [n,blockHeight] at hb; dsimp [c]; omega
  obtain ⟨φ,hp⟩ := prefixLaw W c h (by omega) hfit
  let Δ := totalDifferences (linkageTotals (onArcs D (bandArcs W b n)) (ports W b n false C) (ports W b n true C))
  let U := AddSubgroup.closure Δ
  have face (t : RowGap w) (ht : inRows c h t.val.val) (hs : inRows c h (nextRow t).val) (j : Col w) :
      segmentGain W φ (.ring t.val j)-segmentGain W φ (.ring (nextRow t) j)∈Δ := by
    let P := RowPair.ofGap d t
    obtain ⟨h₁,h₂⟩ := RowPair.ofGap_rows d t
    have ha : inRows c h P.r.val := by rw [h₁]; split <;> assumption
    have hz : inRows c h P.s.val := by rw [h₂]; split <;> assumption
    have hf := P.face W (l := l) (b := b) rfl hb hp ha hz C hn sp.1 hl (by omega) j
    rw [h₁,h₂] at hf
    cases d
    · simpa using differences_neg hf
    · exact hf
  let P : RowPair w d := ⟨if d then c else w-(c+h),by split <;> omega⟩
  have h₁ : P.r.val=(if d then c else c+h-1) := by
    cases d <;> simp [P,RowPair.r,RowPair.left,Zone.firstRow] <;> omega
  have h₂ : P.s.val=(if d then c+1 else c+h-2) := by
    cases d <;> simp [P,RowPair.s,RowPair.right,Zone.firstRow] <;> omega
  have hr : inRows c h P.r.val := by rw [h₁]; unfold inRows; split <;> omega
  have hs : inRows c h P.s.val := by rw [h₂]; unfold inRows; split <;> omega
  obtain ⟨L,R,hp'⟩ := P.pole W hp hr hs C hn sp
  have ht : turnGain W φ C P.r P.s∈Δ := hp' ▸ P.extendComparison W hb hr hs C C C sp.1 sp.1 sp.1 hn hl rfl rfl L R
  obtain ⟨rows,cy⟩ := core_generation_le W U c h (by omega) hfit φ hp C P.r P.s hr hs
    (fun t ht hs j ↦ AddSubgroup.subset_closure (face t ht hs j)) (AddSubgroup.subset_closure ht)
  refine ⟨φ,hp,face,?_,rows,le_antisymm (block_upper_bound W K hk ..) (gen.ge.trans cy)⟩
  intro r s hr hs
  rw [Fin.ext (hr.trans h₁.symm),Fin.ext (hs.trans h₂.symm)]
  exact ht

theorem BandPiece.gain_mem [Fintype E] {W : InteriorWall D w} {b n J I}
    (F : BandPiece W b n J I) {K : AddSubgroup G} (hk : ∀ e∈wallArcs W,D.gain e∈K) : F.wires.gain∈K :=
  K.sum_mem fun _ he ↦ hk _ (band_subset_wall W b n (F.inside he))

theorem BandPiece.realizes [Fintype E] [Fintype V] {W : InteriorWall D w} {b n J I}
    (F : BandPiece W b n J I) (hc : I.card=J.card) :
    ∃ H : PathCycleFamily (onArcs D (bandArcs W b n)) I.card,
      H.linkage.starts=J ∧ H.linkage.ends=I ∧ H.totalGain=F.wires.gain := by
  obtain ⟨H,hs,ht,hg,_⟩ := F.wires.familyIn F.inside
  let Good (k : ℕ) := ∃ U : PathCycleFamily (onArcs D (bandArcs W b n)) k,
    U.linkage.starts=J ∧ U.linkage.ends=I ∧ U.totalGain=F.wires.gain
  have count := hc.trans (congrArg Finset.card F.starts.symm)
  exact (congrArg Good count).mpr ⟨H,hs.trans F.starts,ht.trans F.ends,hg⟩

def Wiring.empty (D : GainMultidigraph V E G) : Wiring D := ⟨∅,by simp,by simp⟩

def BandPiece.empty [Fintype E] (W : InteriorWall D w) (b n : ℕ) : BandPiece W b n ∅ ∅ :=
  ⟨Wiring.empty D,Finset.empty_subset _,by simp [Wiring.empty,Wiring.sources,Wiring.tails,Wiring.heads],
   by simp [Wiring.empty,Wiring.sinks,Wiring.tails,Wiring.heads]⟩

def Wiring.ofCycle (C : SimpleCycle D) : Wiring D := by
  have h := follows_vertices C.follows
  rw [C.closed] at h
  have hd : (C.arcs.map D.tail).Perm (C.arcs.map D.head) := List.Perm.cons_inv (a := C.start)
    (List.IsRotated.cons_append_singleton.perm.trans (List.Perm.of_eq h))
  exact ⟨C.arcs.toFinset,fun _ ha _ hb ↦ List.inj_on_of_nodup_map C.nodupVerts (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb),
    fun _ ha _ hb ↦ List.inj_on_of_nodup_map (hd.nodup_iff.mp C.nodupVerts) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)⟩

theorem Wiring.ofCycle_spec (C : SimpleCycle D) : (Wiring.ofCycle C).tails=(Wiring.ofCycle C).heads ∧
    (Wiring.ofCycle C).gain=C.gain := by
  have h := follows_vertices C.follows
  rw [C.closed] at h
  have hd : (C.arcs.map D.tail).Perm (C.arcs.map D.head) := List.Perm.cons_inv (a := C.start)
    (List.IsRotated.cons_append_singleton.perm.trans (List.Perm.of_eq h))
  refine ⟨?_,List.sum_toFinset _ (C.nodupVerts.of_map _)⟩
  ext x
  simpa [Wiring.tails,Wiring.heads,Wiring.ofCycle] using hd.mem_iff (a := x)

theorem single_cycle_piece [Fintype E] (W : InteriorWall D w) (b n c h : ℕ)
    (hsub : bandArcs W c h ⊆ bandArcs W b n) (C : SimpleCycle (onArcs D (bandArcs W c h))) :
    ∃ F : BandPiece W b n ∅ ∅, F.wires.gain=C.gain := by
  let f : ArcRelabel (onArcs D (bandArcs W c h)) D := ⟨Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let T := Wiring.ofCycle C
  obtain ⟨hs,ht⟩ := Wiring.ofCycle_spec C
  change T.tails=T.heads at hs
  refine ⟨⟨T.map f,?_,?_,?_⟩,(T.map_gain f (AddMonoidHom.id G) (fun _ ↦ rfl)).trans ht⟩
  · intro e he; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he; exact hsub a.property
  · simp only [Wiring.sources,Wiring.map_tails,Wiring.map_heads,hs,Finset.sdiff_self]
  · simp only [Wiring.sinks,Wiring.map_tails,Wiring.map_heads,hs,Finset.sdiff_self]

/-- Apply the approved finite-group sumset theorem in the subgroup. -/
theorem subgroup_sumset [Fintype G] (K : AddSubgroup G)
    (S : Fin (Fintype.card K-1) → Set G) (hn : ∀ i,(S i).Nonempty)
    (hin : ∀ i, S i ⊆ K) (gen : ∀ i, K ≤ AddSubgroup.closure (totalDifferences (S i)))
    (g : G) (hg : g∈K) :
    ∃ f : Fin (Fintype.card K-1) → G, (∀ i, f i∈S i) ∧ ∑ i,f i=g := by
  classical
  let T i : Finset K := Finset.univ.filter fun x ↦ x.val∈S i
  have mem (i) (x : K) : x∈T i ↔ x.val∈S i := by simp [T]
  have step (i) : (T i).Nonempty ∧ GeneratesByDifferences (T i) := by
    obtain ⟨a,ha⟩ := hn i
    refine ⟨⟨⟨a,hin i ha⟩,(mem i _).mpr ha⟩,?_⟩
    let U := AddSubgroup.closure {z : K | ∃ x∈T i,∃ y∈T i,z=x-y}
    have incl : K ≤ U.map K.subtype := (gen i).trans ((AddSubgroup.closure_le _).mpr (by
      rintro z ⟨x,hx,y,hy,rfl⟩
      let a : K := ⟨x,hin i hx⟩
      let b : K := ⟨y,hin i hy⟩
      exact ⟨a-b,AddSubgroup.subset_closure ⟨a,(mem _ _).mpr hx,b,(mem _ _).mpr hy,rfl⟩,rfl⟩))
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨a,ha,he⟩ := incl x.property
    exact (Subtype.ext he : a=x) ▸ ha
  obtain ⟨f,hf,he⟩ := (sumsetLaw K).2 T step ⟨g,hg⟩
  refine ⟨fun i ↦ (f i).val,fun i ↦ (mem _ _).mp (hf i),?_⟩
  exact (map_sum K.subtype _ _).symm.trans (congrArg K.subtype he)

def pieceGains [Fintype E] (W : InteriorWall D w) {d : Bool} (Z : Zone w d) (C : Finset (Col w)) : Set G :=
  {g | ∃ F : BandPiece W Z.low Z.height (atNails W Z.firstRow false C) (atNails W Z.lastRow true C),
    F.wires.gain=g}

theorem core_subset [Fintype E] (W : InteriorWall D w) (b l h : ℕ) :
    bandArcs W (b+l) h ⊆ bandArcs W b (blockHeight l h) := by
  intro e he
  obtain ⟨s,hs,hi⟩ := (mem_bandArcs W).mp he
  refine (mem_bandArcs W).mpr ⟨s,?_,hi⟩
  cases s <;> simp [Segment.inBand,inRows,blockHeight] at * <;> omega

def columns (w : ℕ) (d : Bool) : Finset (Col w) := Finset.univ.filter fun j ↦ downward j=d

theorem columns_spec {d : Bool} {j : Col w} : j∈columns w d ↔ downward j=d := by simp [columns]

theorem spaced_columns (d : Bool) (k : ℕ) (hw : 2*k+2≤w) :
    ∃ C : Finset (Col w), C.card=k ∧ Spaced d C := by
  classical
  let f (i : Fin k) : Col w := ⟨4*i.val+(!d).toNat,by cases d <;> simp <;> omega⟩
  have hd (i) : downward (f i)=d := by cases d <;> simp [f,downward] <;> omega
  have inj : Function.Injective f := by
    intro i j he; have h := congrArg Fin.val he
    change 4*i.val+(!d).toNat=4*j.val+(!d).toNat at h; exact Fin.ext (by omega)
  refine ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ inj],?_,?_⟩
  · intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj; exact hd i
  · intro a ha j hj _ t ht ht'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i',_,rfl⟩ := Finset.mem_image.mp hj
    change (4*i.val+(!d).toNat+t)%(2*w)≠4*i'.val+(!d).toNat
    have hz : (!d).toNat≤1 := by cases d <;> decide
    rw [Nat.mod_eq_of_lt (by omega)]; omega

def portPart [Fintype V] (W : InteriorWall D w) (S : Finset V) (t d : Bool) : Finset V :=
  S.filter fun x ↦ ∃ (r : Fin w) (j : Col w), downward j=d ∧ x=W.nail ((r,j),t)

theorem portPart_sub [Fintype V] (W : InteriorWall D w) {S : Finset V} {t b n}
    (hS : S⊆ports W b n t Finset.univ) (d : Bool) : portPart W S t d ⊆ ports W b n t (columns w d) := by
  intro x hx
  obtain ⟨hx,r,j,hj,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨r',j',_,hr,he'⟩ := (Finset.mem_filter.mp (hS hx)).2
  have h := W.nail.injective (he.symm.trans he')
  have h' : j=j' := congrArg (·.1.2) h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r',j',columns_spec.mpr (h' ▸ hj),hr,he'⟩

theorem portPart_partition [Fintype V] (W : InteriorWall D w) {S : Finset V} {t b n}
    (hS : S⊆ports W b n t Finset.univ) (d : Bool) :
    Disjoint (portPart W S t d) (portPart W S t (!d)) ∧ portPart W S t d ∪ portPart W S t (!d)=S := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hv₁ hv₂
    obtain ⟨_,r,j,h₁,e₁⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_,s,k,h₂,e₂⟩ := Finset.mem_filter.mp hv₂
    have hc : j=k := congrArg (·.1.2) (W.nail.injective (e₁.symm.trans e₂))
    rw [hc,h₂] at h₁; cases d <;> contradiction
  · ext x
    constructor
    · exact fun h ↦ (Finset.mem_union.mp h).elim (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
    · intro hx
      obtain ⟨r,j,_,_,e⟩ := (Finset.mem_filter.mp (hS hx)).2
      by_cases hj : downward j=d
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,r,j,hj,e⟩)
      · have hj' : downward j = !d := by cases h : downward j <;> cases d <;> simp_all
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,r,j,hj',e⟩)

theorem reverse_part_disjoint [Fintype V] (W : InteriorWall D w) (S : Finset V) (t d : Bool)
    (C : Finset (Col w)) (hd : ∀ j∈C,downward j=d) (r : Fin w) :
    Disjoint (portPart W S t (!d)) (atNails W r t C) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨_,s,k,hk,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have heq : j=k := congrArg (·.1.2) (W.nail.injective he)
  have h := (hd _ hj).symm.trans (heq ▸ hk); cases d <;> contradiction

theorem Zone.reverse_ports [Fintype V] {d : Bool} (Z : Zone w d) (W : InteriorWall D w)
    (t : Bool) : ports W Z.low Z.height t (columns w (!d)) =
      atNails W (if t then Z.firstRow else Z.lastRow) t (columns w (!d)) := by
  have hr (j : Col w) (hj : j∈columns w (!d)) :
      (if downward j=t then Z.low+Z.height-1 else Z.low)=(if t then Z.firstRow else Z.lastRow).val := by
    have h := columns_spec.mp hj
    have := Z.fits; have := Z.pos
    rw [h]; cases d <;> cases t <;> simp [Zone.low,Zone.firstRow,Zone.lastRow] <;> omega
  ext x
  constructor
  · intro hx; obtain ⟨r,j,hj,he,rfl⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨j,hj,by rw [Fin.ext (he.trans (hr _ hj))]⟩
  · intro hx; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,j,hj,(hr _ hj).symm,rfl⟩

/-- The two outside routing zones and the equal-height core blocks between them. -/
structure ReturnLayout (w : ℕ) (d : Bool) where
  offset : ℕ
  buffer : ℕ
  size : ℕ
  count : ℕ
  buffer_pos : 0<buffer
  size_pos : 0<size
  fits : offset+(buffer+count*size+buffer)≤w

namespace ReturnLayout
variable {d : Bool} (L : ReturnLayout w d)

def whole : Zone w d := ⟨L.offset,L.buffer+L.count*L.size+L.buffer,by have := L.buffer_pos; omega,L.fits⟩
def pre (i : ℕ) (hi : i≤L.count) : Zone w d :=
  ⟨L.offset,L.buffer+i*L.size,by have := L.buffer_pos; omega,by
    have := Nat.mul_le_mul_right L.size hi; have := L.fits; omega⟩
def block (i : Fin L.count) : Zone w d :=
  ⟨L.offset+L.buffer+i.val*L.size,L.size,L.size_pos,by
    have h := Nat.mul_le_mul_right L.size i.isLt
    rw [Nat.succ_mul] at h
    have := L.fits; omega⟩
def last : Zone w d :=
  ⟨L.offset+L.buffer+L.count*L.size,L.buffer,L.buffer_pos,by have := L.fits; omega⟩

theorem last_last : L.last.lastRow=L.whole.lastRow := by
  apply Fin.ext; cases d <;> simp [last,whole,Zone.lastRow,Nat.add_assoc]
theorem adjoining (i : Fin L.count) : (L.pre i i.isLt.le).offset+(L.pre i i.isLt.le).height=(L.block i).offset := by
  simp [pre,block,Nat.add_assoc]
theorem concat_block (i : Fin L.count) :
    (L.pre i i.isLt.le).concat (L.block i) (L.adjoining i) = L.pre (i.val+1) i.isLt := by
  apply Zone.eq_of_endpoints
  · rfl
  · simp [pre,block,Zone.concat,Nat.succ_mul,Nat.add_assoc]
theorem adjoining_last : (L.pre L.count le_rfl).offset+(L.pre L.count le_rfl).height=L.last.offset := by
  simp [pre,last,Nat.add_assoc]
theorem concat_last : (L.pre L.count le_rfl).concat L.last L.adjoining_last=L.whole := by
  exact Zone.eq_of_endpoints _ _ rfl rfl

private theorem eq_sdiff {S T : Finset V} (hd : Disjoint S T) : (S∪T) \ T=S := by
  ext x
  have hz : x∈S → x∈T → False := fun ha hb ↦ Finset.disjoint_left.mp hd ha hb
  simp only [Finset.mem_sdiff,Finset.mem_union]; tauto

/-- Fold the individual block choices. All seams have fixed gains, so the
only variable term is the sum of the selected block gains. -/
theorem assemble [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w) (K : AddSubgroup G)
    (hk : ∀ e∈wallArcs W,D.gain e∈K) (hcount : L.count=Fintype.card K-1)
    (C : Finset (Col w)) (hd : ∀ j∈C, downward j=d) (J₁ I₁ J₂ I₂ : Finset V)
    (sepI : ∀ r,Disjoint I₁ (atNails W r true C)) (sepJ : ∀ r, Disjoint J₂ (atNails W r false C))
    (A : BandPiece W (L.pre 0 (Nat.zero_le _)).low (L.pre 0 (Nat.zero_le _)).height J₁
      (I₁ ∪ atNails W (L.pre 0 (Nat.zero_le _)).lastRow true C))
    (B : BandPiece W L.last.low L.last.height (J₂ ∪ atNails W L.last.firstRow false C) I₂)
    (summands : ∀ i, (pieceGains W (L.block i) C).Nonempty ∧ pieceGains W (L.block i) C ⊆ K ∧
      K ≤ AddSubgroup.closure (totalDifferences (pieceGains W (L.block i) C)))
    (g : G) (hg : g∈K) :
    ∃ F : BandPiece W L.whole.low L.whole.height (J₁∪J₂) (I₂∪I₁), F.wires.gain=g := by
  classical
  let Pieces := (i : Fin L.count) → BandPiece W (L.block i).low (L.block i).height
    (atNails W (L.block i).firstRow false C) (atNails W (L.block i).lastRow true C)
  have fold (k : ℕ) (hk' : k≤L.count) : ∃ q∈K, ∀ T : Pieces, ∃ F : BandPiece W
      (L.pre k hk').low (L.pre k hk').height J₁ (I₁ ∪ atNails W (L.pre k hk').lastRow true C),
      F.wires.gain=q+∑ i : Fin k, (T ⟨i.val,i.isLt.trans_le hk'⟩).wires.gain := by
    induction k with
    | zero => exact ⟨A.wires.gain,A.gain_mem hk,fun _ ↦ ⟨A,by simp⟩⟩
    | succ k ih =>
      let i : Fin L.count := ⟨k,hk'⟩
      let Z := L.pre k (Nat.le_of_lt hk')
      let Y := L.block i
      have adj : Z.offset+Z.height=Y.offset := L.adjoining i
      let z := Z.seamGain W Y adj C
      obtain ⟨q,hq,previous⟩ := ih (Nat.le_of_lt hk')
      refine ⟨q+z,K.add_mem hq (Z.seamGain_mem W Y adj C hk),fun T ↦ ?_⟩
      obtain ⟨F,hF⟩ := previous T
      obtain ⟨H,hH,_⟩ := Z.joinPieces W Y adj C hd F (T i) Finset.subset_union_right (Finset.Subset.refl _)
      have eq : Z.concat Y adj=L.pre (k+1) hk' := L.concat_block i
      have hl : Y.lastRow=(L.pre (k+1) hk').lastRow := (Z.concat_last Y adj).symm.trans (congrArg Zone.lastRow eq)
      refine ⟨H.reindex (congrArg Zone.low eq) (congrArg Zone.height eq) (by
        change J₁ ∪ (atNails W Y.firstRow false C \ atNails W Y.firstRow false C)=J₁; simp) (by
        change atNails W Y.lastRow true C ∪ ((I₁∪atNails W Z.lastRow true C) \ atNails W Z.lastRow true C)=_
        rw [eq_sdiff (sepI _),Finset.union_comm,hl]),?_⟩
      change H.wires.gain=_
      rw [hH,hF,Fin.sum_univ_castSucc]
      change q + (∑ j : Fin k,(T ⟨j.val,by omega⟩).wires.gain) + z + (T i).wires.gain =
        q+z+((∑ j : Fin k,(T ⟨j.val,by omega⟩).wires.gain)+(T i).wires.gain)
      abel
  let Z := L.pre L.count le_rfl
  let z := Z.seamGain W L.last L.adjoining_last C
  obtain ⟨q,hq,hF⟩ := fold L.count le_rfl
  let target := g-(q+z+B.wires.gain)
  have ht : target∈K := K.sub_mem hg (K.add_mem (K.add_mem hq (Z.seamGain_mem W L.last L.adjoining_last C hk)) (B.gain_mem hk))
  let S i := pieceGains W (L.block i) C
  have chooseGains (k : ℕ) (he : k=Fintype.card K-1) (S : Fin k → Set G)
      (hs : ∀ i, (S i).Nonempty ∧ S i ⊆ K ∧ K ≤ AddSubgroup.closure (totalDifferences (S i))) :
      ∃ f : Fin k → G, (∀ i,f i∈S i) ∧ ∑ i,f i=target := by
    subst k
    exact subgroup_sumset K S (fun i ↦ (hs i).1) (fun i ↦ (hs i).2.1) (fun i ↦ (hs i).2.2) _ ht
  obtain ⟨f,hf,he⟩ := chooseGains L.count hcount S summands
  choose T hT using (show ∀ i, ∃ F : BandPiece W (L.block i).low (L.block i).height
      (atNails W (L.block i).firstRow false C) (atNails W (L.block i).lastRow true C), F.wires.gain=f i from hf)
  obtain ⟨F,hF⟩ := hF T
  have val : F.wires.gain=q+target := by
    rw [hF,←he]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hT i
  obtain ⟨H,hH,_⟩ := Z.joinPieces W L.last L.adjoining_last C hd F B Finset.subset_union_right Finset.subset_union_right
  refine ⟨H.reindex (congrArg Zone.low L.concat_last) (congrArg Zone.height L.concat_last)
    (by rw [eq_sdiff (sepJ _)]) (by rw [eq_sdiff (sepI _)]),?_⟩
  change H.wires.gain=_
  rw [hH,val]
  change q+(g-(q+z+B.wires.gain))+z+B.wires.gain=g
  abel

end ReturnLayout
theorem Zone.forward_sub [Fintype V] {d : Bool} (Z : Zone w d) (W : InteriorWall D w) (t : Bool)
    (C : Finset (Col w)) (hd : ∀ j∈C,downward j=d) :
    atNails W (if t then Z.lastRow else Z.firstRow) t C ⊆ ports W Z.low Z.height t Finset.univ :=
  (Z.port_eq W C hd t) ▸ ports_mono W _ _ t (Finset.subset_univ C)

theorem Zone.reverse_sub [Fintype V] {d : Bool} (Z : Zone w d) (W : InteriorWall D w) (t : Bool) :
    atNails W (if t then Z.firstRow else Z.lastRow) t (columns w (!d)) ⊆ ports W Z.low Z.height t Finset.univ :=
  (Z.reverse_ports W t) ▸ ports_mono W _ _ t (Finset.subset_univ _)

end GroupOptimization.WallAccess
end
