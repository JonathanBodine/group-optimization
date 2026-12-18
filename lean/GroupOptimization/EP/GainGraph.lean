module

public import GroupOptimization.Statements.GainGraphs
public import Mathlib.Algebra.Pointwise.Stabilizer

@[expose] public section

noncomputable section

namespace GroupOptimization.GainGraphs

open scoped BigOperators Classical Pointwise

variable {V E G : Type*} [AddCommGroup G] {D : GainMultidigraph V E G}

theorem switched_sum_follows (h : V → G) {u v : V} {es : List E}
    (hw : Follows D u es v) :
    (es.map (switched D h).gain).sum = (es.map D.gain).sum + h u - h v := by
  induction es generalizing u with
  | nil => obtain rfl : u = v := hw; simp
  | cons e es ih =>
    obtain ⟨he, hrest⟩ := hw
    simp only [List.map_cons, List.sum_cons, ih hrest]
    simp [switched, he]
    abel

theorem sumset_growth [Fintype G] {T S : Finset G} (hT : T.Nonempty) (hproper : T ≠ Finset.univ)
    (hgen : GeneratesByDifferences S) : T.card < (T + S).card := by
  classical
  by_contra! hcard
  have translate (x : G) (hx : x ∈ S) : T + {x} = T + S := by
    apply Finset.eq_of_subset_of_card_le (Finset.add_subset_add_left (Finset.singleton_subset_iff.mpr hx))
    simpa using hcard
  have hle : AddSubgroup.closure {g | ∃ x ∈ S, ∃ y ∈ S, g = x - y} ≤
      AddAction.stabilizer G T := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply AddAction.mem_stabilizer_finset'.mpr
    intro t ht
    have hm : t + x ∈ T + {y} := by
      rw [translate y hy, ← translate x hx]
      exact Finset.add_mem_add ht (Finset.mem_singleton_self _)
    obtain ⟨t', ht', _, hy', he⟩ := Finset.mem_add.mp hm
    rw [Finset.mem_singleton.mp hy'] at he
    change x - y + t ∈ T
    have he' : x - y + t = t' := by
      rw [← add_left_inj y]
      convert he.symm using 1
      abel
    rwa [he']
  rw [show AddSubgroup.closure _ = ⊤ from hgen] at hle
  apply hproper
  obtain ⟨t, ht⟩ := hT
  apply Finset.eq_univ_iff_forall.mpr
  intro g
  have hm := AddAction.mem_stabilizer_finset'.mp (hle (show g - t ∈ (⊤ : AddSubgroup G) by simp)) ht
  simpa using hm

private theorem sumset_partial [Fintype G] (n : ℕ) (S : Fin n → Finset G)
    (h : ∀ i, (S i).Nonempty ∧ GeneratesByDifferences (S i)) :
    ∃ T : Finset G, min (n + 1) (Fintype.card G) ≤ T.card ∧
      ∀ g ∈ T, ∃ x : Fin n → G, (∀ i, x i ∈ S i) ∧ ∑ i, x i = g := by
  classical
  induction n with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro g hg
    exact ⟨Fin.elim0, (fun i ↦ i.elim0), by simpa using (Finset.mem_singleton.mp hg).symm⟩
  | succ n ih =>
    obtain ⟨T, hcard, hT⟩ := ih (fun i ↦ S i.succ) (fun i ↦ h i.succ)
    refine ⟨T + S 0, ?_, ?_⟩
    · by_cases ht : T = Finset.univ
      · obtain ⟨s, hs⟩ := (h 0).1
        have incl : T + {s} ⊆ T + S 0 :=
          Finset.add_subset_add_left (Finset.singleton_subset_iff.mpr hs)
        have hc := Finset.card_le_card incl
        simp only [Finset.card_add_singleton, ht, Finset.card_univ] at hc
        rw [ht]
        omega
      · have hp := Fintype.card_pos (α := G)
        have hn : T.Nonempty := Finset.card_pos.mp (by omega)
        have hg := sumset_growth hn ht (h 0).2
        omega
    · intro g hg
      obtain ⟨t, ht, s, hs, rfl⟩ := Finset.mem_add.mp hg
      obtain ⟨x, hx, hsum⟩ := hT t ht
      refine ⟨Fin.cons s x, Fin.cases hs (fun i ↦ hx i), ?_⟩
      rw [Fin.sum_univ_succ]
      simp [hsum, add_comm]

theorem sumsetLaw (G : Type*) [Fintype G] [AddCommGroup G] : SumsetLaw G := by
  classical
  refine ⟨fun _ _ ht hp _ hg ↦ sumset_growth ht hp hg, ?_⟩
  intro S h g
  obtain ⟨T, hc, hT⟩ := sumset_partial _ S h
  have hp := Fintype.card_pos (α := G)
  have hu := T.eq_univ_of_card (le_antisymm T.card_le_univ (by omega))
  exact hT g (by simp [hu])

omit [AddCommGroup G] in
theorem follows_append {u v : V} (xs ys : List E) :
    Follows D u (xs ++ ys) v ↔ ∃ w, Follows D u xs w ∧ Follows D w ys v := by
  induction xs generalizing u with
  | nil => simp [Follows]
  | cons e xs ih => simp [Follows, ih, and_assoc, exists_and_left]

omit [AddCommGroup G] in
/-- A repeated tail separates a nonempty closed segment from the rest of the arc sequence. -/
private theorem duplicate_tails (xs : List E) (h : ¬ (xs.map D.tail).Nodup) :
    ∃ pre e mid f post, xs = pre ++ e :: (mid ++ f :: post) ∧ D.tail e = D.tail f := by
  induction xs with
  | nil => simp at h
  | cons e xs ih =>
    by_cases hm : D.tail e ∈ xs.map D.tail
    · obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
      obtain ⟨mid, post, rfl⟩ := List.append_of_mem hf
      exact ⟨[], e, mid, f, post, rfl, he.symm⟩
    · obtain ⟨pre, e', mid, f, post, hxs, he⟩ := ih (by simpa [hm] using h)
      exact ⟨e :: pre, e', mid, f, post, by simp [hxs], he⟩

theorem closed_gain_mem (K : AddSubgroup G) (hK : ∀ C : SimpleCycle D, C.gain ∈ K)
    {u : V} (xs : List E) (hw : Follows D u xs u) : (xs.map D.gain).sum ∈ K := by
  classical
  by_cases hn : xs = []
  · simp [hn]
  by_cases hd : (xs.map D.tail).Nodup
  · exact hK ⟨⟨u, u, xs, hw⟩, rfl, hn, hd⟩
  obtain ⟨pre, e, mid, f, post, rfl, hef⟩ := duplicate_tails xs hd
  obtain ⟨v, hp, hrest⟩ := (follows_append _ _).mp hw
  obtain ⟨he, hrest⟩ := hrest
  obtain ⟨w, hm, hf⟩ := (follows_append _ _).mp hrest
  have hf' : D.tail f = w ∧ Follows D (D.head f) post u := hf
  have hvw : v = w := he.symm.trans (hef.trans hf'.1)
  subst w
  have hc : Follows D v (e :: mid) v := ⟨he, hm⟩
  have hOutside := (follows_append _ _).mpr ⟨v, hp, hf⟩
  have h₁ := closed_gain_mem K hK (e :: mid) hc
  have h₂ := closed_gain_mem K hK (pre ++ f :: post) hOutside
  convert K.add_mem h₁ h₂ using 1
  simp
  abel
termination_by xs.length
decreasing_by
  all_goals subst_vars; simp
  omega

omit [AddCommGroup G] in
private theorem follows_of_reach {u v : V} (hr : Relation.ReflTransGen D.digraph.Adj u v) :
    ∃ xs, Follows D u xs v := by
  induction hr with
  | refl => exact ⟨[], rfl⟩
  | tail hprev hstep ih =>
    obtain ⟨xs, hxs⟩ := ih
    obtain ⟨e, hs, ht⟩ := hstep
    exact ⟨xs ++ [e], (follows_append _ _).mpr ⟨_, hxs, hs, ht⟩⟩

private theorem scc_switch_potential (K : AddSubgroup G) (hK : ∀ C : SimpleCycle D, C.gain ∈ K) :
    ∃ h : V → G, ∀ e, D.tail e ∈ DirectedPaths.scc D.digraph (D.head e) → (switched D h).gain e ∈ K := by
  classical
  let comp := DirectedPaths.scc D.digraph
  have hc (v : V) : (comp v).Nonempty := ⟨v, .refl, .refl⟩
  let root := fun v ↦ (hc v).choose
  have hroot (v : V) : root v ∈ comp v := (hc v).choose_spec
  choose path hpath using fun v ↦ follows_of_reach (hroot v).2
  refine ⟨fun v ↦ ((path v).map D.gain).sum, ?_⟩
  intro e he
  have hcEq : comp (D.tail e) = comp (D.head e) := by
    ext u
    constructor
    · intro hu
      exact ⟨he.1.trans hu.1, hu.2.trans he.2⟩
    · intro hu
      exact ⟨he.2.trans hu.1, hu.2.trans he.1⟩
  have hrEq : root (D.tail e) = root (D.head e) := by
    dsimp [root]
    congr 1
    rw [hcEq]
  obtain ⟨ret, hret⟩ := follows_of_reach (hroot (D.head e)).1
  have hw₁ := (follows_append _ _).mpr
    ⟨D.tail e, hpath (D.tail e), show Follows D (D.tail e) (e :: ret) (root (D.tail e)) from
      ⟨rfl, hrEq ▸ hret⟩⟩
  have hw₂ := (follows_append _ _).mpr ⟨D.head e, hpath (D.head e), hret⟩
  have h₁ := closed_gain_mem K hK _ hw₁
  have h₂ := closed_gain_mem K hK _ hw₂
  convert K.sub_mem h₁ h₂ using 1
  simp [switched]
  abel

/-- Transport a packing along a gain-preserving map of cycles that preserves disjointness. -/
theorem spectrum_subset_of_cycle_map {V' E' : Type*} {D' : GainMultidigraph V' E' G}
    (f : SimpleCycle D → SimpleCycle D') (hg : ∀ C, (f C).gain = C.gain)
    (hd : ∀ C C', Disjoint C.verts C'.verts → Disjoint (f C).verts (f C').verts) :
    gainSpectrum D ⊆ gainSpectrum D' := by
  rintro _ ⟨P, rfl⟩
  refine ⟨⟨P.cycles.map f, List.pairwise_map.mpr (P.disjoint.imp (hd _ _))⟩, ?_⟩
  simp [CyclePacking.totalGain, List.map_map, Function.comp_def, hg]

omit [AddCommGroup G] in
private theorem follows_same_ends {D' : GainMultidigraph V E G}
    (hs : D.tail = D'.tail) (ht : D.head = D'.head) {u v : V} (es : List E) :
    Follows D u es v ↔ Follows D' u es v := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih => simp only [Follows, hs, ht, ih]

private def copyCycle {D' : GainMultidigraph V E G}
    (hs : D.tail = D'.tail) (ht : D.head = D'.head) (C : SimpleCycle D) : SimpleCycle D' where
  start := C.start
  finish := C.finish
  arcs := C.arcs
  follows := (follows_same_ends hs ht _).mp C.follows
  closed := C.closed
  nonempty := C.nonempty
  nodupVerts := hs ▸ C.nodupVerts

theorem switchingLaw : SwitchingLaw D := by
  constructor
  · intro h
    refine ⟨fun W ↦ switched_sum_follows h W.follows, Set.Subset.antisymm ?_ ?_⟩
    · refine spectrum_subset_of_cycle_map (D := switched D h) (D' := D)
        (copyCycle rfl rfl) ?_ (fun _ _ hd ↦ hd)
      intro C
      let C' : SimpleCycle D := copyCycle (D := switched D h) (D' := D) rfl rfl C
      have hx := switched_sum_follows h C'.follows
      simpa [SimpleCycle.gain, Walk.gain, C', copyCycle, C.closed] using hx.symm
    · refine spectrum_subset_of_cycle_map (D := D) (D' := switched D h)
        (copyCycle rfl rfl) ?_ (fun _ _ hd ↦ hd)
      intro C
      simpa [SimpleCycle.gain, Walk.gain, copyCycle, C.closed] using switched_sum_follows h C.follows
  · exact scc_switch_potential

section Subdivision

omit [AddCommGroup G] in
private theorem map_follows {V' E' : Type*} {D' : GainMultidigraph V' E' G}
    (f : V → V') (g : E → E') (hs : ∀ e, D'.tail (g e) = f (D.tail e))
    (ht : ∀ e, D'.head (g e) = f (D.head e)) {u v : V} {xs : List E} (h : Follows D u xs v) :
    Follows D' (f u) (xs.map g) (f v) := by
  induction xs generalizing u with
  | nil => exact congrArg f h
  | cons e xs ih =>
    refine ⟨(hs e).trans (congrArg f h.1), ?_⟩
    rw [ht e]
    exact ih h.2

theorem spectrum_subset_of_embedding {V' E' : Type*} {D' : GainMultidigraph V' E' G}
    (f : V → V') (hf : Function.Injective f) (g : E → E')
    (hs : ∀ e, D'.tail (g e) = f (D.tail e)) (ht : ∀ e, D'.head (g e) = f (D.head e))
    (hg : ∀ e, D'.gain (g e) = D.gain e) : gainSpectrum D ⊆ gainSpectrum D' := by
  classical
  have hsrc (xs : List E) : (xs.map g).map D'.tail = (xs.map D.tail).map f := by
    simp [List.map_map, Function.comp_def, hs]
  let lift (C : SimpleCycle D) : SimpleCycle D' :=
    { start := f C.start
      finish := f C.finish
      arcs := C.arcs.map g
      follows := map_follows f g hs ht C.follows
      nonempty := by simpa using C.nonempty
      closed := congrArg f C.closed
      nodupVerts := hsrc C.arcs ▸ (C.nodupVerts.map hf) }
  apply spectrum_subset_of_cycle_map lift
  · intro C
    simp [lift, SimpleCycle.gain, Walk.gain, List.map_map, Function.comp_def, hg]
  · intro C C' hdis
    simp only [Finset.disjoint_left, SimpleCycle.verts, List.mem_toFinset, lift, hsrc,
      List.mem_map] at *
    grind

end Subdivision

section ArcFamilies

omit [AddCommGroup G] in
theorem follows_vertices {u v : V} {es : List E} (h : Follows D u es v) :
    es.map D.tail ++ [v] = u :: es.map D.head := by
  induction es generalizing u with
  | nil => obtain rfl : u = v := h; rfl
  | cons e es ih => simp [h.1, ih h.2]

theorem walk_verts_eq (W : Walk D) : W.verts = W.arcs.map D.tail ++ [W.finish] :=
  (follows_vertices W.follows).symm

theorem start_mem_verts (W : Walk D) : W.start ∈ W.verts := List.mem_cons_self

theorem finish_mem_verts (W : Walk D) : W.finish ∈ W.verts := by simp [walk_verts_eq]

theorem tail_mem_verts (W : Walk D) {e : E} (he : e ∈ W.arcs) : D.tail e ∈ W.verts := by
  rw [walk_verts_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem he)

theorem head_mem_verts (W : Walk D) {e : E} (he : e ∈ W.arcs) : D.head e ∈ W.verts :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem he)

theorem ArcLinkage.start_injective {k} (U : ArcLinkage D k) :
    Function.Injective fun i ↦ (U.path i).start := by
  intro i j hij
  by_contra h
  exact U.disjoint h (start_mem_verts _) (by simpa only [show (U.path i).start = (U.path j).start from hij] using start_mem_verts (U.path j).toWalk)

theorem ArcLinkage.finish_injective {k} (U : ArcLinkage D k) :
    Function.Injective fun i ↦ (U.path i).finish := by
  intro i j hij
  by_contra h
  exact U.disjoint h (finish_mem_verts _) (by simpa only [show (U.path i).finish = (U.path j).finish from hij] using finish_mem_verts (U.path j).toWalk)

@[simp] theorem ArcLinkage.starts_card {k} (U : ArcLinkage D k) : U.starts.card = k := by
  classical
  simp [ArcLinkage.starts, Finset.card_image_of_injective _ U.start_injective]

@[simp] theorem ArcLinkage.ends_card {k} (U : ArcLinkage D k) : U.ends.card = k := by
  classical
  simp [ArcLinkage.ends, Finset.card_image_of_injective _ U.finish_injective]

private def incident (T : Finset E) : Finset V := T.image D.tail ∪ T.image D.head
private def sources (T : Finset E) : Finset V := T.image D.tail \ T.image D.head
private def sinks (T : Finset E) : Finset V := T.image D.head \ T.image D.tail

private theorem maximal_component [Fintype V] (T : Finset E) (hT : T.Nonempty)
    (hs : Set.InjOn D.tail T) (ht : Set.InjOn D.head T) :
    ∃ W : Walk D, W.arcs ≠ [] ∧ (∀ e ∈ W.arcs, e ∈ T) ∧ (W.arcs.map D.tail).Nodup ∧
      (W.finish = W.start ∨ (W.start ∈ sources (D := D) T ∧ W.finish ∈ sinks (D := D) T ∧
        W.verts.Nodup)) := by
  classical
  have hstart : ∃ u ∈ T.image D.tail, u ∉ T.image D.head ∨ T.image D.tail = T.image D.head := by
    by_cases h : T.image D.tail ⊆ T.image D.head
    · obtain ⟨e, he⟩ := hT
      refine ⟨_, Finset.mem_image_of_mem _ he, Or.inr (Finset.eq_of_subset_of_card_le h ?_)⟩
      simp [Finset.card_image_of_injOn, hs, ht]
    · obtain ⟨u, hu, hv⟩ := Finset.not_subset.mp h
      exact ⟨_, hu, Or.inl hv⟩
  obtain ⟨u, hu, hu'⟩ := hstart
  let Good := fun n ↦ ∃ (v : V) (xs : List E), Follows D u xs v ∧ xs.length = n ∧
    (∀ e ∈ xs, e ∈ T) ∧ (xs.map D.tail).Nodup
  have hone : Good 1 := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨D.head e, [e], ⟨rfl, rfl⟩, rfl, by simpa, by simp⟩
  have hbound {n} (h : Good n) : n ≤ Fintype.card V := by
    obtain ⟨v, xs, _, rfl, _, hn⟩ := h
    simpa using hn.length_le_card
  let n := Nat.findGreatest Good (Fintype.card V)
  have hmax {m} (hm : Good m) : m ≤ n := Nat.le_findGreatest (hbound hm) hm
  obtain ⟨v, xs, hw, hxlen, hx, hsrc⟩ := Nat.findGreatest_spec (hbound hone) hone
  have hne : xs ≠ [] := by
    have hp := hmax hone
    change xs.length = n at hxlen
    rintro rfl
    simp only [List.length_nil] at hxlen
    omega
  let W : Walk D := ⟨u, v, xs, hw⟩
  refine ⟨W, hne, hx, hsrc, ?_⟩
  by_cases hvu : v = u
  · exact Or.inl hvu
  right
  have hds : (xs.map D.head).Nodup := (hsrc.of_map _).map_on
    (fun x hx' y hy' hxy ↦ ht (hx x hx') (hx y hy') hxy)
  have hverts := follows_vertices hw
  have hv : v ∉ xs.map D.tail := by
    cases xs with
    | nil => simp
    | cons e xs =>
      have he : D.tail e = u := hw.1
      have htail := List.cons.inj hverts |>.2
      rw [← htail] at hds
      have hnot := (List.nodup_append'.mp hds).2.2
      simpa [he, hvu] using (show v ∉ xs.map D.tail from fun hm ↦ hnot hm (by simp))
  have hvout : v ∉ T.image D.tail := by
    intro hm
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
    have hg : Good (xs.length + 1) := ⟨D.head e, xs ++ [e],
      (follows_append _ _).mpr ⟨v, hw, heq, rfl⟩, by simp,
      by simp only [List.mem_append, List.mem_singleton]; grind, by simp [List.nodup_append', hsrc, heq, hv]⟩
    have hh := hmax hg
    change xs.length = n at hxlen
    omega
  have hvin : v ∈ T.image D.head := by
    have hm := finish_mem_verts W
    change v ∈ u :: xs.map D.head at hm
    obtain ⟨e, he, heq⟩ := List.mem_map.mp ((List.mem_cons.mp hm).resolve_left hvu)
    exact Finset.mem_image.mpr ⟨_, hx _ he, heq⟩
  have hnot := hu'.resolve_right (fun h ↦ hvout (h ▸ hvin))
  refine ⟨Finset.mem_sdiff.mpr ⟨hu, hnot⟩, Finset.mem_sdiff.mpr ⟨hvin, hvout⟩, ?_⟩
  change (u :: xs.map D.head).Nodup
  rw [← hverts]
  simp [List.nodup_append', hsrc, hv]

private structure ArcParts (T : Finset E) where
  count : ℕ
  fam : PathCycleFamily D count
  start_source : ∀ i, (fam.linkage.path i).start ∈ sources (D := D) T
  finish_sink : ∀ i, (fam.linkage.path i).finish ∈ sinks (D := D) T
  path_in : ∀ i, ∀ v ∈ (fam.linkage.path i).toWalk.verts, v ∈ incident (D := D) T
  cycle_in : ∀ C ∈ fam.packing.cycles, C.verts ⊆ incident (D := D) T
  gain_eq : fam.totalGain = ∑ e ∈ T, D.gain e

private theorem arc_parts [Fintype V] (T : Finset E) (hs : Set.InjOn D.tail T)
    (ht : Set.InjOn D.head T) : Nonempty (ArcParts (D := D) T) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · let L : ArcLinkage D 0 := ⟨Fin.elim0, fun i ↦ i.elim0⟩
    let P : CyclePacking D := ⟨[], .nil⟩
    exact ⟨⟨0, ⟨L, P, fun i ↦ i.elim0⟩, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [P], by simp [PathCycleFamily.totalGain, CyclePacking.totalGain, P]⟩⟩
  obtain ⟨W, hne, hW, hsrc, hkind⟩ := maximal_component T hT hs ht
  let R := T \ W.arcs.toFinset
  have hRT : R ⊆ T := Finset.sdiff_subset
  have hsmall : R.card < T.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset hRT |>.mpr ?_
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil W.arcs hne
    exact ⟨e, hW e he, by simp [R, he]⟩
  obtain ⟨B⟩ := arc_parts R (hs.mono hRT) (ht.mono hRT)
  have hmono : incident (D := D) R ⊆ incident (D := D) T :=
    Finset.union_subset_union (Finset.image_subset_image hRT) (Finset.image_subset_image hRT)
  have hsep (v) (hv : v ∈ W.verts) : v ∉ incident (D := D) R := by
    rintro hvR
    have hunique (f : E → V) (hinj : Set.InjOn f T) (hr : v ∈ R.image f) :
        v ∉ W.arcs.map f := by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
      rintro hm
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      have heq' := hinj (hW _ he') (hRT he) heq
      exact (Finset.mem_sdiff.mp he).2 (List.mem_toFinset.mpr (heq' ▸ he'))
    rcases Finset.mem_union.mp hvR with h | h
    · have htail := hunique D.tail hs h
      rw [walk_verts_eq] at hv
      have hf : v = W.finish := by simpa [htail] using hv
      subst v
      rcases hkind with hc | hp
      · cases he : W.arcs with
        | nil => exact hne he
        | cons e es =>
          have hw := W.follows
          rw [he] at hw
          exact htail (hc ▸ (he ▸ List.mem_cons.mpr (Or.inl hw.1.symm)))
      · exact (Finset.mem_sdiff.mp hp.2.1).2 ((Finset.image_subset_image hRT) h)
    · have hhead := hunique D.head ht h
      have hstart : v = W.start := (List.mem_cons.mp hv).resolve_right hhead
      subst v
      rcases hkind with hc | hp
      · have hm := finish_mem_verts W
        have hx (v : V) (es : List E) (w) (hw : Follows D v es w) (hn : es ≠ []) : w ∈ es.map D.head := by
          induction es generalizing v with
          | nil => contradiction
          | cons e es ih =>
            cases es with
            | nil => exact List.mem_singleton.mpr hw.2.symm
            | cons f fs => exact List.mem_cons_of_mem _ (ih _ hw.2 (by simp))
        exact hhead (hc ▸ hx _ _ _ W.follows hne)
      · exact (Finset.mem_sdiff.mp hp.1).2 ((Finset.image_subset_image hRT) h)
  have support (v) (hv : v ∈ W.verts) : v ∈ incident (D := D) T := by
    rcases List.mem_cons.mp hv with rfl | h
    · cases he : W.arcs with
      | nil => exact (hne he).elim
      | cons e es =>
        have hw := W.follows
        rw [he] at hw
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨e, hW e (he ▸ List.mem_cons_self), hw.1⟩)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hW e he))
  have hbounds (f g : E → V) (hg : ∀ e ∈ W.arcs, g e ∈ W.verts)
      (hinc : ∀ v ∈ R.image f, v ∈ incident (D := D) R) :
      R.image f \ R.image g ⊆ T.image f \ T.image g := by
    intro v hv
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨(Finset.image_subset_image hRT) h₁, ?_⟩
    rintro hm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
    by_cases hw : e ∈ W.arcs
    · exact hsep _ (hg e hw) (hinc _ h₁)
    · exact h₂ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he, by simpa using hw⟩))
  have hstart := hbounds D.tail D.head (fun _ ↦ head_mem_verts W) (fun _ ↦ Finset.mem_union_left _)
  have hend := hbounds D.head D.tail (fun _ ↦ tail_mem_verts W) (fun _ ↦ Finset.mem_union_right _)
  have hgain : W.gain + B.fam.totalGain = ∑ e ∈ T, D.gain e := by
    rw [B.gain_eq, Walk.gain, ← List.sum_toFinset D.gain (hsrc.of_map _), add_comm]
    exact Finset.sum_sdiff (fun _ he ↦ hW _ (List.mem_toFinset.mp he))
  rcases hkind with hc | ⟨hws, hwt, hsimple⟩
  · let C : SimpleCycle D := ⟨W, hc, hne, hsrc⟩
    have hverts (v) (hv : v ∈ C.verts) : v ∈ W.verts := by
      rw [walk_verts_eq]
      exact List.mem_append_left _ (List.mem_toFinset.mp hv)
    let P : CyclePacking D := ⟨C :: B.fam.packing.cycles, List.pairwise_cons.mpr
      ⟨fun c hc' ↦ Finset.disjoint_left.mpr fun _ hv hv' ↦
        hsep _ (hverts _ hv) (B.cycle_in c hc' hv'), B.fam.packing.disjoint⟩⟩
    let F : PathCycleFamily D B.count := ⟨B.fam.linkage, P, by
      intro i c hc' v hv
      rcases List.mem_cons.mp hc' with rfl | h
      · exact fun h ↦ hsep _ (hverts _ h) (B.path_in i v hv)
      · exact B.fam.disjoint i c h v hv⟩
    refine ⟨⟨_, F, fun i ↦ hstart (B.start_source i), fun i ↦ hend (B.finish_sink i),
      fun i v h ↦ hmono (B.path_in i v h), ?_, ?_⟩⟩
    · intro c h v hv
      rcases List.mem_cons.mp h with rfl | h
      · exact support _ (hverts _ hv)
      · exact hmono (B.cycle_in c h hv)
    · simpa [F, P, PathCycleFamily.totalGain, CyclePacking.totalGain, C, SimpleCycle.gain,
        add_left_comm, add_assoc, add_comm] using hgain
  · let p : ArcPath D := ⟨W, hsimple⟩
    let L : ArcLinkage D (B.count + 1) := ⟨Fin.cons p B.fam.linkage.path, by
      intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · exact fun _ hv hw ↦ hsep _ hv (B.path_in _ _ hw)
      · exact fun _ hv hw ↦ hsep _ hw (B.path_in _ _ hv)
      · exact B.fam.linkage.disjoint (fun he ↦ hij (congrArg Fin.succ he))⟩
    let F : PathCycleFamily D (B.count + 1) := ⟨L, B.fam.packing,
      Fin.cases (fun c hc v hv hvc ↦ hsep v hv (B.cycle_in c hc hvc)) B.fam.disjoint⟩
    refine ⟨⟨_, F, Fin.cases hws (fun i ↦ hstart (B.start_source i)),
      Fin.cases hwt (fun i ↦ hend (B.finish_sink i)),
      Fin.cases support (fun i v hv ↦ hmono (B.path_in i v hv)),
      fun c hc v hv ↦ hmono (B.cycle_in c hc hv), ?_⟩⟩
    simpa [F, L, p, PathCycleFamily.totalGain, Fin.sum_univ_succ, add_assoc] using hgain
termination_by T.card

/-- Distinct tails and distinct heads suffice to decompose any selected arc set.
The number of paths is bounded by the number of sources, including for the empty set. -/
theorem family_of_selected_arcs [Fintype V] (T : Finset E) (hs : Set.InjOn D.tail T)
    (ht : Set.InjOn D.head T) :
    ∃ k ≤ (T.image D.tail \ T.image D.head).card, ∃ F : PathCycleFamily D k,
      F.linkage.starts ⊆ T.image D.tail \ T.image D.head ∧
      F.linkage.ends ⊆ T.image D.head \ T.image D.tail ∧ F.totalGain = ∑ e ∈ T, D.gain e := by
  classical
  obtain ⟨P⟩ := arc_parts T hs ht
  have hstart : P.fam.linkage.starts ⊆ sources (D := D) T := by
    rintro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact P.start_source i
  have hcard := Finset.card_le_card hstart
  rw [ArcLinkage.starts_card] at hcard
  refine ⟨P.count, hcard, P.fam, hstart, ?_, P.gain_eq⟩
  rintro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact P.finish_sink i

theorem spectrum_of_balanced_arcs [Fintype V] (T : Finset E) (hs : Set.InjOn D.tail T)
    (ht : Set.InjOn D.head T) (hb : T.image D.tail = T.image D.head) :
    ∑ e ∈ T, D.gain e ∈ gainSpectrum D := by
  classical
  obtain ⟨k, hk, F, _, _, he⟩ := family_of_selected_arcs T hs ht
  have : k = 0 := by simpa [hb] using hk
  subst k
  exact ⟨F.packing, by simpa [PathCycleFamily.totalGain] using he⟩

/-- The actual arcs chosen by a linkage, in path order and then traversal order. -/
def ArcLinkage.allArcs {k} (U : ArcLinkage D k) : List E :=
  (List.ofFn U.path).flatMap fun p ↦ p.arcs

@[simp] theorem ArcLinkage.mem_allArcs {k} {U : ArcLinkage D k} {e : E} :
    e ∈ U.allArcs ↔ ∃ i, e ∈ (U.path i).arcs := by
  simp [ArcLinkage.allArcs, List.mem_flatMap]

private theorem perm_flatMap_split {α β : Type*} (l : List α) (f g h : α → List β)
    (he : ∀ a, (f a).Perm (g a ++ h a)) :
    (l.flatMap f).Perm (l.flatMap g ++ l.flatMap h) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    apply ((he a).append ih).trans
    simpa only [List.flatMap_cons, List.append_assoc] using
      ((List.perm_append_comm (l₁ := h a) (l₂ := l.flatMap g)).append_right (l.flatMap h)).append_left (g a)

private theorem cycle_tails_perm_heads (C : SimpleCycle D) : (C.arcs.map D.tail).Perm (C.arcs.map D.head) := by
  have h := follows_vertices C.follows
  rw [C.closed] at h
  apply List.Perm.cons_inv (a := C.start)
  exact List.IsRotated.cons_append_singleton.perm.trans (List.Perm.of_eq h)

private theorem path_nodes_nodup {k} (U : ArcLinkage D k) :
    ((List.ofFn U.path).flatMap fun p ↦ p.toWalk.verts).Nodup := by
  apply List.nodup_flatMap.mpr
  exact ⟨fun p _ ↦ p.simple, List.pairwise_ofFn.mpr (fun _ _ h ↦ U.disjoint h.ne)⟩

private theorem path_tails {k} (U : ArcLinkage D k) :
    ((List.ofFn U.path).flatMap fun p ↦ p.toWalk.verts).Perm
      (U.allArcs.map D.tail ++ List.ofFn (fun i ↦ (U.path i).finish)) := by
  simpa [ArcLinkage.allArcs, List.map_flatMap, ← List.map_eq_flatMap, Function.comp_def] using
    perm_flatMap_split (List.ofFn U.path) (fun p ↦ p.toWalk.verts) (fun p ↦ p.arcs.map D.tail)
      (fun p ↦ [p.finish]) (fun p ↦ (walk_verts_eq p.toWalk) ▸ List.Perm.refl _)

private theorem path_heads {k} (U : ArcLinkage D k) :
    ((List.ofFn U.path).flatMap fun p ↦ p.toWalk.verts).Perm
      (U.allArcs.map D.head ++ List.ofFn (fun i ↦ (U.path i).start)) := by
  simpa [ArcLinkage.allArcs, List.map_flatMap, ← List.map_eq_flatMap, Function.comp_def] using
    perm_flatMap_split (List.ofFn U.path) (fun p ↦ p.toWalk.verts) (fun p ↦ p.arcs.map D.head)
      (fun p ↦ [p.start]) (fun _ ↦ List.IsRotated.cons_append_singleton.perm)

theorem ArcLinkage.allArcs_src_nodup {k} (U : ArcLinkage D k) :
    (U.allArcs.map D.tail).Nodup :=
  (List.nodup_append'.mp ((path_tails U).nodup_iff.mp (path_nodes_nodup U))).1

theorem ArcLinkage.allArcs_dst_nodup {k} (U : ArcLinkage D k) :
    (U.allArcs.map D.head).Nodup :=
  (List.nodup_append'.mp ((path_heads U).nodup_iff.mp (path_nodes_nodup U))).1

private theorem family_incidence {k} (F : PathCycleFamily D k) :
    ∃ T : Finset E, Set.InjOn D.tail T ∧ Set.InjOn D.head T ∧
      (T.image D.tail ∪ F.linkage.ends = T.image D.head ∪ F.linkage.starts) ∧
      Disjoint (T.image D.tail) F.linkage.ends ∧ Disjoint (T.image D.head) F.linkage.starts ∧
      (∑ e ∈ T, D.gain e) = F.totalGain := by
  classical
  let ca := F.packing.cycles.flatMap fun c ↦ c.arcs
  let es := F.linkage.allArcs ++ ca
  let ps := (List.ofFn F.linkage.path).flatMap fun p ↦ p.toWalk.verts
  let cs := ca.map D.tail
  let ends := List.ofFn fun i ↦ (F.linkage.path i).finish
  let starts := List.ofFn fun i ↦ (F.linkage.path i).start
  have cperm : cs.Perm (ca.map D.head) := by
    dsimp only [cs, ca]
    rw [List.map_flatMap, List.map_flatMap]
    induction F.packing.cycles with
    | nil => rfl
    | cons c l ih => exact (cycle_tails_perm_heads c).append ih
  have cnd : cs.Nodup := by
    dsimp only [cs, ca]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c _ ↦ c.nodupVerts, F.packing.disjoint.imp ?_⟩
    intro c c' h v hv hv'
    exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hv')
  have hnd : (ps ++ cs).Nodup := by
    apply (path_nodes_nodup F.linkage).append cnd
    intro v hv hv'
    obtain ⟨p, hP, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    exact F.disjoint i c hc _ hv (List.mem_toFinset.mpr (List.mem_map_of_mem he))
  have merge (f : E → V) (ts : List V) (hp : ps.Perm (F.linkage.allArcs.map f ++ ts))
      (hc : cs.Perm (ca.map f)) : (ps ++ cs).Perm (es.map f ++ ts) := by
    apply (hp.append hc).trans
    simpa only [es, List.map_append, List.append_assoc] using
      (List.perm_append_comm (l₁ := ts) (l₂ := ca.map f)).append_left (F.linkage.allArcs.map f)
  have h₁ := merge D.tail ends (path_tails F.linkage) (.refl _)
  have h₂ := merge D.head starts (path_heads F.linkage) cperm
  obtain ⟨hn₁, _, hd₁⟩ := List.nodup_append'.mp (h₁.nodup_iff.mp hnd)
  obtain ⟨hn₂, _, hd₂⟩ := List.nodup_append'.mp (h₂.nodup_iff.mp hnd)
  have hmem (v) (f : E → V) : v ∈ es.toFinset.image f ↔ v ∈ es.map f := by simp
  have mem_st (v) : v ∈ F.linkage.starts ↔ v ∈ starts := by simp [ArcLinkage.starts, starts]
  have mem_en (v) : v ∈ F.linkage.ends ↔ v ∈ ends := by simp [ArcLinkage.ends, ends]
  refine ⟨es.toFinset, fun _ hx _ hy ↦ List.inj_on_of_nodup_map hn₁ (List.mem_toFinset.mp hx)
    (List.mem_toFinset.mp hy), fun _ hx _ hy ↦ List.inj_on_of_nodup_map hn₂ (List.mem_toFinset.mp hx)
    (List.mem_toFinset.mp hy), ?_, ?_, ?_, ?_⟩
  · ext v
    simpa only [Finset.mem_union, hmem, mem_st, mem_en, List.mem_append] using
      (h₁.symm.trans h₂).mem_iff (a := v)
  · exact Finset.disjoint_left.mpr fun v hv hw ↦ hd₁ ((hmem _ _).mp hv) ((mem_en v).mp hw)
  · exact Finset.disjoint_left.mpr fun v hv hw ↦ hd₂ ((hmem _ _).mp hv) ((mem_st v).mp hw)
  · rw [List.sum_toFinset _ (hn₁.of_map D.tail)]
    simp [es, ca, ArcLinkage.allArcs, List.flatMap, List.sum_flatten,
      List.map_map, Function.comp_def, PathCycleFamily.totalGain, Walk.gain, CyclePacking.totalGain, List.sum_ofFn]
    rfl

private theorem injOn_disjSum {E' : Type*} {f : E → V} {g : E' → V} {s : Finset E} {t : Finset E'}
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) (hd : Disjoint (s.image f) (t.image g)) :
    Set.InjOn (Sum.elim f g) (s.disjSum t) := by
  classical
  rintro (e | e) he (e' | e') he' h <;> simp at he he' h ⊢
  · exact hf he he' h
  · exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ he)
      (h ▸ Finset.mem_image_of_mem _ he')
  · exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ he')
      (h ▸ Finset.mem_image_of_mem _ he)
  · exact hg he he' h

private theorem image_disjSum {E' : Type*} (f : E → V) (g : E' → V) (s : Finset E) (t : Finset E') :
    (s.disjSum t).image (Sum.elim f g) = s.image f ∪ t.image g := by
  classical
  ext v
  simp [Finset.mem_image, Sum.exists]

theorem omissionFromReturns [Fintype V] (A B : Finset V) (l : ℕ) (K : AddSubgroup G)
    (hp : ExteriorPorts D A B) : OmissionFromReturns D A B l K := by
  classical
  intro E' _ R hinter returns q hq k hk F hA hB hbad
  obtain ⟨Fr, hJ, hI, hr⟩ := returns F.linkage.starts hA F.linkage.ends hB (by simp)
    (by simpa using hk) (q - F.totalGain) (by simpa using K.neg_mem hbad)
  obtain ⟨s, hs₁, hs₂, hseq, hse, hss, hsg⟩ := family_incidence F
  obtain ⟨t, ht₁, ht₂, hteq, hte, hts, htg⟩ := family_incidence Fr
  simp only [hJ, hI] at hteq hte hts
  have hsd (v : V) : v ∈ s.image D.tail ∨ v ∈ F.linkage.ends ↔
      v ∈ s.image D.head ∨ v ∈ F.linkage.starts := by
    simpa only [Finset.mem_union] using Finset.ext_iff.mp hseq v
  have htd (v : V) : v ∈ t.image R.tail ∨ v ∈ F.linkage.starts ↔
      v ∈ t.image R.head ∨ v ∈ F.linkage.ends := by
    simpa only [Finset.mem_union] using Finset.ext_iff.mp hteq v
  have hAB (v) (hs : v ∈ F.linkage.starts) (ht : v ∈ F.linkage.ends) : False :=
    Finset.disjoint_left.mp hp.1 (hA hs) (hB ht)
  have hds : Disjoint (s.image D.tail) (t.image R.tail) := by
    apply Finset.disjoint_left.mpr
    rintro v hv hw
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hv
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hw
    have hp' := hinter (a := v) ⟨Or.inl ⟨e, he⟩, Or.inl ⟨f, hf⟩⟩
    rcases hp' with ha | hb
    · rcases (hsd v).mp (Or.inl hv) with hz | hi
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hp.2 a).1 ha
      · exact Finset.disjoint_left.mp hte hw hi
    · exact (hp.2 e).2 (he ▸ hb)
  have hdt : Disjoint (s.image D.head) (t.image R.head) := by
    apply Finset.disjoint_left.mpr
    rintro v hv hw
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hv
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hw
    have hp' := hinter (a := v) ⟨Or.inr ⟨e, he⟩, Or.inr ⟨f, hf⟩⟩
    rcases hp' with ha | hb
    · exact (hp.2 e).1 (he ▸ ha)
    · rcases (hsd v).mpr (Or.inl hv) with hz | hj
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hp.2 a).2 hb
      · exact Finset.disjoint_left.mp hts hw hj
  have hbal : (s.disjSum t).image (combineArcs D R).tail = (s.disjSum t).image (combineArcs D R).head := by
    rw [show (combineArcs D R).tail = Sum.elim D.tail R.tail from rfl,
      show (combineArcs D R).head = Sum.elim D.head R.head from rfl, image_disjSum, image_disjSum]
    ext v
    simp only [Finset.mem_union]
    have h₁ := hsd v
    have h₂ := htd v
    have h₃ := hAB v
    tauto
  have hg := spectrum_of_balanced_arcs (D := combineArcs D R) (s.disjSum t)
    (injOn_disjSum hs₁ ht₁ hds) (injOn_disjSum hs₂ ht₂ hdt) hbal
  apply hq
  simpa [Finset.sum_disjSum, combineArcs, hsg, htg, hr] using hg

theorem ArcLinkage.tail_ne_finish {k} (U : ArcLinkage D k) {e : E} (he : e ∈ U.allArcs) (j : Fin k) :
    D.tail e ≠ (U.path j).finish := by
  intro h
  have hd := (List.nodup_append'.mp ((path_tails U).nodup_iff.mp (path_nodes_nodup U))).2.2
  exact hd (List.mem_map_of_mem he) (List.mem_ofFn.mpr ⟨j, h.symm⟩)

theorem ArcLinkage.ordered_arcs {k} (U : ArcLinkage D k) :
    U.allArcs.Pairwise (fun e f ↦ D.head f ≠ D.tail e) ∧ ∀ e ∈ U.allArcs, D.tail e ≠ D.head e := by
  have one {u v : V} {xs : List E} (hw : Follows D u xs v) (hn : (u :: xs.map D.head).Nodup) :
      xs.Pairwise (fun e f ↦ D.head f ≠ D.tail e) ∧ ∀ e ∈ xs, D.tail e ≠ D.head e := by
    induction xs generalizing u with
    | nil => simp
    | cons e xs ih =>
      have hs := hw.1
      obtain ⟨hne, hrest⟩ := List.nodup_cons.mp hn
      obtain ⟨ho, hd⟩ := ih hw.2 hrest
      constructor
      · exact List.pairwise_cons.mpr ⟨fun f hf he ↦ hne (List.mem_map.mpr ⟨f, List.mem_cons_of_mem _ hf, he.trans hs⟩), ho⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · exact fun he ↦ hne (hs ▸ he ▸ List.mem_cons_self)
        · exact hd _ h
  have walkOrder (p : ArcPath D) := one p.follows p.simple
  constructor
  · have aux (ps : List (ArcPath D)) (hp : ps.Pairwise (fun p q ↦ p.toWalk.verts.Disjoint q.toWalk.verts)) :
        (ps.flatMap fun p ↦ p.arcs).Pairwise (fun e f ↦ D.head f ≠ D.tail e) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨hdis, hps⟩ := List.pairwise_cons.mp hp
        refine List.pairwise_append.mpr ⟨(walkOrder p).1, ih hps, ?_⟩
        intro e he f hf heq
        obtain ⟨q, hq, hf⟩ := List.mem_flatMap.mp hf
        exact hdis q hq (tail_mem_verts _ he) (heq ▸ head_mem_verts _ hf)
    exact aux _ (List.pairwise_ofFn.mpr fun _ _ hij ↦ U.disjoint hij.ne)
  · intro e he
    obtain ⟨i, hi⟩ := U.mem_allArcs.mp he
    exact (walkOrder _).2 e hi

theorem Walk.split_avoiding (W : Walk D) {X : Finset V} (hW : W.Avoids X)
    {v : V} (hv : v ∈ W.verts) : ∃ P Q : Walk D,
      P.start = W.start ∧ P.finish = v ∧ Q.start = v ∧ Q.finish = W.finish ∧ P.Avoids X ∧ Q.Avoids X := by
  have split {u w : V} {es : List E} (h : Follows D u es w) (hv : v ∈ u :: es.map D.head) :
      ∃ a b, es = a ++ b ∧ Follows D u a v ∧ Follows D v b w := by
    induction es generalizing u with
    | nil =>
      have hu : v = u := List.mem_singleton.mp hv
      exact ⟨[], [], rfl, hu.symm, hu.trans h⟩
    | cons e es ih =>
      rcases List.mem_cons.mp hv with rfl | hr
      · exact ⟨[], e :: es, rfl, rfl, h⟩
      · obtain ⟨a, b, rfl, ha, hb⟩ := ih h.2 hr
        exact ⟨e :: a, b, rfl, ⟨h.1, ha⟩, hb⟩
  obtain ⟨a, b, hab, ha, hb⟩ := split W.follows hv
  refine ⟨⟨_, _, _, ha⟩, ⟨_, _, _, hb⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro w hw
    apply hW w
    simp only [Walk.verts, hab, List.map_append, List.mem_cons, List.mem_append] at *
    tauto
  · intro w hw
    apply hW w
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hv
    · simp [Walk.verts, hab, hm]

end ArcFamilies
end GroupOptimization.GainGraphs
end
