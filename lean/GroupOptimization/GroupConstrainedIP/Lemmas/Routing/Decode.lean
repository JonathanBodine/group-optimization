import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Windows

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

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

private def value (φ : V → G) {k} (F : PathCycleFamily D k) :=
  (∑ i, ((F.linkage.path i).arcs.map (GroupConstrainedIP.switched D φ)).sum) + F.packing.totalGain

private structure ArcParts (φ : V → G) (T : Finset E) where
  count : ℕ
  fam : PathCycleFamily D count
  start_source : ∀ i, (fam.linkage.path i).start ∈ sources (D := D) T
  finish_sink : ∀ i, (fam.linkage.path i).finish ∈ sinks (D := D) T
  path_in : ∀ i, ∀ v ∈ (fam.linkage.path i).toWalk.verts, v ∈ incident (D := D) T
  cycle_in : ∀ C ∈ fam.packing.cycles, C.verts ⊆ incident (D := D) T
  covers : ∀ v ∈ sources (D := D) T, ∃ i, (fam.linkage.path i).start = v
  path_edges : ∀ i, ∀ e ∈ (fam.linkage.path i).arcs, e ∈ T
  cycle_edges : ∀ c ∈ fam.packing.cycles, ∀ e ∈ c.arcs, e ∈ T
  gain_eq : value φ fam = ∑ e ∈ T, GroupConstrainedIP.switched D φ e

private theorem arc_parts [Fintype V] (φ : V → G) (T : Finset E) (hs : Set.InjOn D.tail T)
    (ht : Set.InjOn D.head T) : Nonempty (ArcParts (D := D) φ T) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · let L : ArcLinkage D 0 := ⟨Fin.elim0, fun i ↦ i.elim0⟩
    let P : CyclePacking D := ⟨[], .nil⟩
    exact ⟨⟨0, ⟨L, P, fun i ↦ i.elim0⟩, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [P], by simp [sources], fun i ↦ i.elim0, by simp [P],
      by simp [value, CyclePacking.totalGain, P]⟩⟩
  obtain ⟨W, hne, hW, hsrc, hkind⟩ := maximal_component T hT hs ht
  let R := T \ W.arcs.toFinset
  have hRT : R ⊆ T := Finset.sdiff_subset
  have hsmall : R.card < T.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset hRT |>.mpr ?_
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil W.arcs hne
    exact ⟨e, hW e he, by simp [R, he]⟩
  obtain ⟨B⟩ := arc_parts φ R (hs.mono hRT) (ht.mono hRT)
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
  have cover (v) (hv : v ∈ sources (D := D) T) :
      (W.start = v ∧ W.finish ≠ W.start) ∨ ∃ i, (B.fam.linkage.path i).start = v := by
    obtain ⟨htail,hhead⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp htail
    by_cases hw : e ∈ W.arcs
    · have hh : D.tail e ∉ W.arcs.map D.head := by
        intro m
        obtain ⟨f,hf,hf'⟩ := List.mem_map.mp m
        exact hhead (Finset.mem_image.mpr ⟨_,hW _ hf,hf'⟩)
      have eq := (List.mem_cons.mp (tail_mem_verts W hw)).resolve_right hh
      refine .inl ⟨eq.symm,fun hc ↦ hh ?_⟩
      rw [eq,← hc]
      have a := walk_verts_eq W
      change W.start :: W.arcs.map D.head = _ at a
      cases ew : W.arcs with
      | nil => exact (hne ew).elim
      | cons x xs =>
        rw [ew,List.map_cons,List.map_cons,List.cons_append] at a
        rw [List.map_cons,List.cons.inj a |>.2]
        simp
    right
    apply B.covers
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (show e ∈ R from
      Finset.mem_sdiff.mpr ⟨he,by simpa⟩),fun h ↦ hhead (Finset.image_subset_image hRT h)⟩
  have hgain : (W.arcs.map (GroupConstrainedIP.switched D φ)).sum + value φ B.fam =
      ∑ e ∈ T, GroupConstrainedIP.switched D φ e := by
    rw [B.gain_eq, ← List.sum_toFinset _ (hsrc.of_map _), add_comm]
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
      fun i v h ↦ hmono (B.path_in i v h), ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro c h v hv
      rcases List.mem_cons.mp h with rfl | h
      · exact support _ (hverts _ hv)
      · exact hmono (B.cycle_in c h hv)
    · exact fun v hv ↦ (cover v hv).resolve_left (fun z ↦ z.2 hc)
    · exact fun i e he ↦ hRT (B.path_edges i _ he)
    · intro c hc' e he
      rcases List.mem_cons.mp hc' with rfl|hh
      · exact hW _ he
      exact hRT (B.cycle_edges _ hh _ he)
    · have closed : (W.arcs.map (GroupConstrainedIP.switched D φ)).sum = W.gain := by
        change (W.arcs.map (GainGraphs.switched D φ).gain).sum = _
        rw [switched_sum_follows φ W.follows, hc, add_sub_cancel_right]
        rfl
      rw [closed] at hgain
      simpa [F, P, value, CyclePacking.totalGain, C, SimpleCycle.gain,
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
      fun c hc v hv ↦ hmono (B.cycle_in c hc hv), ?_, ?_, ?_, ?_⟩⟩
    · intro v hv
      rcases cover v hv with ⟨he,_⟩|⟨i,hi⟩
      · exact ⟨0,by simpa [F,L,p] using he⟩
      exact ⟨i.succ,by simpa [F,L] using hi⟩
    · intro i
      cases i using Fin.cases
      · simpa [F,L,p] using hW
      · rename_i i
        simpa [F,L] using (show ∀ e ∈ (B.fam.linkage.path i).arcs, e ∈ T from
          fun _ h ↦ hRT (B.path_edges i _ h))
    · exact fun c hc e he ↦ hRT (B.cycle_edges _ hc _ he)
    simpa [F, L, p, value, Fin.sum_univ_succ, add_assoc] using hgain
termination_by T.card

theorem decode [Fintype V] (φ : V → G) {x : G} (valid : L.Subgraph D) (h : Disjoint A B)
    (card : A.card = B.card) (r : Route D L (GroupConstrainedIP.switched D φ) A B x) :
    Routed D L φ A B x := by
  obtain ⟨T,ht,p,rfl⟩ := r
  obtain ⟨P⟩ := arc_parts φ T p.tail p.head
  have eq : sources (D := D) T = A := by
    ext v
    have e := Finset.ext_iff.mp p.balanced v
    have aa : v ∈ A → v ∈ B → False := fun ha ↦ disjoint_left.mp h ha
    have bb : v ∈ T.image D.head → v ∈ A → False := fun hh ↦ disjoint_left.mp p.inp hh
    simp only [sources,mem_sdiff,mem_union] at e ⊢
    tauto
  have hs : P.fam.linkage.starts = A := by
    rw [← eq]
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact P.start_source i
    intro hv
    obtain ⟨i,hi⟩ := P.covers v hv
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have he : P.fam.linkage.ends = B := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨hi,hn⟩ := mem_sdiff.mp (P.finish_sink i)
      exact (mem_union.mp (p.balanced.symm ▸
        (show (P.fam.linkage.path i).finish ∈ T.image D.head ∪ A from mem_union_left _ hi))).resolve_left hn
    rw [← card,← hs,ArcLinkage.starts_card,ArcLinkage.ends_card]
  have n : A.card = P.count := by rw [← hs,ArcLinkage.starts_card]
  suffices ∃ F : PathCycleFamily D P.count, F.linkage.starts = A ∧ F.linkage.ends = B ∧
      (track F.linkage).inside L ∧ (∀ C ∈ F.packing.cycles, ∀ a ∈ C.arcs, a ∈ L.edges) ∧
      value φ F = ∑ e ∈ T, GroupConstrainedIP.switched D φ e by
    unfold Routed
    rw [n]
    exact this
  refine ⟨P.fam,hs,he,⟨?_,?_⟩,fun c hc e hh ↦ ht _ (P.cycle_edges c hc e hh),P.gain_eq⟩
  · rintro v ⟨i,hv⟩
    rcases mem_union.mp (P.path_in i v hv) with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (valid _ (ht _ he)).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (valid _ (ht _ he)).2
  rintro e ⟨i,hi⟩
  exact ht _ (P.path_edges i _ hi)

end GroupOptimization.GroupConstrainedIP.Routing
