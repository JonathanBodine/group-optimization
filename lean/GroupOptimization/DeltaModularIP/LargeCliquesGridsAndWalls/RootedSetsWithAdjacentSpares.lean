import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GeelenGerardsHelpers
import GroupOptimization.DeltaModularIP.Shared.Routing.RouteContract

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Signed Shared.Routing

variable {V I : Type} {G : Net V} {Z A B : Set V} {C : I → Set V} {t : ℕ}

private def rootedSetsWithAdjacentSpares_aux_route (G : Net V) (Z : Set V) (t : ℕ) : Prop :=
  ∃ L : ↥Z ⊕ Fin t → Set V, (Pairwise fun i j ↦ Disjoint (L i) (L j)) ∧
    (∀ i, Connected G (L i)) ∧ (∀ z : Z, z.val ∈ L (.inl z)) ∧
    ∀ j i, i ≠ .inr j → ∃ b, Joins G (L (.inr j)) (L i) b

private def rootedSetsWithAdjacentSpares_aux_multiple (C : I → Set V) (Z : Set V) :=
  {z ∈ Z | ¬ ∃ i, C i = {z}}

/-- Every branch meeting a root without a singleton uses at least two
such roots when no eligible edge remains. -/
private theorem rootedSetsWithAdjacentSpares_aux_count [Fintype V] [Fintype I]
    (ready : Ready G C Z) (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v) :
    let M := rootedSetsWithAdjacentSpares_aux_multiple C Z
    2 * {i | ¬ Disjoint (C i) M}.ncard ≤ M.ncard := by
  let M := rootedSetsWithAdjacentSpares_aux_multiple C Z
  let T := {i | ¬ Disjoint (C i) M}
  have two (i : T) : ∃ f : Fin 2 ↪ ↥M, ∀ j, (f j).val ∈ C i.val := by
    obtain ⟨x, hx, hxm⟩ := Set.not_disjoint_iff.mp i.property
    have sub : C i.val ⊆ M := by
      intro y hy
      have hz : y ∈ Z := by
        by_contra out
        rcases ready.branch i.val with c | c
        · exact out ((Finish.stationary ready stop out (c y hy x hx)).symm ▸ hxm.1)
        obtain ⟨z, hz, p⟩ := c y hy
        exact out ((Finish.stationary ready stop out p).symm ▸ hz)
      refine ⟨hz, ?_⟩
      rintro ⟨k, hk⟩
      have eq : i.val = k := by
        by_contra ne
        exact Set.disjoint_left.mp (ready.apart ne) hy (by rw [hk]; exact rfl)
      have cy : C i.val = {y} := eq.symm ▸ hk
      have ex : x = y := by rw [cy] at hx; exact hx
      exact hxm.2 ⟨_, by rw [ex]; exact cy⟩
    have big : 2 ≤ (C i.val).ncard := by
      by_contra! small
      have ss := Set.ncard_le_one_iff_subsingleton.mp (show (C i.val).ncard ≤ 1 by omega)
      exact hxm.2 ⟨i.val, Set.Subset.antisymm (fun _ h ↦ ss h hx)
        (Set.singleton_subset_iff.mpr hx)⟩
    obtain ⟨f⟩ := Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 2) ≤ Fintype.card ↥(C i.val) by
        rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    exact ⟨f.trans (Set.embeddingOfSubset _ _ sub), fun j ↦ (f j).property⟩
  choose f hf using two
  let g : Fin 2 × T → M := fun p ↦ f p.2 p.1
  have inj : Injective g := by
    rintro ⟨j, i⟩ ⟨k, l⟩ h
    change f i j = f l k at h
    have eq : i = l := by
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (ready.apart ne) (hf i j) (h.symm ▸ hf l k)
    subst l
    exact Prod.ext ((f i).injective h) rfl
  simpa only [Nat.card_prod, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq, Nat.card_fin] using Fintype.card_le_of_injective g inj

private theorem rootedSetsWithAdjacentSpares_aux_spare [Fintype V] [Fintype I]
    (ready : Ready G C Z) (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v)
    (large : 3 * Z.ncard / 2 + t ≤ Fintype.card I) (H : Set V)
    (small : H.ncard ≤ (rootedSetsWithAdjacentSpares_aux_multiple C Z).ncard) :
    ∃ f : Fin t ↪ I, ∀ j, Disjoint (C (f j)) (Z ∪ H) := by
  let M := rootedSetsWithAdjacentSpares_aux_multiple C Z
  let T := {i | ¬ Disjoint (C i) (Z ∪ H)}
  have sub : M ⊆ Z := fun _ h ↦ h.1
  have incl : T ⊆ {i | ¬ Disjoint (C i) M} ∪
      {i | ¬ Disjoint (C i) ((Z \ M) ∪ H)} := by
    intro i hit
    obtain ⟨x, hx, hz⟩ := Set.not_disjoint_iff.mp hit
    by_cases mem : x ∈ M
    · exact .inl (Set.not_disjoint_iff.mpr ⟨_, hx, mem⟩)
    exact .inr (Set.not_disjoint_iff.mpr ⟨_, hx, hz.imp_left fun h ↦ ⟨h, mem⟩⟩)
  have bound := (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _)
  have := (touched C ready.apart ((Z \ M) ∪ H)).trans (Set.ncard_union_le _ _)
  have := Set.ncard_sdiff_add_ncard_of_subset sub
  have := Set.ncard_le_ncard sub
  have cost : 2 * {i | ¬ Disjoint (C i) M}.ncard ≤ M.ncard :=
    rootedSetsWithAdjacentSpares_aux_count ready stop
  change H.ncard ≤ M.ncard at small
  have sum := Set.ncard_add_ncard_compl T
  rw [Nat.card_eq_fintype_card] at sum
  have le : Fintype.card (Fin t) ≤ Fintype.card ↥(Tᶜ) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le le
  exact ⟨f.trans (Embedding.subtype _), fun j ↦ not_not.mp (f j).property⟩

open Shared.Terminal in
private theorem rootedSetsWithAdjacentSpares_aux_match [Fintype V] [Fintype I]
    (ready : Ready G C Z) (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v)
    (large : 3 * Z.ncard / 2 + 1 ≤ Fintype.card I) :
    let M := rootedSetsWithAdjacentSpares_aux_multiple C Z
    ∃ p : V → V, Set.InjOn p M ∧ ∀ z ∈ M, p z ∉ Z ∧ ∃ b, G.adj z (p z) b := by
  let M := rootedSetsWithAdjacentSpares_aux_multiple C Z
  let N (x : V) := {y | y ∉ Z ∧ ∃ b, G.adj x y b}
  apply matchAll M N
  intro X sub
  by_contra! short
  have xz : X ⊆ Z := fun _ hx ↦ (sub hx).1
  let A := Z ∪ hood N X
  obtain ⟨_, avoid⟩ := rootedSetsWithAdjacentSpares_aux_spare ready stop large (hood N X)
    (short.le.trans (Set.ncard_le_ncard sub))
  have cut : Cut G A Xᶜ := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · exact .inl (.inl (xz hx))
      exact .inr hx
    intro x y b edge _ hx
    by_cases hy : y ∈ Z
    · exact .inl hy
    exact .inr ⟨x, not_not.mp hx, hy, b, edge⟩
  have low := ready.free A Xᶜ ⟨cut, Set.subset_union_left, _, avoid 0⟩
  have incl : A ∩ Xᶜ ⊆ (Z \ X) ∪ hood N X := by
    rintro x ⟨hx, out⟩
    exact hx.imp_left fun hz ↦ ⟨hz, out⟩
  have high := (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _)
  have := Set.ncard_sdiff_add_ncard_of_subset xz
  omega

private theorem rootedSetsWithAdjacentSpares_aux_finish [Fintype V] [Fintype I]
    (ready : Ready G C Z) (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v)
    (ht : 1 ≤ t) (large : 3 * Z.ncard / 2 + t ≤ Fintype.card I) :
    rootedSetsWithAdjacentSpares_aux_route G Z t := by
  let M := rootedSetsWithAdjacentSpares_aux_multiple C Z
  obtain ⟨p, inj, hit⟩ := rootedSetsWithAdjacentSpares_aux_match ready stop (by omega)
  obtain ⟨sp, away⟩ := rootedSetsWithAdjacentSpares_aux_spare ready stop large (p '' M)
    Set.ncard_image_le
  let R (z : Z) := {z.val} ∪ p '' (M ∩ {z.val})
  let L : ↥Z ⊕ Fin t → Set V := Sum.elim R (fun j ↦ C (sp j))
  have root (z : Z) : z.val ∈ R z := .inl rfl
  have sub (z : Z) : R z ⊆ Z ∪ p '' M :=
    Set.union_subset_union (Set.singleton_subset_iff.mpr z.property)
      (Set.image_mono Set.inter_subset_left)
  have anchor (z : Z) : ∃ i, C i ⊆ R z := by
    by_cases m : z.val ∈ M
    · obtain ⟨out, _, edge⟩ := hit z.val m
      obtain ⟨i, eq⟩ := Finish.singleton ready stop out edge
      exact ⟨i, eq.le.trans (Set.singleton_subset_iff.mpr (.inr ⟨_, ⟨m, rfl⟩, rfl⟩))⟩
    obtain ⟨i, eq⟩ := not_not.mp (fun h ↦ m ⟨z.property, h⟩ : ¬ ¬ ∃ i, C i = {z.val})
    exact ⟨i, eq.le.trans Set.subset_union_left⟩
  have link (j i) (ne : sp j ≠ i) := ready.link (sp j)
    ((away j).mono_right Set.subset_union_left) i ne
  refine ⟨L, ?_, ?_, root, ?_⟩
  · rintro (x|x) (y|y) ne
    · apply Set.disjoint_left.mpr
      rintro w (rfl | ⟨u, ⟨hu, eu⟩, rfl⟩) (eq | ⟨v, ⟨hv, ev⟩, eq⟩)
      · exact ne (congrArg Sum.inl (Subtype.ext eq))
      · exact (hit v hv).1 (eq.symm ▸ x.property)
      · exact (hit u hu).1 ((show p u = y.val from eq).symm ▸ y.property)
      · exact ne (congrArg Sum.inl (Subtype.ext
          ((show u = x.val from eu).symm.trans ((inj hu hv eq.symm).trans ev))))
    · exact ((away y).mono_right (sub x)).symm
    · exact (away x).mono_right (sub y)
    · exact ready.apart (sp.injective.ne fun e ↦ ne (congrArg Sum.inr e))
  · rintro (z|j)
    · have reach (x) (hx : x ∈ R z) : Joined G (R z) z.val x := by
        rcases hx with eq | ⟨u, ⟨hu, eu⟩, rfl⟩
        · rw [show x = z.val from eq]
          exact Signed.Joined.refl (root z)
        have : u = z.val := eu
        subst u
        obtain ⟨_, _, e⟩ := hit _ hu
        exact Signed.Joined.single e (root z) (.inr ⟨_, ⟨hu, rfl⟩, rfl⟩)
      exact fun _ hx _ hy ↦ (reach _ hx).symm.trans (reach _ hy)
    · rcases ready.branch (sp j) with conn | alt
      · exact conn
      obtain ⟨x, hx⟩ := ready.active (sp j)
      obtain ⟨z, hz, path⟩ := alt x hx
      exact (Set.disjoint_left.mp (away j) path.right (.inl hz)).elim
  · rintro j (z|k) ne
    · obtain ⟨i, inside⟩ := anchor z
      have diff : sp j ≠ i := by
        rintro rfl
        obtain ⟨v, hv⟩ := ready.active (sp j)
        exact Set.disjoint_left.mp (away j) hv (sub z (inside hv))
      obtain ⟨b, x, hx, y, hy, edge⟩ := link j i diff
      exact ⟨b, x, hx, y, inside hy, edge⟩
    · exact link j _ (sp.injective.ne fun e ↦ ne (congrArg Sum.inr e.symm))

private theorem rootedSetsWithAdjacentSpares_aux_lift {u v : V} {b : 𝔽₂}
    (edge : G.adj u v b) (ok : Eligible C Z u v)
    (h : rootedSetsWithAdjacentSpares_aux_route (G.image (sink u v)) Z t) :
    rootedSetsWithAdjacentSpares_aux_route G Z t := by
  obtain ⟨L, apart, conn, root, link⟩ := h
  let π := sink u v
  refine ⟨fun i ↦ π ⁻¹' L i, ?_, ?_, ?_, fun j i ne ↦ Contraction.lift_link π (link j i ne)⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (apart ne) hx hy
  · intro i x hx y hy
    exact Contraction.lift_reach edge hx (conn i (π x) hx (π y) hy).reaches y rfl
  intro z
  change sink u v z.val ∈ L (.inl z)
  rw [Contraction.terminal ok z.property]
  exact root z

private theorem rootedSetsWithAdjacentSpares_aux_cross [Fintype V]
    (free : Free G C Z) (tight : Tight G C Z A B) (hz : Z.Nonempty)
    (routed : rootedSetsWithAdjacentSpares_aux_route (mask G B) (A ∩ B) t) :
    rootedSetsWithAdjacentSpares_aux_route G Z t := by
  obtain ⟨e, L, apart, info⟩ := crossCut G C Z A B free tight
  obtain ⟨D, sep, conn, root, link⟩ := routed
  have inside (i) : D i ⊆ B := by
    have meet : ∃ u ∈ D i, u ∈ B := by
      cases i with
      | inl z => exact ⟨_, root z, z.property.2⟩
      | inr j =>
        obtain ⟨x, hx⟩ := hz
        obtain ⟨_, _, hu, _, _, edge⟩ := link j (.inl (e ⟨x, hx⟩)) (by simp)
        exact ⟨_, hu, edge.2.1⟩
    obtain ⟨u, hu, hb⟩ := meet
    intro x hx
    obtain ⟨_, _, _, path⟩ := conn i x hx u hu
    exact Crossing.in_mask path hb
  let f : (Z ⊕ Fin t) ≃ (↥(A ∩ B) ⊕ Fin t) := Equiv.sumCongr e (Equiv.refl _)
  let add : (Z ⊕ Fin t) → Set V := Sum.elim L (fun _ ↦ ∅)
  have extra : Pairwise (fun i j ↦ Disjoint (add i) (add j)) := by
    rintro (i|i) (j|j) ne
    · exact apart (fun eq ↦ ne (congrArg Sum.inl eq))
    all_goals simp [add]
  have avoid (i j : Z ⊕ Fin t) (ne : i ≠ j) : Disjoint (add i) (D (f j)) := by
    cases i with
    | inr => simp [add]
    | inl z =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      have mem : x ∈ L z ∩ B := ⟨hx, inside _ hy⟩
      rw [(info z).2.2.2] at mem
      have eq : x = (e z).val := mem
      exact Set.disjoint_left.mp (sep (f.injective.ne ne)) (eq.symm ▸ root (e z)) hy
  let R (i) := D (f i) ∪ add i
  refine ⟨R, ?_, ?_, fun z ↦ .inr (info z).2.1, ?_⟩
  · intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (sep (f.injective.ne ne)) (avoid j i ne.symm).symm)
      (Disjoint.sup_right (avoid i j ne) (extra ne))
  · intro i
    have c := Crossing.unmask (conn (f i))
    cases i with
    | inr => simpa only [R, add, Sum.elim_inr, Set.union_empty] using c
    | inl z =>
      have hit : (e z).val ∈ L z ∩ B := (info z).2.2.2.symm ▸ Set.mem_singleton _
      exact c.union (info z).1 ⟨_, root (e z), hit.1⟩
  intro j i ne
  obtain ⟨b, x, hx, y, hy, edge⟩ := link j (f i) (f.injective.ne ne)
  exact ⟨b, x, .inl hx, y, .inl hy, edge.1⟩

private theorem rootedSetsWithAdjacentSpares_aux_ready [Fintype V] [Fintype I] (D : Set V)
    (ready : Ready G C Z) (domain : Covers D G C Z) (hz : 1 ≤ Z.ncard) (ht : 1 ≤ t)
    (large : 3 * Z.ncard / 2 + t ≤ Fintype.card I) :
    rootedSetsWithAdjacentSpares_aux_route G Z t := by
  induction D using WellFounded.induction (show WellFounded
      (fun S T : Set V ↦ S.ncard < T.ncard) from (measure fun S : Set V ↦ S.ncard).wf)
      generalizing G C Z with
  | h D ih =>
    by_cases edge : ∃ u v b, G.adj u v b ∧ Eligible C Z u v
    · obtain ⟨u, v, b, adj, good⟩ := edge
      rcases contract G C Z D u v b ready domain adj good with
        ⟨A, B, tight, _, hit⟩ | ⟨child, sub, _⟩
      · have lt : (D ∩ B).ncard < D.ncard := by
          refine Set.ncard_lt_ncard ⟨Set.inter_subset_left, ?_⟩
          intro incl
          have subset : Z ⊆ A ∩ B :=
            Set.subset_inter tight.1.2.1 ((domain.1.trans incl).trans Set.inter_subset_right)
          have eq : Z = A ∩ B := Set.eq_of_subset_of_ncard_le subset tight.2.le
          exact good.1 (eq.symm ▸ hit)
        obtain ⟨child, sub⟩ := restrict G C Z D A B ready domain tight
        exact rootedSetsWithAdjacentSpares_aux_cross ready.free tight ((Set.ncard_pos (Set.toFinite Z)).mp hz)
          (ih _ lt child sub (by rwa [tight.2]) (by rwa [tight.2]))
      have lt : (D ∩ {v}ᶜ).ncard < D.ncard := by
        refine Set.ncard_lt_ncard ⟨Set.inter_subset_left, ?_⟩
        exact fun incl ↦ (incl (domain.2.2 (G.symm adj))).2 rfl
      exact rootedSetsWithAdjacentSpares_aux_lift adj good (ih _ lt child sub hz large)
    exact rootedSetsWithAdjacentSpares_aux_finish ready
      (fun u v b adj ok ↦ edge ⟨u, v, b, adj, ok⟩) ht large

end

/-- Lemma 7.7 (Rooted sets with adjacent spares). Under the separation
condition, obtain a disjoint connected set for each root and t further
connected sets, each spare adjacent to all the other sets. -/
theorem rootedSetsWithAdjacentSpares {U : Type} [Fintype U] (r t p : ℕ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hp : 3 * r / 2 + t ≤ p) (H : SimpleGraph U)
    (C : CliqueModel H p) (X : Set U) (hX : X.ncard = r)
    (hsep : ∀ A B, Separation H A B → (A ∩ B).ncard < r → X ⊆ A →
      ∀ j, ¬ Disjoint A (C.branch j)) :
    ∃ Y : ↥X ⊕ Fin t → Set U, (Pairwise fun i j ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i, (H.induce (Y i)).Connected) ∧ (∀ x : X, Y (.inl x) ∩ X = {x.val}) ∧
      ∀ j, Disjoint (Y (.inr j)) X ∧ ∀ i, i ≠ .inr j → Adjacent H (Y (.inr j)) (Y i) := by
  let G : Signed.Net U := ⟨fun u v _ ↦ H.Adj u v, fun _ _ _ h ↦ h.symm, fun _ _ _ h ↦ h.ne⟩
  have full : Signed.Full G C.branch := by
    refine ⟨fun i ↦ Set.nonempty_coe_sort.mp (C.connected i).nonempty, C.disjoint, ?_,
      fun i j h ↦ ⟨0, C.adjacent h⟩⟩
    intro i x hx y hy
    have walk {a b : C.branch i} (w : (H.induce (C.branch i)).Walk a b) :
        Signed.Joined G (C.branch i) a.val b.val := by
      induction w with
      | @nil v => exact Signed.Joined.refl v.property
      | @cons a b _ edge _ ih =>
        exact (Signed.Joined.single (G := G) (b := 0) edge a.property b.property).trans ih
    exact walk ((C.connected i) ⟨x, hx⟩ ⟨y, hy⟩).some
  have free : Routing.Free G C.branch X := by
    rintro A B ⟨cut, sub, j, miss⟩
    have sep : Separation H A B := by
      refine ⟨Set.eq_univ_of_forall cut.cover, ?_⟩
      rintro ⟨x, hx, y, hy, edge⟩
      exact hy.2 (cut.edge (b := 0) edge hx.1 hx.2)
    rw [hX]
    exact le_of_not_gt fun h ↦ hsep A B sep h sub j miss.symm
  have ready : Routing.Ready G C.branch X :=
    ⟨full.1, full.2.1, fun i ↦ .inl (full.2.2.1 i), fun i _ ↦ full.2.2.2 i, free⟩
  obtain ⟨L, apart, conn, root, link⟩ := rootedSetsWithAdjacentSpares_aux_ready Set.univ ready
    ⟨Set.subset_univ _, fun _ ↦ Set.subset_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩
    (by rwa [hX]) ht (by rwa [hX, Fintype.card_fin])
  refine ⟨L, apart, ?_, ?_, ?_⟩
  · intro i
    have active : (L i).Nonempty := by
      cases i with
      | inl z => exact ⟨_, root z⟩
      | inr j =>
        obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite X)).mp (show 0 < X.ncard by omega)
        obtain ⟨_, u, hu, _⟩ := link j (.inl ⟨x, hx⟩) (by simp)
        exact ⟨u, hu⟩
    have := Set.nonempty_coe_sort.mpr active
    refine ⟨?_⟩
    intro x y
    exact (rootedSetsWithAdjacentSpares_aux_reach H (G := G) (fun _ _ _ h ↦ h) _
      x.property (conn i _ x.property _ y.property).reaches).choose_spec
  · intro z
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨root z, z.property⟩)
    rintro x ⟨hx, hz⟩
    by_contra ne
    exact Set.disjoint_left.mp (apart (show Sum.inl z ≠ Sum.inl (α := ↥X) (β := Fin t) ⟨x, hz⟩
      from fun h ↦ ne (congrArg Subtype.val (Sum.inl.inj h).symm))) hx (root ⟨x, hz⟩)
  · intro j
    refine ⟨Set.disjoint_left.mpr ?_, fun i ne ↦ (link j i ne).choose_spec⟩
    intro x hx hz
    exact Set.disjoint_left.mp (apart (show (Sum.inr j : ↥X ⊕ Fin t) ≠ .inl ⟨x, hz⟩ by simp))
      hx (root ⟨x, hz⟩)

end GroupOptimization.DeltaModularIP
end
