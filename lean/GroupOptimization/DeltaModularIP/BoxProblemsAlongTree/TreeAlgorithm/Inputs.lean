import GroupOptimization.DeltaModularIP.BoxProblemsAtBoundedRatio
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.CountingInterfaceValues
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.InterfaceTableRule

/-!
# Theorem 1.3. Spaces along a tree

The estimate on B follows from a sink of the oriented tree and Lemma 4.2.
It holds for every translate and width, independently of the algorithm.

For the algorithm, a trial with guess j caps each directed edge table at
|G| j entries. Each round computes every available message and tries every
root. After v rounds a minimizing root succeeds if j ≥ B. Starting at zero
and increasing j thus gives a polynomial bound without knowing B.

At a leaf, Lemma 4.2 selects rows and solves the corresponding systems.
For every consistent system and every group label, the call to Theorem 1.2
uses the translate of the section through the returned solution.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module Shared
open scoped Classical

variable {n v r : ℕ}

/-! ### Equations on a shore -/

private theorem boxProblemsAlongTree_aux_equations (L : RationalSpace (Fin n)) :
    ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin n) ℤ), kernel Q = L ∧ r ≤ n := by
  obtain ⟨Q, hQ⟩ := Cap.exists_presentation (Binary.dual L)
  refine ⟨_, Q, ?_, ?_⟩
  · change LinearMap.ker (Q.map (Int.castRingHom ℚ)).mulVecLin = L
    rw [← Cap.dual_rowSpace, hQ.2, Binary.dual_dual]
  · rw [Binary.finrank_dual, Fintype.card_fin]
    exact Nat.sub_le _ _

private theorem boxProblemsAlongTree_aux_pin {E : Type} (L : RationalSpace E)
    (S : Set E) (z : E → ℚ) (hz : Binary.restrictCoords ℚ Sᶜ z = 0) :
    Binary.restrictCoords ℚ S z ∈ sect L S ↔ z ∈ L := by
  rw [sect_eq, Binary.mem_sectionSpace]
  refine ⟨?_, fun h ↦ ⟨z, h, hz, rfl⟩⟩
  rintro ⟨x, hx, hx₀, h⟩
  suffices x = z from this ▸ hx
  funext i
  by_cases hi : i ∈ S
  · exact congrFun h ⟨i, hi⟩
  · exact (congrFun hx₀ ⟨i, hi⟩).trans (congrFun hz ⟨i, hi⟩).symm

/-- Restrict the columns of a system for a section to obtain a system
for a smaller section, without changing any entry. -/
private theorem boxProblemsAlongTree_aux_light {L : RationalSpace (Fin n)}
    {S X : Set (Fin n)} {c : ℝ} (h : SpaceTree.Light L S c) (sub : X ⊆ S) :
    SpaceTree.Light L X c := by
  obtain ⟨m, Q, hk, hb⟩ := h
  let f : X → S := Set.inclusion sub
  refine ⟨m, Q.submatrix id f, ?_, fun i j ↦ hb i (f j)⟩
  ext x
  obtain ⟨z, hz, rfl⟩ := Binary.exists_zero_extension X x
  have hs : Binary.restrictCoords ℚ Sᶜ z = 0 :=
    funext fun i ↦ congrFun hz ⟨i, fun hi ↦ i.property (sub hi)⟩
  rw [boxProblemsAlongTree_aux_pin _ _ _ hz, ← boxProblemsAlongTree_aux_pin _ _ _ hs, ← hk]
  simp only [kernel, LinearMap.mem_ker, mulVecLin_apply]
  suffices overQ (Q.submatrix id f) *ᵥ Binary.restrictCoords ℚ X z =
      overQ Q *ᵥ Binary.restrictCoords ℚ S z by rw [this]
  funext i
  unfold mulVec dotProduct
  refine Fintype.sum_of_injective f (Set.inclusion_injective sub) _ _ ?_ (fun _ ↦ rfl)
  intro j hj
  have h : (j : Fin n) ∉ X := fun hx ↦ hj ⟨⟨j, hx⟩, rfl⟩
  exact mul_eq_zero_of_right _ (congrFun hz ⟨j, h⟩)

private theorem boxProblemsAlongTree_aux_sup {s : Set ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ m ∈ s, (m : ℝ) ≤ a) : ((sSup s : ℕ) : ℝ) ≤ a := by
  have hb : sSup s ≤ ⌊a⌋₊ := csSup_le' fun m hm ↦ Nat.le_floor (h m hm)
  exact (Nat.cast_le.mpr hb).trans (Nat.floor_le ha)

def boxProblemsAlongTree_aux_order (C : Set (Fin v)) :
    Fin C.toFinset.card ≃ C :=
  (C.toFinset.orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset)

/-- The classes in the definition of ω inject into the values counted
in Lemma 4.2. Use the full fibers in that lemma to check injectivity. -/
private theorem boxProblemsAlongTree_aux_omega {L : RationalSpace (Fin n)}
    (y₀ : Fin n → ℚ) (W : ℕ) (S : Set (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (h : SpaceTree.Light L S c) :
    (ω L y₀ W S : ℝ) ≤ (1 + n * c * W) ^ conn L S := by
  obtain ⟨r, Q, hQ, hr⟩ := boxProblemsAlongTree_aux_equations L
  obtain ⟨s, Q', hk, he⟩ := h
  have hker : kernel Q' ⊓ proj L S = sect L S := by
    rw [hk]
    exact inf_eq_left.mpr (Binary.sectionSpace_le_project _ _)
  obtain ⟨_,_,_,_,_,listing⟩ := countingInterfaceValues
  obtain ⟨I,_,hI⟩ := listing L Q S Q' (Equiv.refl _) (boxProblemsAlongTree_aux_order S)
    hQ (by simpa using hr) hker
  unfold ω
  refine boxProblemsAlongTree_aux_sup (by positivity) ?_
  rintro m ⟨a, y, hy, hdiff⟩
  let b : S → ℤ := fun j ↦ a j + (W : ℤ)
  obtain ⟨hfin, hcount, _, hsol, hfib, _⟩ := hI y₀ c hc he a b W
    (fun j ↦ by simp [b]) (fun j ↦ by simp [b])
  let V := Interface.values L y₀ S Q a b
  let f : Fin m → Fin r → ℤ := fun i ↦ Q.submatrix id Subtype.val *ᵥ y i
  have mem (i : Fin m) : f i ∈ V :=
    ⟨y i, (hy i).1, fun j ↦ ((hy i).2 j).1, fun j ↦ ((hy i).2 j).2, rfl⟩
  let y' (i : Fin m) (j : S) := (y i j : ℚ)
  have fiber (i : Fin m) :
      y' i ∈ Interface.fiber L y₀ S Q (fun t ↦ (f i t : ℚ)) := by
    refine ⟨(hy i).1, ?_⟩
    exact funext fun t ↦
      ((Int.castRingHom ℚ).map_mulVec (Q.submatrix id Subtype.val) (y i) t).symm
  have inj : Function.Injective f := by
    intro i j hij
    obtain ⟨τ, hτ, ht⟩ := hfib _ (mem i)
    have hi := fiber i
    have hj := fiber j
    rw [← hij] at hj
    rw [← ht] at hi hj
    obtain ⟨x, hx, _⟩ := hsol τ hτ ⟨_, hi⟩
    rw [hx] at hi hj
    by_contra hne
    apply hdiff hne
    change y' i - y' j ∈ sect L S
    simpa only [sub_sub_sub_cancel_right] using (sect L S).sub_mem hi hj
  have hcard : m ≤ V.ncard := by
    simpa using Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := V) f
      (fun i _ ↦ mem i) inj.injOn hfin
  exact (Nat.cast_le.mpr hcard).trans (by simpa using hcount)

/-! ### Choosing a root for the estimate -/

private theorem boxProblemsAlongTree_aux_sides (T : SpaceTree n v) (u w x : Fin v) :
    x ∈ T.side u w ∨ x ∈ T.side w u := by
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (T.tree.connected u x)
  induction h with
  | refl => exact .inl SimpleGraph.Reachable.rfl
  | @tail a b _ hab ih =>
    by_cases e : s(a, b) = s(u, w)
    · rcases Sym2.eq_iff.mp e with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inr SimpleGraph.Reachable.rfl
      · exact .inl SimpleGraph.Reachable.rfl
    · have h' : (T.graph.deleteEdges {s(u,w)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab, e⟩
      unfold SpaceTree.side at *
      rw [show s(w,u) = s(u,w) from Sym2.eq_swap] at ih ⊢
      exact ih.imp (fun ha ↦ SimpleGraph.Reachable.trans ha h'.reachable)
        (fun ha ↦ SimpleGraph.Reachable.trans ha h'.reachable)

private theorem boxProblemsAlongTree_aux_avoid (T : SpaceTree n v) {x y u w : Fin v}
    (avoid : u ∉ T.side x y) (z : Fin v) (hz : z ∈ T.side x y) :
    (T.graph.deleteEdges {s(u,w)}).Reachable x z := by
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (show (T.graph.deleteEdges {s(x,y)}).Reachable x z from hz)
  clear hz
  induction h with
  | refl => exact .rfl
  | @tail a b h hab ih =>
    have ha := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr h
    refine ih.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
      ⟨(SimpleGraph.deleteEdges_adj.mp hab).1, ?_⟩))
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact avoid ha
    · exact avoid (ha.trans hab.reachable)

/-- A connected component avoiding u cannot cross uw. -/
private theorem boxProblemsAlongTree_aux_nested (T : SpaceTree n v) {x y u w : Fin v}
    (avoid : u ∉ T.side x y) :
    T.side x y ⊆ T.side u w ∨ T.side x y ⊆ T.side w u := by
  have reach := boxProblemsAlongTree_aux_avoid (w := w) T avoid
  rcases boxProblemsAlongTree_aux_sides T u w x with h | h
  · exact .inl fun z hz ↦ SimpleGraph.Reachable.trans h (reach z hz)
  · right
    unfold SpaceTree.side at h ⊢
    rw [show s(w,u) = s(u,w) from Sym2.eq_swap] at h ⊢
    exact fun z hz ↦ SimpleGraph.Reachable.trans h (reach z hz)

/-- Orient toward the non-light shore whenever there is one. The endpoint
inside a smallest such component is a sink for all the forced orientations. -/
private theorem boxProblemsAlongTree_aux_sink (T : SpaceTree n v)
    (L : RationalSpace (Fin n)) {c : ℝ}
    (he : ∀ u w, T.graph.Adj u w →
      SpaceTree.Light L (T.shore u w) c ∨ SpaceTree.Light L (T.shore w u) c) :
    ∃ o, ∀ x y, T.graph.Adj x y → o ∉ T.side x y → SpaceTree.Light L (T.shore x y) c := by
  let bad : Set (Fin v × Fin v) :=
    {e | T.graph.Adj e.1 e.2 ∧ ¬SpaceTree.Light L (T.shore e.1 e.2) c}
  by_cases h : bad.Nonempty
  · obtain ⟨⟨u,w⟩, ⟨hadj, hbad⟩, hmin⟩ :=
      Set.exists_min_image bad (fun e ↦ (T.side e.1 e.2).ncard) (Set.toFinite _) h
    refine ⟨u, ?_⟩
    intro x y hxy avoid
    rcases boxProblemsAlongTree_aux_nested (w := w) T avoid with hs | hs
    · by_contra hn
      have lt : (T.side x y).ncard < (T.side u w).ncard :=
        Set.ncard_lt_ncard ⟨hs, fun sub ↦ avoid (sub SimpleGraph.Reachable.rfl)⟩
      exact lt.not_ge (hmin (x,y) ⟨hxy, hn⟩)
    · exact boxProblemsAlongTree_aux_light ((he u w hadj).resolve_left hbad)
        (Set.preimage_mono hs)
  · exact ⟨T.tree.connected.nonempty.some, fun x y hxy _ ↦
      by_contra fun hn ↦ h ⟨(x,y), hxy, hn⟩⟩

theorem boxProblemsAlongTree_aux_bound (T : SpaceTree n v)
    (L : RationalSpace (Fin n)) (y₀ : Fin n → ℚ) (W k : ℕ)
    (c : ℝ) (hc : 0 ≤ c) (he : T.EquationCriterion L k c) :
    (T.B L y₀ W : ℝ) ≤ (1 + n * c * W)^k := by
  obtain ⟨o, ho⟩ := boxProblemsAlongTree_aux_sink T L fun u w h ↦ (he u w h).2
  have hbase : 1 ≤ 1 + (n : ℝ) * c * W := le_add_of_nonneg_right (by positivity)
  have hmin : T.B L y₀ W ≤ T.rootBound L y₀ W o :=
    csInf_le (OrderBot.bddBelow _) (Set.mem_range_self o)
  refine (Nat.cast_le.mpr hmin).trans ?_
  rw [SpaceTree.rootBound, Nat.cast_max, Nat.cast_one]
  refine max_le (one_le_pow₀ hbase) (boxProblemsAlongTree_aux_sup (by positivity) ?_)
  rintro _ ⟨x,y,hxy,avoid,rfl⟩
  exact (boxProblemsAlongTree_aux_omega y₀ W _ hc (ho x y hxy avoid)).trans
    (pow_le_pow_right₀ hbase (he x y hxy).1)

/-! ### Sizes of the tables passed toward a root -/

private theorem boxProblemsAlongTree_aux_separate {L : RationalSpace (Fin n)}
    {Q : Matrix (Fin r) (Fin n) ℤ} (hQ : kernel Q = L)
    {S : Set (Fin n)} {x y : Fin n → ℤ}
    (hx : ∀ i ∉ S, x i = 0) (hy : ∀ i ∉ S, y i = 0) :
    Q *ᵥ x = Q *ᵥ y ↔ (fun i : S ↦ (x i : ℚ) - y i) ∈ sect L S := by
  let z : Fin n → ℚ := fun i ↦ (x i : ℚ) - y i
  have h : Binary.restrictCoords ℚ Sᶜ z = 0 := by
    funext i
    simp [z, hx i i.property, hy i i.property]
  change _ ↔ Binary.restrictCoords ℚ S z ∈ sect L S
  rw [boxProblemsAlongTree_aux_pin _ _ _ h, ← hQ, kernel, LinearMap.mem_ker,
    mulVecLin_apply]
  have cz : z = Int.castRingHom ℚ ∘ (x - y) := by
    ext i
    simp [z]
  rw [cz, ← sub_eq_zero, ← mulVec_sub]
  have ce := funext ((Int.castRingHom ℚ).map_mulVec Q (x-y))
  change _ ↔ Q.map (Int.castRingHom ℚ) *ᵥ _ = 0
  rw [← ce]
  simp [funext_iff]

private theorem boxProblemsAlongTree_aux_reps {L : RationalSpace (Fin n)}
    (y₀ : Fin n → ℚ) {W : ℕ} (S : Set (Fin n)) {m : ℕ}
    (a : S → ℤ) (y : Fin m → S → ℤ)
    (hy : ∀ i, (fun j ↦ (y i j : ℚ) - y₀ j) ∈ proj L S ∧
      ∀ j, a j ≤ y i j ∧ y i j ≤ a j + (W : ℤ))
    (hd : Pairwise fun i j ↦ (fun e ↦ (y i e : ℚ) - y j e) ∉ sect L S) :
    m ≤ ω L y₀ W S := by
  refine le_csSup ⟨(W + 1) ^ Fintype.card S, ?_⟩ ⟨a, y, hy, hd⟩
  rintro t ⟨b, z, hz, hne⟩
  let f : Fin t → S → Fin (W + 1) := fun i j ↦
    ⟨(z i j - b j).toNat, by have := (hz i).2 j; omega⟩
  have inj : Function.Injective f := by
    intro i j hij
    by_contra h
    apply hne h
    suffices z i = z j by
      simp only [this, sub_self]
      exact (sect L S).zero_mem
    funext e
    have he : (z i e - b e).toNat = (z j e - b e).toNat :=
      congrArg Fin.val (congrFun hij e)
    have := (hz i).2 e
    have := (hz j).2 e
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

private theorem boxProblemsAlongTree_aux_card {L : RationalSpace (Fin n)}
    {Q : Matrix (Fin r) (Fin n) ℤ} (hQ : kernel Q = L)
    {B : Box n} {W : ℕ} {S : Set (Fin n)}
    {t : Finset (Fin n → ℤ)} (ht : Interface.Best Q B (Interface.Points B L S) t)
    {a b : Fin n → ℤ} (ha : B.lower = some ∘ a) (hb : B.upper = some ∘ b)
    (hw : ∀ i, b i - a i ≤ (W : ℤ)) :
    t.card ≤ B.labels.m * ω L B.y₀.val W S := by
  let F := fun g : B.labels.G ↦ t.filter (fun x ↦ label B.labels x = g)
  have bound (g : B.labels.G) : (F g).card ≤ ω L B.y₀.val W S := by
    let e := (F g).equivFin.symm
    let z := fun i ↦ (e i).val
    have hz (i) : z i ∈ t ∧ label B.labels (z i) = g :=
      Finset.mem_filter.mp (e i).property
    have hp (i) := ht.1 (hz i).1
    refine boxProblemsAlongTree_aux_reps _ _ (fun i ↦ a i) (fun i j ↦ z i j) ?_ ?_
    · intro i
      refine ⟨(hp i).2.1, fun j ↦ ⟨(hp i).2.2.1 _ j.property _ (by rw [ha]; rfl), ?_⟩⟩
      exact ((hp i).2.2.2 _ j.property (b j) (by rw [hb]; rfl)).trans
        (by have := hw j; omega)
    · intro i j hne h
      have heq := (boxProblemsAlongTree_aux_separate hQ (hp i).1 (hp j).1).mpr h
      exact hne (e.injective (Subtype.ext (ht.2.1 (hz i).1 (hz j).1
        (Prod.ext heq ((hz i).2.trans (hz j).2.symm)))))
  have hsub : t ⊆ Finset.univ.biUnion F :=
    fun y hy ↦ Finset.mem_biUnion.mpr
      ⟨label B.labels y, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hm : Fintype.card B.labels.G = B.labels.m := by
    rw [← Fintype.card_congr B.labels.e, Fintype.card_fin]
  simpa only [Finset.card_univ, hm] using
    Finset.card_biUnion_le_card_mul Finset.univ F _ (fun g _ ↦ bound g)

private theorem boxProblemsAlongTree_aux_rootBound (T : SpaceTree n v)
    (L : RationalSpace (Fin n)) (y₀ : Fin n → ℚ) (W : ℕ) :
    ∃ o, ∀ x y, T.graph.Adj x y → o ∉ T.side x y →
      ω L y₀ W (T.shore x y) ≤ T.B L y₀ W := by
  have hn : (Set.range (T.rootBound L y₀ W)).Nonempty :=
    ⟨_, Set.mem_range_self T.tree.connected.nonempty.some⟩
  obtain ⟨o, ho⟩ := Nat.sInf_mem hn
  refine ⟨o, ?_⟩
  intro x y hxy avoid
  rw [SpaceTree.B, ← ho]
  refine le_max_of_le_right (le_csSup ?_ ⟨x, y, hxy, avoid, rfl⟩)
  have hf := Set.finite_range (fun p : Fin v × Fin v ↦ ω L y₀ W (T.shore p.1 p.2))
  exact hf.bddAbove.mono (by rintro _ ⟨u,w,_,_,rfl⟩; exact ⟨(u,w), rfl⟩)

/-! ### The partition at a vertex -/

private theorem boxProblemsAlongTree_aux_bridge {T : SpaceTree n v} {u x : Fin v}
    (h : T.graph.Adj x u) : u ∉ T.side x u :=
  SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    T.tree.isAcyclic h)

private theorem boxProblemsAlongTree_aux_child {T : SpaceTree n v} {x u w : Fin v}
    (hx : T.graph.Adj x u) (h : x ≠ w) : T.side x u ⊂ T.side u w := by
  have avoid := boxProblemsAlongTree_aux_bridge (T := T) hx
  have edge : (T.graph.deleteEdges {s(u,w)}).Adj u x :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hx.symm, fun he ↦
      (Sym2.eq_iff.mp he).elim (fun a ↦ h a.2) (fun a ↦ hx.ne a.2)⟩
  exact ⟨fun z hz ↦ edge.reachable.trans (boxProblemsAlongTree_aux_avoid T avoid z hz),
    fun sub ↦ avoid (sub SimpleGraph.Reachable.rfl)⟩

private theorem boxProblemsAlongTree_aux_cover (T : SpaceTree n v) (u w z : Fin v)
    (h : z ∈ T.side u w) :
    z = u ∨ ∃ x, T.graph.Adj x u ∧ x ≠ w ∧ z ∈ T.side x u := by
  have ht := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (show (T.graph.deleteEdges {s(u,w)}).Reachable u z from h)
  clear h
  induction ht with
  | refl => exact .inl rfl
  | @tail a b _ hab ih =>
    obtain ⟨edge, hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
    by_cases hb : b = u
    · exact .inl hb
    right
    rcases ih with rfl | ⟨x, hx, h, ha⟩
    · exact ⟨b, edge.symm, fun e ↦ hne (by rw [e]; rfl), SimpleGraph.Reachable.rfl⟩
    · have hu : a ≠ u := fun e ↦ boxProblemsAlongTree_aux_bridge (T := T) hx (e ▸ ha)
      refine ⟨x, hx, h, SimpleGraph.Reachable.trans ha (SimpleGraph.Adj.reachable
        (SimpleGraph.deleteEdges_adj.mpr ⟨edge, ?_⟩))⟩
      exact fun e ↦ (Sym2.eq_iff.mp e).elim (fun t ↦ hb t.2) (fun t ↦ hu t.1)

def boxProblemsAlongTree_aux_inputs (T : SpaceTree n v) (u w : Fin v) :
    Set (Fin v) :=
  {x | (x = u ∧ (T.part u).Nonempty) ∨ (T.graph.Adj x u ∧ x ≠ w)}

def boxProblemsAlongTree_aux_part (T : SpaceTree n v) (u x : Fin v) :=
  if x = u then T.part u else T.shore x u

/-- The root is represented by taking its parent equal to itself. The same
partition then works for an internal root, a leaf root and a singleton tree. -/
theorem boxProblemsAlongTree_aux_partition (T : SpaceTree n v) (u w : Fin v) :
    let C := boxProblemsAlongTree_aux_inputs T u w
    let P := fun i ↦ boxProblemsAlongTree_aux_part T u (boxProblemsAlongTree_aux_order C i)
    C.toFinset.card ≤ 3 ∧ (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = T.shore u w := by
  let C := boxProblemsAlongTree_aux_inputs T u w
  let F (x : Fin v) := if x = u then T.part u else T.shore x u
  have hc : C.ncard ≤ 3 := by
    by_cases hp : (T.part u).Nonempty
    · have hs : C ⊆ insert u (T.graph.neighborSet u) := by
        rintro x (⟨rfl, _⟩ | ⟨hx, _⟩)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hx.symm
      have hd := (T.parts u).mpr hp
      exact (Set.ncard_le_ncard hs).trans
        ((Set.ncard_insert_le _ _).trans (by omega))
    · have hs : C ⊆ T.graph.neighborSet u := fun _ h ↦
        (h.resolve_left fun a ↦ hp a.2).1.symm
      exact (Set.ncard_le_ncard hs).trans (T.degree u)
  have desc (x : Fin v) (hx : x ∈ C) (j : Fin n) (hj : j ∈ F x) :
      (x = u ∧ T.leaf j = u) ∨ (T.graph.Adj x u ∧ x ≠ w ∧ T.leaf j ∈ T.side x u) := by
    rcases hx with ⟨rfl, _⟩ | ⟨hadj, hne⟩
    · rw [show F x = T.part x from ite_eq_left rfl] at hj
      exact .inl ⟨rfl, hj⟩
    · rw [show F x = T.shore x u from ite_eq_right hadj.ne] at hj
      exact .inr ⟨hadj, hne, hj⟩
  let e := boxProblemsAlongTree_aux_order C
  change C.toFinset.card ≤ 3 ∧ (Pairwise fun i j ↦ Disjoint (F (e i)) (F (e j))) ∧
    (⋃ i, F (e i)) = T.shore u w
  refine ⟨?_, ?_, ?_⟩
  · simpa [Set.ncard_eq_toFinset_card'] using hc
  · intro i j hne
    have ne : (e i).val ≠ (e j).val := fun h ↦ hne (e.injective (Subtype.ext h))
    apply Set.disjoint_left.mpr
    intro k hi hj
    rcases desc _ (e i).property k hi with ⟨h, hk⟩ | ⟨ha, _, hk⟩ <;>
      rcases desc _ (e j).property k hj with ⟨h', hk'⟩ | ⟨ha', _, hk'⟩
    · exact ne (h.trans h'.symm)
    · exact boxProblemsAlongTree_aux_bridge (T := T) ha' (hk ▸ hk')
    · exact boxProblemsAlongTree_aux_bridge (T := T) ha (hk' ▸ hk)
    · have sub := boxProblemsAlongTree_aux_child (T := T) ha ne
      have reach : (T.graph.deleteEdges {s((e j).val,u)}).Reachable u (T.leaf k) := by
        have hm : T.leaf k ∈ T.side u (e j) := sub.1 hk
        unfold SpaceTree.side at hm
        rwa [Sym2.eq_swap]
      exact boxProblemsAlongTree_aux_bridge (T := T) ha'
        (SimpleGraph.Reachable.trans hk' reach.symm)
  · ext k
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases desc _ (e i).property _ hi with ⟨_, hk⟩ | ⟨ha, hn, hk⟩
      · change T.leaf k ∈ T.side u w
        rw [hk]
        exact SimpleGraph.Reachable.rfl
      · exact (boxProblemsAlongTree_aux_child (T := T) ha hn).1 hk
    · intro hk
      suffices ∃ x : C, k ∈ F x by
        obtain ⟨x, hx⟩ := this
        exact ⟨e.symm x, by rwa [e.apply_symm_apply]⟩
      rcases boxProblemsAlongTree_aux_cover T u w (T.leaf k) hk with h | ⟨x, hx, hn, h⟩
      · refine ⟨⟨u, .inl ⟨rfl, k, h⟩⟩, ?_⟩
        change k ∈ F u
        rwa [show F u = T.part u from ite_eq_left rfl]
      · refine ⟨⟨x, .inr ⟨hx, hn⟩⟩, ?_⟩
        change k ∈ F x
        rwa [show F x = T.shore x u from ite_eq_right hx.ne]

open GroupSFM.Machine

/-! ### Width and finite answers -/

private theorem boxProblemsAlongTree_aux_words {q : Program} {x y : Value} {t : Cost}
    (h : q.Exec x t y) : x.words ≤ t.time ∧ y.words ≤ t.time := by
  induction h with
  | code he =>
    have hs := Seed.Euclidean.integer_sized he
    exact ⟨hs.2.1, hs.2.2.2.1⟩
  | pair _ _ ih jh =>
    simp only [Value.words, Cost.pair, Cost.join]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ m b z _ _ ih jh =>
    have hs : ∑ i, (z i).words ≤ ∑ i, (b i).time := Finset.sum_le_sum fun i _ ↦ (jh i).2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (m+1)
    simp only [Value.words, Cost.join, Cost.many]
    omega
  | @loop _ _ _ _ _ b m c z _ _ _ ih jh kh =>
    cases m with
    | zero =>
      simp only [Cost.join]
      omega
    | succ m =>
      have hlast : (z (m+1)).words ≤ (Cost.many c).time :=
        (kh ⟨m, Nat.lt_succ_self m⟩).2.trans
          (Cost.many_le (a := c) ⟨m, Nat.lt_succ_self m⟩).1
      simp only [Cost.join]
      omega
  | @whileLoop _ _ m last z a b _ _ _ ih _ kh =>
    cases m with
    | zero => simp only [Cost.join]; omega
    | succ m =>
      have hfirst : (z 0).words ≤ (Cost.many fun i ↦ (a i).join (b i)).time :=
        (ih 0).1.trans ((show (a 0).time ≤ ((a 0).join (b 0)).time by
          simp only [Cost.join]; omega).trans (Cost.many_le (a := fun i ↦ (a i).join (b i)) 0).1)
      simp only [Cost.join] at *
      omega

private theorem boxProblemsAlongTree_aux_bounded {B : Box n} {L : RationalSpace (Fin n)}
    (hb : B.Bounded) (x w : Fin n → ℤ) : ¬B.Correct L (.unbounded x w) := by
  rintro ⟨_, _, hp, _, h⟩
  have hw : w = 0 := by
    funext i
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hb i).1
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp (hb i).2
    have lo (t) := (h t).2.1.1 i a ha
    have hi (t) := (h t).2.1.2 i b hb'
    simp only [Pi.add_apply, Pi.smul_apply] at lo hi
    simp only [nsmul_eq_mul] at lo hi
    change w i = 0
    rcases lt_trichotomy (w i) 0 with hn | hz | hpos
    · specialize lo ((x i - a).toNat + 1)
      have hneg : w i ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hneg
        (show (0 : ℤ) ≤ ↑((x i - a).toNat + 1) by positivity)
      rw [mul_neg_one] at this
      omega
    · exact hz
    · specialize hi ((b - x i).toNat + 1)
      have hpos' : 1 ≤ w i := by omega
      have := mul_le_mul_of_nonneg_left hpos'
        (show (0 : ℤ) ≤ ↑((b - x i).toNat + 1) by positivity)
      rw [mul_one] at this
      omega
  simp [hw] at hp

/-! ### Leaf subproblems with zeros outside the part -/

def boxProblemsAlongTree_aux_presentation (Q : Matrix (Fin r) (Fin n) ℤ)
    (S : Set (Fin n)) : Presentation n (r + n) :=
  .equations ((Q.fromRows (diagonal fun i ↦ if i ∈ S then 0 else 1)).submatrix
    finSumFinEquiv.symm id)

private theorem boxProblemsAlongTree_aux_describes (L : RationalSpace (Fin n))
    {Q : Matrix (Fin r) (Fin n) ℤ} (hQ : kernel Q = L) (S : Set (Fin n)) :
    (boxProblemsAlongTree_aux_presentation Q S).Describes (Binary.padded S (sect L S)) := by
  let d : Fin n → ℤ := fun i ↦ if i ∈ S then 0 else 1
  let A := (Q.fromRows (diagonal d)).submatrix finSumFinEquiv.symm id
  change kernel A = _
  ext z
  have left (i : Fin r) :
      (overQ A *ᵥ z) (finSumFinEquiv (Sum.inl i)) = (overQ Q *ᵥ z) i := by
    simp only [mulVec, A, overQ, map_apply, submatrix_apply, Equiv.symm_apply_apply]
    rfl
  have right (i : Fin n) :
      (overQ A *ᵥ z) (finSumFinEquiv (Sum.inr i)) = (d i : ℚ) * z i := by
    rw [← mulVec_diagonal (fun j ↦ (d j : ℚ)) z i]
    simp only [mulVec, A, overQ, map_apply, submatrix_apply, Equiv.symm_apply_apply]
    apply congrArg (fun row ↦ row ⬝ᵥ z)
    funext j
    by_cases hij : i = j <;> simp [hij]
  rw [Binary.padded, Binary.mem_cutSum, Submodule.mem_bot, kernel, LinearMap.mem_ker,
    mulVecLin_apply]
  constructor
  · intro hz
    have off : Binary.restrictCoords ℚ Sᶜ z = 0 := by
      funext i
      simpa [hz, d, show i.val ∉ S from i.property] using (right i).symm
    refine ⟨(boxProblemsAlongTree_aux_pin _ _ _ off).mpr ?_, off⟩
    rw [← hQ, kernel, LinearMap.mem_ker, mulVecLin_apply]
    exact funext fun i ↦ (left i).symm.trans (congrFun hz _)
  · rintro ⟨h, off⟩
    have hz := (boxProblemsAlongTree_aux_pin _ _ _ off).mp h
    rw [← hQ, kernel, LinearMap.mem_ker, mulVecLin_apply] at hz
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => rw [left, hz]; rfl
    | inr j =>
      rw [right]
      by_cases hj : j ∈ S
      · simp [d, hj]
      · exact mul_eq_zero_of_right _ (congrFun off ⟨j, hj⟩)

private theorem boxProblemsAlongTree_aux_restrict {S : Set (Fin n)}
    {A : Matrix (Fin r) (Fin n) ℤ} (x : Fin n → ℚ)
    (hx : Binary.restrictCoords ℚ Sᶜ x = 0) :
    overQ (A.submatrix id (Subtype.val : S → Fin n)) *ᵥ Binary.restrictCoords ℚ S x =
      overQ A *ᵥ x :=
  funext fun i ↦ (Binary.dotProduct_restrictCoords S (overQ A i) x hx).symm

private theorem boxProblemsAlongTree_aux_small {L : RationalSpace (Fin n)}
    {S : Set (Fin n)} {A : Matrix (Fin r) (Fin n) ℤ}
    (ha : kernel A = Binary.padded S (sect L S)) :
    kernel (A.submatrix id (Subtype.val : S → Fin n)) = sect L S := by
  ext x
  obtain ⟨z, hz, rfl⟩ := Binary.exists_zero_extension S x
  rw [kernel, LinearMap.mem_ker, mulVecLin_apply, boxProblemsAlongTree_aux_restrict z hz]
  change z ∈ kernel A ↔ _
  rw [ha, Binary.padded, Binary.mem_cutSum, Submodule.mem_bot, and_iff_left hz]

def boxProblemsAlongTree_aux_query (B : Box n) (S : Set (Fin n))
    (x : IP.Fractions n) (g : B.labels.G) : Box n :=
  { B with
    y₀ := x
    lower := fun i ↦ if i ∈ S then B.lower i else some 0
    upper := fun i ↦ if i ∈ S then B.upper i else some 0
    labels := { B.labels with r := g } }

private theorem boxProblemsAlongTree_aux_query_iff (B : Box n)
    (L : RationalSpace (Fin n)) (S : Set (Fin n)) (x : IP.Fractions n)
    (off : Binary.restrictCoords ℚ Sᶜ x.val = 0)
    (hx : (fun i : S ↦ x.val i - B.y₀.val i) ∈ proj L S)
    (g : B.labels.G) (z : Fin n → ℤ) :
    (boxProblemsAlongTree_aux_query B S x g).Feasible (Binary.padded S (sect L S)) z ↔
      z ∈ Interface.Points B L S ∧ label B.labels z = g ∧
      (fun i : S ↦ (z i : ℚ) - x.val i) ∈ sect L S := by
  constructor
  · rintro ⟨h, ⟨lo, hi⟩, hlabel⟩
    have hz : ∀ i ∉ S, z i = 0 := by
      intro i h
      exact le_antisymm (hi i 0 (ite_eq_right h)) (lo i 0 (ite_eq_right h))
    have hdiff : (fun i : S ↦ (z i : ℚ) - x.val i) ∈ sect L S := (Binary.mem_cutSum.mp h).1
    refine ⟨⟨hz, ?_, ?_, ?_⟩, hlabel, hdiff⟩
    · have h' := (proj L S).add_mem (Binary.sectionSpace_le_project L S hdiff) hx
      simpa only [Pi.add_def, sub_add_sub_cancel] using h'
    · exact fun i hi a ha ↦ lo i a ((ite_eq_left hi).trans ha)
    · exact fun i h a ha ↦ hi i a ((ite_eq_left h).trans ha)
  · rintro ⟨⟨hz, _, lo, hi⟩, hlabel, hdiff⟩
    refine ⟨Binary.mem_cutSum.mpr ⟨hdiff, ?_⟩, ⟨?_, ?_⟩, hlabel⟩
    · rw [Submodule.mem_bot]
      funext i
      have hx₀ : x.val i = 0 := congrFun off i
      simp [boxProblemsAlongTree_aux_query, hx₀, hz i i.property]
    · intro i a ha
      by_cases h : i ∈ S
      · exact lo i h a (by simpa [boxProblemsAlongTree_aux_query, h] using ha)
      · simp [boxProblemsAlongTree_aux_query, h] at ha
        simp [hz i h, ha.symm]
    · intro i a ha
      by_cases h : i ∈ S
      · exact hi i h a (by simpa [boxProblemsAlongTree_aux_query, h] using ha)
      · simp [boxProblemsAlongTree_aux_query, h] at ha
        simp [hz i h, ha.symm]

/-- The two programs used at a leaf. The row count returned by the first
call is bounded by its operation count, even for dependent equations. -/
def boxProblemsAlongTree_aux_leafPrograms (D g : ℕ)
    (chart solve : Program) (d e f j : ℕ) : Prop :=
  ∀ {n r : ℕ} (L : RationalSpace (Fin n)) (Q : Matrix (Fin r) (Fin n) ℤ)
    (S : Set (Fin n)), kernel Q = L → μ (sect L S) ≤ D →
    let A := boxProblemsAlongTree_aux_presentation Q S
    (StrongRun chart d f (n + (r+n)) (.pair (.idx n) A.input) fun out ↦
      ∃ (b s : ℕ) (Φ : Matrix (Fin n) (Fin b) ℤ) (M : Matrix (Fin s) (Fin n) ℤ),
        out = .pair (.integerMatrix Φ) (.integerMatrix M) ∧ s ≤ (n + (r+n) + 2)^d ∧
        kernel (M.submatrix id (Subtype.val : S → Fin n)) = sect L S ∧
        EntriesAtMost (M.submatrix id (Subtype.val : S → Fin n)) D) ∧
    ∀ (B : Box n), B.labels.m ≤ g → B.Bounded →
    ∀ (x : IP.Fractions n), Binary.restrictCoords ℚ Sᶜ x.val = 0 →
    (fun i : S ↦ x.val i - B.y₀.val i) ∈ proj L S → ∀ a : B.labels.G,
    let C := boxProblemsAlongTree_aux_query B S x a
    let P := fun z ↦ z ∈ Interface.Points B L S ∧ label B.labels z = a ∧
      (fun i : S ↦ (z i : ℚ) - x.val i) ∈ sect L S
    StrongRun solve e j (n + (r+n)) (C.problemInput A) fun out ↦
      (out = .ipAnswer (.infeasible (n := n)) ∧ ∀ z, ¬ P z) ∨
      ∃ z, out = .ipAnswer (.optimal z) ∧ P z ∧
        ∀ y, P y → B.profit ⬝ᵥ y ≤ B.profit ⬝ᵥ z

theorem boxProblemsAlongTree_aux_solvers {D g : ℕ} (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ chart solve d e f j, boxProblemsAlongTree_aux_leafPrograms D g chart solve d e f j := by
  obtain ⟨chart, d, f, hc⟩ := chartsAndSmallBases.2 D hD
  obtain ⟨solve, e, j, hs⟩ := boxProblemsAtBoundedRatio D g hD hg
  refine ⟨chart, solve, d, e, f, j, ?_⟩
  intro n r L Q S hQ hμ
  have cap : μ (Binary.padded S (sect L S)) ≤ D :=
    (Binary.padded_eq S (sect L S)).1.trans_le hμ
  have hA := boxProblemsAlongTree_aux_describes L hQ S
  constructor
  · obtain ⟨t, _, run, no, ht, bits, b, s, Φ, M, rfl, _, hm, _, he⟩ := hc _ _ hA cap
    refine ⟨t, _, run, no, ht, bits, b, s, Φ, M, rfl, ?_,
      boxProblemsAlongTree_aux_small hm, fun i j ↦ he i j⟩
    refine le_trans ?_ ((boxProblemsAlongTree_aux_words run).2.trans ht)
    simp only [Value.words, Value.integerMatrix]
    omega
  · intro B hm hb x off hx a
    let C := boxProblemsAlongTree_aux_query B S x a
    have hcb : C.Bounded := by
      intro i
      by_cases h : i ∈ S
      · simpa [C, boxProblemsAlongTree_aux_query, h] using hb i
      · simp [C, boxProblemsAlongTree_aux_query, h]
    obtain ⟨t, _, run, no, ht, bits, ans, rfl, ha⟩ := hs _ _ C hA cap hm
    refine ⟨t, _, run, no, ht, bits, ?_⟩
    have eq := boxProblemsAlongTree_aux_query_iff B L S x off hx a
    cases ans with
    | infeasible => exact .inl ⟨rfl, fun z hz ↦ ha z ((eq z).mpr hz)⟩
    | unbounded y w => exact (boxProblemsAlongTree_aux_bounded hcb y w ha).elim
    | optimal y =>
      exact .inr ⟨y, rfl, (eq y).mp ha.1, fun z hz ↦ ha.2 z ((eq z).mpr hz)⟩

/-- Keep one maximum per key from among the successful queries. Coverage
only requires one representative per fiber, even with repeated queries. -/
theorem boxProblemsAlongTree_aux_leafBest {L : RationalSpace (Fin n)}
    {Q : Matrix (Fin r) (Fin n) ℤ} (hQ : kernel Q = L)
    (B : Box n) (S : Set (Fin n)) (R : B.labels.G → Set (S → ℚ))
    (cover : ∀ y ∈ Interface.Points B L S, ∃ x ∈ R (label B.labels y),
      (fun i : S ↦ (y i : ℚ) - x i) ∈ sect L S)
    (Z : Set (Fin n → ℤ)) (valid : Z ⊆ Interface.Points B L S)
    (complete : ∀ a : B.labels.G, ∀ x ∈ R a, ∀ y ∈ Interface.Points B L S,
      label B.labels y = a → (fun i : S ↦ (y i : ℚ) - x i) ∈ sect L S →
      ∃ z ∈ Z, label B.labels z = a ∧ (fun i : S ↦ (z i : ℚ) - x i) ∈ sect L S ∧
        B.profit ⬝ᵥ y ≤ B.profit ⬝ᵥ z)
    {table : Finset (Fin n → ℤ)} (ht : Interface.Best Q B Z table) :
    Interface.Best Q B (Interface.Points B L S) table := by
  refine ⟨ht.1.trans valid, ht.2.1, ?_⟩
  intro y hy
  obtain ⟨x,hx,hd⟩ := cover y hy
  obtain ⟨z,hz,hl,hz',hc⟩ := complete _ x hx y hy rfl hd
  obtain ⟨u,hu,hk,hp⟩ := ht.2.2 z hz
  refine ⟨u, hu, hk.trans (Prod.ext ?_ hl), hc.trans hp⟩
  apply (boxProblemsAlongTree_aux_separate hQ (valid hz).1 hy.1).mpr
  change (fun i : S ↦ (y i : ℚ)) - x ∈ sect L S at hd
  change (fun i : S ↦ (z i : ℚ)) - x ∈ sect L S at hz'
  change (fun i : S ↦ (z i : ℚ)) - (fun i : S ↦ (y i : ℚ)) ∈ sect L S
  simpa only [sub_sub_sub_cancel_right] using (sect L S).sub_mem hz' hd

/-! ### Simultaneous rooted runs

Use a common bound on the number of entries passed across an edge. A missing
table means a run has not finished under this bound. It is different from a
present, empty table. Entries at (u,w) refer to the component of u away
from w, and (u,u) is the final combination for the run rooted at u.
-/

abbrev boxProblemsAlongTree_aux_Table (n : ℕ) := Finset (Fin n → ℤ)

def boxProblemsAlongTree_aux_step
    (Q : Matrix (Fin r) (Fin n) ℤ) (B : Box n) (L : RationalSpace (Fin n))
    (T : SpaceTree n v) (limit : ℕ)
    (prev : Fin v → Fin v → Option (boxProblemsAlongTree_aux_Table n))
    (u w : Fin v) (result : Option (boxProblemsAlongTree_aux_Table n)) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set (Fin n))
      (U : Fin m → Option (boxProblemsAlongTree_aux_Table n)),
      m ≤ 3 ∧ (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = T.shore u w ∧
      (∀ i, (P i = T.part u ∧ (T.part u).Nonempty ∧
        ∃ t, U i = some t ∧ Interface.Best Q B (Interface.Points B L (P i)) t) ∨
        ∃ x, T.graph.Adj x u ∧ x ≠ w ∧ P i = T.shore x u ∧ U i = prev x u) ∧
      ((result = none ∧ ∃ i, U i = none) ∨
        ∃ (ts : Fin m → boxProblemsAlongTree_aux_Table n) (t : boxProblemsAlongTree_aux_Table n),
          (∀ i, U i = some (ts i)) ∧ Interface.Best Q B (Interface.Kept Q B (T.shore u w) ts) t ∧
          result = if u = w ∨ t.card ≤ limit then some t else none)

def boxProblemsAlongTree_aux_rounds
    (Q : Matrix (Fin r) (Fin n) ℤ) (B : Box n) (L : RationalSpace (Fin n))
    (T : SpaceTree n v) (limit : ℕ)
    (R : ℕ → Fin v → Fin v → Option (boxProblemsAlongTree_aux_Table n)) : Prop :=
  (∀ u w, R 0 u w = none) ∧ ∀ d < v, ∀ u w,
    boxProblemsAlongTree_aux_step Q B L T limit (R d) u w (R (d+1) u w)

private theorem boxProblemsAlongTree_aux_roundInvariant
    {L : RationalSpace (Fin n)} {Q : Matrix (Fin r) (Fin n) ℤ}
    (hQ : kernel Q = L) (hr : r ≤ n) (B : Box n) (T : SpaceTree n v)
    {W : ℕ} {a b : Fin n → ℤ} (ha : B.lower = some ∘ a) (hb : B.upper = some ∘ b)
    (hw : ∀ i, b i - a i ≤ (W : ℤ)) {limit : ℕ} {R}
    (run : boxProblemsAlongTree_aux_rounds Q B L T limit R)
    (o : Fin v) (ho : ∀ x y, T.graph.Adj x y → o ∉ T.side x y →
      ω L B.y₀.val W (T.shore x y) ≤ T.B L B.y₀.val W) :
    ∀ d ≤ v, ∀ u w, T.graph.Adj u w ∨ u = w →
      (∀ t, R d u w = some t → Interface.Best Q B (Interface.Points B L (T.shore u w)) t) ∧
      (B.labels.m * T.B L B.y₀.val W ≤ limit → (T.side u w).ncard ≤ d →
        (o ∉ T.side u w ∨ u = o ∧ w = o) → R d u w ≠ none) := by
  intro d
  induction d with
  | zero =>
    intro _ u w _
    rw [run.1]
    have hp : 0 < (T.side u w).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, SimpleGraph.Reachable.rfl⟩
    exact ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (hp.not_ge h).elim⟩
  | succ d ih =>
    intro hd u w hu
    obtain ⟨m,P,U,hm,hdj,hcov,parts,step⟩ := run.2 d hd u w
    have prev := ih (Nat.le_of_succ_le hd)
    rcases step with ⟨ht,i,hi⟩ | ⟨ts,t,hs,best,ht⟩
    · refine ⟨fun _ h ↦ by rw [ht] at h; contradiction, ?_⟩
      intro fit size away
      rcases parts i with ⟨_,_,t,he,_⟩ | ⟨x,hx,hne,_,he⟩
      · rw [hi] at he
        contradiction
      · have sub := boxProblemsAlongTree_aux_child (T := T) hx hne
        have small := Set.ncard_lt_ncard sub
        have avoid : o ∉ T.side x u := by
          rcases away with h | ⟨rfl,_⟩
          · exact fun h' ↦ h (sub.1 h')
          · exact boxProblemsAlongTree_aux_bridge (T := T) hx
        exact ((prev x u (.inl hx)).2 fit (by omega) (.inl avoid) (he.symm.trans hi)).elim
    · have good (i : Fin m) : Interface.Best Q B (Interface.Points B L (P i)) (ts i) := by
        rcases parts i with ⟨_,_,t',he,hbest⟩ | ⟨x,hx,_,hp,he⟩
        · rwa [Option.some.inj ((hs i).symm.trans he)]
        · rw [hp]
          exact (prev x u (.inl hx)).1 _ (he.symm.trans (hs i))
      obtain ⟨_,_,_,rule⟩ := interfaceTableRule
      have ok := (rule L B Q _ P ts hQ hr hm hdj hcov good).2.1 t best
      rw [ht]
      constructor
      · intro t' he
        split at he
        · cases he
          exact ok
        · contradiction
      · intro fit _ away
        have hkeep : u = w ∨ t.card ≤ limit := by
          rcases hu with hadj | eq
          · rcases away with avoid | ⟨h₁,h₂⟩
            · exact .inr ((boxProblemsAlongTree_aux_card hQ ok ha hb hw).trans
                ((Nat.mul_le_mul_left _ (ho u w hadj avoid)).trans fit))
            · exact .inl (h₁.trans h₂.symm)
          · exact .inl eq
        rw [ite_eq_left hkeep]
        exact Option.some_ne_none _

private theorem boxProblemsAlongTree_aux_rootPoints (B : Box n)
    (L : RationalSpace (Fin n)) (T : SpaceTree n v) (o : Fin v) (y : Fin n → ℤ) :
    y ∈ Interface.Points B L (T.shore o o) ↔
      (fun i ↦ (y i : ℚ) - B.y₀.val i) ∈ L ∧ IP.Within B.lower B.upper y := by
  have full : T.shore o o = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    exact (boxProblemsAlongTree_aux_sides T o o (T.leaf i)).elim id id
  rw [full]
  constructor
  · rintro ⟨_, ⟨z,hz,h⟩,lo,hi⟩
    have eq : z = (fun i ↦ (y i : ℚ) - B.y₀.val i) :=
      funext fun i ↦ congrFun h ⟨i, Set.mem_univ i⟩
    exact ⟨eq ▸ hz, fun i ↦ lo i (Set.mem_univ _), fun i ↦ hi i (Set.mem_univ _)⟩
  · rintro ⟨hy,lo,hi⟩
    exact ⟨fun i h ↦ (h (Set.mem_univ _)).elim, ⟨_,hy,rfl⟩, fun i _ ↦ lo i, fun i _ ↦ hi i⟩

def boxProblemsAlongTree_aux_lookup (B : Box n) (t : boxProblemsAlongTree_aux_Table n)
    (out : Value) : Prop :=
  (out = .ipAnswer (.infeasible (n := n)) ∧ ∀ z ∈ t, label B.labels z ≠ B.labels.r) ∨
    ∃ z ∈ t, label B.labels z = B.labels.r ∧ out = .ipAnswer (.optimal z)

private theorem boxProblemsAlongTree_aux_rootAnswer {B : Box n}
    {L : RationalSpace (Fin n)} {Q : Matrix (Fin r) (Fin n) ℤ}
    (hQ : kernel Q = L) (T : SpaceTree n v) (o : Fin v)
    {t : boxProblemsAlongTree_aux_Table n}
    (ht : Interface.Best Q B (Interface.Points B L (T.shore o o)) t)
    {out : Value} (h : boxProblemsAlongTree_aux_lookup B t out) :
    Returns (B.Correct L) out := by
  have hit (y : Fin n → ℤ) (hy : B.Feasible L y) :
      ∃ u ∈ t, label B.labels u = B.labels.r ∧ B.profit ⬝ᵥ y ≤ B.profit ⬝ᵥ u := by
    obtain ⟨u,hu,hk,hp⟩ := ht.2.2 y
      ((boxProblemsAlongTree_aux_rootPoints B L T o y).mpr ⟨hy.1, hy.2.1⟩)
    exact ⟨u,hu,(congrArg Prod.snd hk).trans hy.2.2,hp⟩
  have mem (y : Fin n → ℤ) (hy : y ∈ t) :=
    (boxProblemsAlongTree_aux_rootPoints B L T o y).mp (ht.1 hy)
  rcases h with ⟨rfl,hn⟩ | ⟨z,hz,hl,rfl⟩
  · refine ⟨.infeasible, rfl, ?_⟩
    intro y hy
    obtain ⟨u,hu,hg,_⟩ := hit y hy
    exact hn _ hu hg
  · refine ⟨.optimal z, rfl, ⟨(mem z hz).1, (mem z hz).2, hl⟩, ?_⟩
    intro y hy
    obtain ⟨u,hu,hg,hp⟩ := hit y hy
    have eq : Q *ᵥ u = Q *ᵥ z := by
      apply (boxProblemsAlongTree_aux_separate (S := Set.univ) hQ
        (fun i h ↦ (h (Set.mem_univ _)).elim) (fun i h ↦ (h (Set.mem_univ _)).elim)).mpr
      have hm := L.sub_mem (mem u hu).1 (mem z hz).1
      refine ⟨_, ⟨hm, LinearMap.mem_ker.mpr (funext fun i ↦ (i.property (Set.mem_univ _)).elim)⟩,
        ?_⟩
      funext i
      exact sub_sub_sub_cancel_right _ _ _
    have e : u = z := ht.2.1 hu hz (Prod.ext eq (hg.trans hl.symm))
    exact e ▸ hp

/-- The test returns a retry bit on overflow. If a whole root table
is available, only its entry for the requested group element is read. -/
def boxProblemsAlongTree_aux_trialOutput
    (B : Box n) (L : RationalSpace (Fin n)) (T : SpaceTree n v) (guess : ℕ)
    (out : Value) : Prop :=
  ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin n) ℤ), ∃ R, kernel Q = L ∧ r ≤ n ∧
    boxProblemsAlongTree_aux_rounds Q B L T (B.labels.m * guess) R ∧
    ((out = .pair (.bit true) (.bit false) ∧ ∀ u, R v u u = none) ∨
    ∃ o t ans, R v o o = some t ∧ out = .pair (.bit false) ans ∧
      boxProblemsAlongTree_aux_lookup B t ans)

private theorem boxProblemsAlongTree_aux_trialCorrect (B : Box n)
    (L : RationalSpace (Fin n)) (T : SpaceTree n v)
    {W : ℕ} {a b : Fin n → ℤ} (ha : B.lower = some ∘ a) (hb : B.upper = some ∘ b)
    (hw : ∀ i, b i - a i ≤ (W : ℤ)) {guess : ℕ} {out : Value}
    (h : boxProblemsAlongTree_aux_trialOutput B L T guess out) :
    (out = .pair (.bit true) (.bit false) ∧ guess < T.B L B.y₀.val W) ∨
    ∃ ans, out = .pair (.bit false) ans ∧ Returns (B.Correct L) ans := by
  obtain ⟨r,Q,R,hQ,hr,run,res⟩ := h
  obtain ⟨o,ho⟩ := boxProblemsAlongTree_aux_rootBound T L B.y₀.val W
  have inv := boxProblemsAlongTree_aux_roundInvariant hQ hr B T ha hb hw run o ho v le_rfl
  rcases res with ⟨he,hnone⟩ | ⟨u,t,ans,ht,he,hl⟩
  · refine .inl ⟨he, lt_of_not_ge fun hge ↦ ?_⟩
    have hsize : (T.side o o).ncard ≤ v := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (T.side o o))
    exact (inv o o (.inr rfl)).2 (Nat.mul_le_mul_left _ hge) hsize
      (.inr ⟨rfl,rfl⟩) (hnone o)
  · exact .inr ⟨ans, he, boxProblemsAlongTree_aux_rootAnswer hQ T u
      ((inv u u (.inr rfl)).1 t ht) hl⟩

/-! ### Polynomial work and register bounds for families of inputs -/

section Programs

variable {Ω Δ : Type*} {N R : Ω → ℕ} {s x y z : Ω → Value}

private theorem boxProblemsAlongTree_aux_widths {q : Program} {x y : Value} {t : Cost}
    (h : q.Exec x t y) : x.width ≤ t.bits ∧ y.width ≤ t.bits := by
  induction h with
  | code he =>
    have hs := Seed.Euclidean.integer_sized he
    exact ⟨hs.2.2.1, hs.2.2.2.2⟩
  | pair _ _ ih jh =>
    simp only [Value.width, Cost.pair, Cost.formPair, Cost.join]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ m b z _ _ ih jh =>
    have hs : (Value.vec m z).width ≤ (Cost.many b).bits :=
      Finset.sup_le fun i _ ↦ (jh i).2.trans (Cost.many_le (a := b) i).2.2
    simp only [Cost.join]
    omega
  | @loop _ _ _ _ _ b m c z _ _ _ ih jh kh =>
    cases m with
    | zero => simp only [Cost.join]; omega
    | succ m =>
      have hlast : (z (m+1)).width ≤ (Cost.many c).bits := (kh ⟨m, Nat.lt_succ_self m⟩).2.trans
        (Cost.many_le (a := c) ⟨m, Nat.lt_succ_self m⟩).2.2
      simp only [Cost.join]
      omega
  | @whileLoop _ _ m last z a b _ _ _ ih _ kh =>
    cases m with
    | zero => simp only [Cost.join]; omega
    | succ m =>
      have hfirst : (z 0).width ≤ (Cost.many fun i ↦ (a i).join (b i)).bits :=
        (ih 0).1.trans ((show (a 0).bits ≤ ((a 0).join (b 0)).bits from
          le_max_left _ _).trans (Cost.many_le (a := fun i ↦ (a i).join (b i)) 0).2.2)
      simp only [Cost.join] at *
      omega

/-- N measures work. R counts the original dimensions and initial register width.
Both bounds refer to the same trace, even for a failed trial. -/
def boxProblemsAlongTree_aux_Run (N R : Ω → ℕ) (s y : Ω → Value) :=
  ∃ (p : Program) (c : Ω → Cost), (∀ i, p.Exec (s i) (c i) (y i)) ∧
    (∀ i, (c i).calls = 0) ∧ Time N (fun i ↦ (c i).time) ∧ Time R (fun i ↦ (c i).bits)

local notation "RunT" => boxProblemsAlongTree_aux_Run

theorem boxProblemsAlongTree_aux_pull (h : RunT N R s x) (f : Δ → Ω) :
    RunT (fun i ↦ N (f i)) (fun i ↦ R (f i)) (fun i ↦ s (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨p,c,e,no,t,wt⟩ := h
  exact ⟨p, fun i ↦ c (f i), fun i ↦ e _, fun i ↦ no _, t.pull f, wt.pull f⟩

theorem boxProblemsAlongTree_aux_size (h : RunT N R s x) :
    Time N (fun i ↦ (x i).words) := by
  obtain ⟨p,c,e,no,t,wt⟩ := h
  exact t.mono fun i ↦ (boxProblemsAlongTree_aux_words (e i)).2

theorem boxProblemsAlongTree_aux_width (h : RunT N R s x) :
    Time R (fun i ↦ (x i).width) := by
  obtain ⟨_,_,e,_,_,b⟩ := h
  exact b.mono fun i ↦ (boxProblemsAlongTree_aux_widths (e i)).2

theorem boxProblemsAlongTree_aux_inputWidth (h : RunT N R s x) :
    Time R (fun i ↦ (s i).width) := by
  obtain ⟨_,_,e,_,_,b⟩ := h
  exact b.mono fun i ↦ (boxProblemsAlongTree_aux_widths (e i)).1

theorem boxProblemsAlongTree_aux_comp (h : RunT N R s x) (k : RunT N R x y) :
    RunT N R s y := by
  obtain ⟨p,c,e,no,t,wt⟩ := h
  obtain ⟨q,d,f,nd,u,wu⟩ := k
  exact ⟨.comp p q, fun i ↦ (c i).join (d i), fun i ↦ .comp (e i) (f i),
    fun i ↦ by simp [Cost.join, no, nd], (t.add u).add (.const 1), wt.max wu⟩

theorem boxProblemsAlongTree_aux_pair (h : RunT N R s x) (k : RunT N R s y) :
    RunT N R s (fun i ↦ .pair (x i) (y i)) := by
  have a := boxProblemsAlongTree_aux_size h
  have b := boxProblemsAlongTree_aux_size k
  have bits := (boxProblemsAlongTree_aux_width h).max (boxProblemsAlongTree_aux_width k)
  obtain ⟨p,c,e,no,t,wt⟩ := h
  obtain ⟨q,d,f,nd,u,wu⟩ := k
  exact ⟨.pair p q, fun i ↦ .pair (c i) (d i) (x i) (y i), fun i ↦ .pair (e i) (f i),
    fun i ↦ by simp [Cost.pair, Cost.join, no, nd],
    ((t.add u).add (.const 1)).add ((((Small.const 1).add a).add b).add
      (WordCost.pair a b) |>.pow 2), (wt.max wu).max bits⟩

theorem boxProblemsAlongTree_aux_prim (p : Prim) (b : Time R (fun i ↦ (x i).width))
    (h : Time N (fun i ↦ (x i).words)) (k : Time N (fun i ↦ (y i).words))
    (ev : ∀ i, p.eval (x i) = some (y i)) : RunT N R x y := by
  have bound (i) : (y i).width ≤ 4 * ((x i).width + 1) := by
    have h := ev i
    have e : ∃ q : WithLiterals.Prim, q.eval (x i) = some (y i) := by
      generalize x i = a at h ⊢
      unfold Prim.eval at h
      split at h <;> first
        | exact ⟨.fst,h⟩ | exact ⟨.snd,h⟩ | exact ⟨.len,h⟩ | exact ⟨.get,h⟩
        | exact ⟨.not,h⟩ | exact ⟨.and,h⟩ | exact ⟨.or,h⟩ | exact ⟨.add,h⟩
        | exact ⟨.sub,h⟩ | exact ⟨.mul,h⟩ | exact ⟨.lt,h⟩ | exact ⟨.eq,h⟩
        | exact ⟨.addQ,h⟩ | exact ⟨.subQ,h⟩ | exact ⟨.mulQ,h⟩ | exact ⟨.divQ,h⟩
        | exact ⟨.leQ,h⟩ | contradiction
    obtain ⟨_,he⟩ := e
    exact (WithLiterals.Prim.bound he).2
  exact ⟨.code (.rational (.prim p)), fun i ↦ .step (x i) (y i),
    fun i ↦ .code (.rational (.prim (ev i))), fun _ ↦ rfl, ((h.add k).add (.const 1)).pow 2,
    b.max (((Small.const 4).mul (b.add (.const 1))).mono bound)⟩

theorem boxProblemsAlongTree_aux_fst (h : RunT N R s (fun i ↦ .pair (x i) (y i))) :
    RunT N R s x := by
  have w := boxProblemsAlongTree_aux_size h
  exact boxProblemsAlongTree_aux_comp h
    (boxProblemsAlongTree_aux_prim .fst (boxProblemsAlongTree_aux_width h) w
    (w.mono fun i ↦ by simp only [Value.words]; omega) fun _ ↦ rfl)

theorem boxProblemsAlongTree_aux_snd (h : RunT N R s (fun i ↦ .pair (x i) (y i))) :
    RunT N R s y := by
  have w := boxProblemsAlongTree_aux_size h
  exact boxProblemsAlongTree_aux_comp h
    (boxProblemsAlongTree_aux_prim .snd (boxProblemsAlongTree_aux_width h) w
    (w.mono fun i ↦ by simp only [Value.words]; omega) fun _ ↦ rfl)

theorem boxProblemsAlongTree_aux_arg
    (w : Time N (fun i ↦ (Value.pair (x i) (y i)).words))
    (b : Time R (fun i ↦ (Value.pair (x i) (y i)).width)) :
    RunT N R (fun i ↦ .pair (x i) (y i)) (fun i ↦ .pair (x i) (y i)) :=
  boxProblemsAlongTree_aux_pair
    (boxProblemsAlongTree_aux_prim .fst b w (w.mono fun i ↦ by simp only [Value.words]; omega)
      fun _ ↦ rfl)
    (boxProblemsAlongTree_aux_prim .snd b w (w.mono fun i ↦ by simp only [Value.words]; omega)
      fun _ ↦ rfl)

theorem boxProblemsAlongTree_aux_bit (p : Prim) (h : RunT N R s x) {b : Ω → Bool}
    (ev : ∀ i, p.eval (x i) = some (.bit (b i))) : RunT N R s (fun i ↦ .bit (b i)) :=
  boxProblemsAlongTree_aux_comp h
    (boxProblemsAlongTree_aux_prim p (boxProblemsAlongTree_aux_width h)
    (boxProblemsAlongTree_aux_size h) (.const 1) ev)

theorem boxProblemsAlongTree_aux_call {p : Program} {d e : ℕ} {dim : Ω → ℕ}
    {m : Ω → ℕ} {accept : Ω → Value → Prop}
    (hx : RunT N R s (fun i ↦ start (x i))) (hm : Time N m) (hd : Time R dim)
    (h : ∀ i, OperationRun p d e (m i) (dim i) (x i) (accept i)) :
    ∃ out, RunT N R s out ∧ ∀ i, accept i (out i) := by
  choose c out run no t bits ok using h
  have width := hd.add (boxProblemsAlongTree_aux_width hx)
  exact ⟨out, boxProblemsAlongTree_aux_comp hx
    ⟨p,c,run,no,((hm.add (.const 2)).pow d).mono t,
      ((width.add (.const 2)).pow e).mono bits⟩, ok⟩

theorem boxProblemsAlongTree_aux_idx {m : Ω → ℕ}
    (h : RunT N R s (fun i ↦ .idx (m i))) : Time N m :=
  (boxProblemsAlongTree_aux_size h).mono fun _ ↦ Nat.le_succ _

theorem boxProblemsAlongTree_aux_add {m k : Ω → ℕ}
    (h : RunT N R s (fun i ↦ .idx (m i))) (h' : RunT N R s (fun i ↦ .idx (k i))) :
    RunT N R s (fun i ↦ .idx (m i + k i)) :=
  let z := boxProblemsAlongTree_aux_pair h h'
  boxProblemsAlongTree_aux_comp z
    (boxProblemsAlongTree_aux_prim .add (boxProblemsAlongTree_aux_width z)
    (boxProblemsAlongTree_aux_size z)
    (((boxProblemsAlongTree_aux_idx h).add (boxProblemsAlongTree_aux_idx h')).add
      (.const 1)) fun _ ↦ rfl)

theorem boxProblemsAlongTree_aux_zero (h : RunT N R s (fun _ ↦ .idx 1)) :
    RunT N R s (fun _ ↦ .idx 0) :=
  let z := boxProblemsAlongTree_aux_pair h h
  boxProblemsAlongTree_aux_comp z
    (boxProblemsAlongTree_aux_prim .sub (boxProblemsAlongTree_aux_width z)
    (boxProblemsAlongTree_aux_size z) (.const 1) fun _ ↦ rfl)

private theorem boxProblemsAlongTree_aux_many {m : Ω → ℕ} {c : Steps m → Cost}
    (hm : Time N m) (hc : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (c i).time)) :
    Time N (fun i ↦ (Cost.many fun j ↦ c ⟨i,j⟩).time) :=
  (Small.sum (f := fun i j ↦ (c ⟨i,j⟩).time) hc hm).add ((hm.add (.const 1)).pow 2)

private theorem boxProblemsAlongTree_aux_manyBits {m : Ω → ℕ} {c : Steps m → Cost}
    (hc : Time (fun i : Steps m ↦ R i.1) (fun i ↦ (c i).bits)) :
    Time R (fun i ↦ (Cost.many fun j ↦ c ⟨i,j⟩).bits) :=
  Small.sup (f := fun i j ↦ (c ⟨i,j⟩).bits) hc

private theorem boxProblemsAlongTree_aux_while {m : Ω → ℕ} {f : Ω → ℕ → Value}
    (hm : Time N m) (init : RunT N R s (fun i ↦ f i 0))
    (test : RunT (fun i : Steps (fun u ↦ m u + 1) ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ .bit (decide (i.2.val < m i.1))))
    (step : RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ f i.1 i.2.val)
      (fun i ↦ f i.1 (i.2.val + 1))) :
    RunT N R s (fun i ↦ f i (m i)) := by
  obtain ⟨p,a,ep,np,tp,bp⟩ := test
  obtain ⟨q,b,eq,nq,tq,bq⟩ := step
  let lift (i : Steps m) : Steps (fun u ↦ m u + 1) := ⟨i.1, i.2.castSucc⟩
  let last (i) : Steps (fun u ↦ m u + 1) := ⟨i, Fin.last _⟩
  let c (i : Steps m) := (a (lift i)).join (b i)
  refine boxProblemsAlongTree_aux_comp init ⟨.whileLoop p q,
    fun i ↦ .join (.many fun j ↦ c ⟨i,j⟩) (a (last i)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Program.Exec.whileLoop (n := m i) (y := f i)
      (a := fun j ↦ a (lift ⟨i,j⟩)) (b := fun j ↦ b ⟨i,j⟩) ?_ (fun j ↦ eq ⟨i,j⟩) ?_
    · intro j
      simpa [lift, j.isLt] using ep (lift ⟨i,j⟩)
    · simpa [last] using ep (last i)
  · intro i
    simp [Cost.join, Cost.many, c, np, nq]
  · exact ((boxProblemsAlongTree_aux_many (c := c) hm
      (((tp.pull lift).add tq).add (.const 1))).add (tp.pull last)).add (.const 1)
  · exact (boxProblemsAlongTree_aux_manyBits (c := c) ((bp.pull lift).max bq)).max
      (bp.pull last)

end Programs
local notation "RunT" => boxProblemsAlongTree_aux_Run
local notation "leftT" => boxProblemsAlongTree_aux_fst
local notation "rightT" => boxProblemsAlongTree_aux_snd
local notation "pairT" => boxProblemsAlongTree_aux_pair
local notation "sizeT" => boxProblemsAlongTree_aux_size
local notation "pullT" => boxProblemsAlongTree_aux_pull

def boxProblemsAlongTree_aux_again := Value.pair (.bit true) (.bit false)

private theorem boxProblemsAlongTree_aux_first (p : Program) (d e N dim b : ℕ) (x : Value)
    (ok : Value → Prop)
    (tryAll : ∀ j ≤ b, OperationRun p d e N dim (.pair x (.idx j)) fun out ↦
      (out = boxProblemsAlongTree_aux_again ∧ j < b) ∨
      ∃ ans, out = .pair (.bit false) ans ∧ ok ans) :
    ∃ m ≤ b, ∃ ans, ok ans ∧ ∀ j ≤ m, OperationRun p d e N dim (.pair x (.idx j)) fun out ↦
      out = if j < m then boxProblemsAlongTree_aux_again else .pair (.bit false) ans := by
  let P := fun j ↦ ∃ ans, ok ans ∧ OperationRun p d e N dim (.pair x (.idx j))
    (fun out ↦ out = .pair (.bit false) ans)
  have endP : P b := by
    obtain ⟨t,y,exec,no,ht,bits,h⟩ := tryAll b le_rfl
    rcases h with ⟨_,hlt⟩ | ⟨ans,he,ha⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨ans,ha,t,y,exec,no,ht,bits,he⟩
  have someP : ∃ j, P j := ⟨b,endP⟩
  have hle := Nat.find_min' someP endP
  obtain ⟨ans,ha,hr⟩ := Nat.find_spec someP
  refine ⟨_,hle,ans,ha,fun j hj ↦ ?_⟩
  rcases hj.eq_or_lt with rfl | lt
  · simpa using hr
  rw [ite_eq_left lt]
  obtain ⟨t,y,exec,no,ht,bits,h⟩ := tryAll j (lt.le.trans hle)
  rcases h with ⟨hy,_⟩ | ⟨a,he,hv⟩
  · exact ⟨t,y,exec,no,ht,bits,hy⟩
  · exact (Nat.find_min someP lt ⟨a,hv,t,y,exec,no,ht,bits,he⟩).elim

/-- Try successively larger caps. The proof variable b bounds the first
successful trial, and never occurs in the initial state or loop test. -/
private theorem boxProblemsAlongTree_aux_retry {Ω : Type*} {N R b : Ω → ℕ}
    {s x : Ω → Value} {ok : Ω → Value → Prop} {p : Program} {d e : ℕ} {dim : Ω → ℕ}
    (hx : RunT N R s (fun i ↦ start (x i))) (hb : Time N b) (hd : Time R dim)
    (tryAll : ∀ i, ∀ j ≤ b i, OperationRun p d e (N i) (dim i) (.pair (x i) (.idx j)) fun out ↦
      (out = boxProblemsAlongTree_aux_again ∧ j < b i) ∨
      ∃ ans, out = .pair (.bit false) ans ∧ ok i ans) :
    ∃ ans, RunT N R s ans ∧ ∀ i, ok i (ans i) := by
  choose m le ans good run using fun i ↦ boxProblemsAlongTree_aux_first _ _ _ _ _ _ _ _ (tryAll i)
  let u := fun i ↦ m i + 1
  have hu : Time N u := (hb.mono le).add (.const 1)
  let flag (i : Ω) (j : ℕ) := if j < u i then boxProblemsAlongTree_aux_again
    else Value.pair (.bit false) (ans i)
  let f (i : Ω) (j : ℕ) := (start (x i)).pair (.pair (.idx j) (flag i j))
  have one := leftT (leftT hx)
  have yes : RunT N R s (fun _ ↦ .bit true) :=
    boxProblemsAlongTree_aux_bit .eq (pairT one one) (fun _ ↦ rfl)
  have no : RunT N R s (fun _ ↦ .bit false) :=
    boxProblemsAlongTree_aux_bit .not yes (fun _ ↦ rfl)
  have init : RunT N R s (fun i ↦ f i 0) := by
    simp only [f, flag, u, Nat.zero_lt_succ, ↓reduceIte]
    exact pairT hx (pairT (boxProblemsAlongTree_aux_zero one) (pairT yes no))
  have hw (j : Ω → ℕ) (hj : Time N j) :
      Time N (fun i ↦ (f i (j i)).words) := by
    refine WordCost.pair (sizeT hx) (WordCost.pair (hj.add (.const 1)) ?_)
    have hout : Time N (fun i ↦ (Value.pair (.bit false) (ans i)).words) := by
      refine ((Small.base.add (.const 2)).pow d).mono ?_
      intro i
      obtain ⟨t,y,e,_,ht,_,he⟩ := run i (m i) le_rfl
      simp only [lt_self_iff_false, ↓reduceIte] at he
      rw [← he]
      exact (boxProblemsAlongTree_aux_words e).2.trans ht
    refine ((Small.const 3).max hout).mono ?_
    intro i
    unfold flag
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have ws : Time (fun i : Steps u ↦ N i.1) (fun i ↦ (f i.1 i.2.val).words) := by
    refine ((hw (fun _ ↦ 0) (.const 0)).pull Sigma.fst |>.add (hu.pull Sigma.fst)).mono ?_
    intro i
    simp only [f, flag, i.2.isLt, ↓reduceIte, u, Nat.zero_lt_succ, Value.words]
    have := i.2.isLt
    simp only [u] at this
    omega
  have startBits := boxProblemsAlongTree_aux_width hx
  have ansBits : Time R (fun i ↦ (ans i).width) := by
    refine (((hd.add startBits).add (.const 2)).pow e).mono ?_
    intro i
    obtain ⟨t,y,ex,_,_,bits,he⟩ := run i (m i) le_rfl
    simp only [lt_self_iff_false, ↓reduceIte] at he
    subst y
    simpa [start,Value.width] using (boxProblemsAlongTree_aux_widths ex).2.trans bits
  have stateBits {l : Ω → ℕ} : Time (fun i : Steps l ↦ R i.1)
      (fun i ↦ (f i.1 i.2.val).width) := by
    refine ((startBits.max ansBits).pull Sigma.fst).mono ?_
    intro i
    simp only [f,flag]
    split <;> simp [boxProblemsAlongTree_aux_again, Value.width]
  have test : RunT (fun i : Steps (fun t ↦ u t + 1) ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ .bit (decide (i.2.val < u i.1))) := by
    let h := hw u hu
    have ww : Time (fun i : Steps (fun t ↦ u t + 1) ↦ N i.1)
        (fun i ↦ (f i.1 i.2.val).words) := by
      refine ((h.pull Sigma.fst).add (.const 3)).mono ?_
      intro i
      have hle : i.2.val ≤ u i.1 := Nat.le_of_lt_succ i.2.isLt
      simp only [f, flag, lt_self_iff_false, ↓reduceIte]
      split <;> simp only [Value.words, boxProblemsAlongTree_aux_again] <;> omega
    have arg := rightT (rightT (boxProblemsAlongTree_aux_arg ww stateBits))
    have eq : (fun i : Steps (fun t ↦ u t + 1) ↦ flag i.1 i.2.val) =
        fun i ↦ Value.pair (.bit (decide (i.2.val < u i.1)))
          (if i.2.val < u i.1 then .bit false else ans i.1) := by
      funext i
      by_cases h : i.2.val < u i.1 <;> simp [flag,h,boxProblemsAlongTree_aux_again]
    rw [eq] at arg
    exact leftT arg
  have step : RunT (fun i : Steps u ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ f i.1 (i.2.val + 1)) := by
    have arg := boxProblemsAlongTree_aux_arg ws stateBits
    have index := leftT (rightT arg)
    have req := pairT (leftT (leftT arg)) (pairT (rightT (leftT arg)) index)
    have rr (i : Steps u) : OperationRun p d e (N i.1) (dim i.1) (.pair (x i.1) (.idx i.2.val))
        (fun out ↦ out = flag i.1 (i.2.val+1)) := by
      simpa only [flag,u,Nat.succ_lt_succ_iff] using run i.1 i.2.val (Nat.le_of_lt_succ i.2.isLt)
    obtain ⟨out,prog,heq⟩ := boxProblemsAlongTree_aux_call req Small.base
      (hd.pull Sigma.fst) rr
    rw [funext heq] at prog
    exact pairT (leftT arg)
      (pairT (boxProblemsAlongTree_aux_add index (leftT (leftT (leftT arg)))) prog)
  have result := rightT (rightT (boxProblemsAlongTree_aux_while hu init test step))
  simp only [flag, lt_self_iff_false, ↓reduceIte] at result
  exact ⟨ans, rightT result, good⟩

section Control

variable {Ω : Type*} {N R m : Ω → ℕ} {s x y : Ω → Value}
    {v : ∀ i, Fin (m i) → Value}

def boxProblemsAlongTree_aux_Computes (N R : Ω → ℕ) (s : Ω → Value)
    (ok : Ω → Value → Prop) := ∃ y, RunT N R s y ∧ ∀ i, ok i (y i)

theorem boxProblemsAlongTree_aux_branch {P : Ω → Prop} [DecidablePred P]
    (test : RunT N R s (fun i ↦ .bit (decide (P i))))
    (yes : RunT (fun i : Subtype P ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ s i.1) (fun i ↦ y i.1))
    (no : RunT (fun i : {i // ¬P i} ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ s i.1) (fun i ↦ y i.1)) :
    RunT N R s y := by
  obtain ⟨p,a,ea,na,ta,ba⟩ := test
  obtain ⟨q,b,eb,nb,tb,bb⟩ := yes
  obtain ⟨r,c,ec,nc,tc,bc⟩ := no
  let f (i : Ω) := if h : P i then b ⟨i,h⟩ else c ⟨i,h⟩
  have joined {M : Ω → ℕ} (field : Cost → ℕ)
      (tb : Time (fun i : Subtype P ↦ M i.1) (fun i ↦ field (b i)))
      (tc : Time (fun i : {i // ¬P i} ↦ M i.1) (fun i ↦ field (c i))) :
      Time M (fun i ↦ field (f i)) := by
    obtain ⟨d,hd⟩ := tb.bound
    obtain ⟨e,he⟩ := tc.bound
    refine (((Small.base.add (.const 2)).pow d).add
      ((Small.base.add (.const 2)).pow e)).mono ?_
    intro i
    unfold f
    split
    · next h => exact (hd ⟨i,h⟩).trans (Nat.le_add_right _ _)
    · next h => exact (he ⟨i,h⟩).trans (Nat.le_add_left _ _)
  refine ⟨.branch p q r, fun i ↦ (a i).join (f i), ?_, ?_,
    (ta.add (joined Cost.time tb tc)).add (.const 1),
    ba.max (joined Cost.bits bb bc)⟩
  · intro i
    dsimp only
    by_cases h : P i
    · rw [show f i = b ⟨i,h⟩ from dite_eq_left h]
      exact .branchT (by simpa [h] using ea i) (eb ⟨i,h⟩)
    · rw [show f i = c ⟨i,h⟩ from dite_eq_right h]
      exact .branchF (by simpa [h] using ea i) (ec ⟨i,h⟩)
  · intro i
    by_cases h : P i <;> simp [Cost.join, f, h, na, nb, nc]

theorem boxProblemsAlongTree_aux_split {P : Ω → Prop} [DecidablePred P]
    {ok : Ω → Value → Prop}
    (test : RunT N R s (fun i ↦ .bit (decide (P i))))
    (yes : boxProblemsAlongTree_aux_Computes (fun i : Subtype P ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ s i.1) (fun i ↦ ok i.1))
    (no : boxProblemsAlongTree_aux_Computes (fun i : {i // ¬P i} ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ s i.1) (fun i ↦ ok i.1)) :
    boxProblemsAlongTree_aux_Computes N R s ok := by
  obtain ⟨a,ha,ga⟩ := yes
  obtain ⟨b,hb,gb⟩ := no
  refine ⟨fun i ↦ if h : P i then a ⟨i,h⟩ else b ⟨i,h⟩,
    boxProblemsAlongTree_aux_branch test ?_ ?_, ?_⟩
  · simpa only [Subtype.property, ↓reduceDIte] using ha
  · convert hb using 2
    rename_i i
    exact dite_eq_right i.property
  · intro i
    dsimp only
    split
    · next h => exact ga ⟨i,h⟩
    · next h => exact gb ⟨i,h⟩

theorem boxProblemsAlongTree_aux_len (h : RunT N R s (fun i ↦ .vec (m i) (v i))) :
    RunT N R s (fun i ↦ .idx (m i)) := by
  have w := sizeT h
  exact boxProblemsAlongTree_aux_comp h
    (boxProblemsAlongTree_aux_prim .len (boxProblemsAlongTree_aux_width h) w
    (w.mono fun i ↦ by simp only [Value.words]; omega) fun _ ↦ rfl)

theorem boxProblemsAlongTree_aux_get {j : ∀ i, Fin (m i)}
    (h : RunT N R s (fun i ↦ .vec (m i) (v i)))
    (k : RunT N R s (fun i ↦ .idx (j i).val)) : RunT N R s (fun i ↦ v i (j i)) := by
  have w : Time N (fun i ↦ (v i (j i)).words) := by
    refine (sizeT h).mono ?_
    intro i
    have := Finset.single_le_sum (f := fun t ↦ (v i t).words) (fun t _ ↦ Nat.zero_le _)
      (Finset.mem_univ (j i))
    simp only [Value.words]
    omega
  exact boxProblemsAlongTree_aux_comp (pairT h k) (boxProblemsAlongTree_aux_prim .get
    (boxProblemsAlongTree_aux_width (pairT h k)) (sizeT (pairT h k)) w fun i ↦ by simp [Prim.eval])

theorem boxProblemsAlongTree_aux_tab
    (h : RunT N R s (fun i ↦ .idx (m i)))
    (k : RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ v i.1 i.2)) :
    RunT N R s (fun i ↦ .vec (m i) (v i)) := by
  have hm := boxProblemsAlongTree_aux_idx h
  obtain ⟨p,c,e,no,t,wt⟩ := h
  obtain ⟨q,d,f,nd,u,wu⟩ := k
  refine ⟨.tab p q, fun i ↦ (c i).join (.many fun j ↦ d ⟨i,j⟩),
    fun i ↦ .tab (e i) (fun j ↦ f ⟨i,j⟩), ?_,
    (t.add (boxProblemsAlongTree_aux_many hm u)).add (.const 1),
    wt.max (boxProblemsAlongTree_aux_manyBits wu)⟩
  intro i
  simp [Cost.join, Cost.many, no, nd]

theorem boxProblemsAlongTree_aux_loop {f : Ω → ℕ → Value}
    (h : RunT N R s (fun i ↦ .idx (m i))) (init : RunT N R s (fun i ↦ f i 0))
    (k : RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ .pair (s i.1) (.pair (.idx i.2.val) (f i.1 i.2.val)))
      (fun i ↦ f i.1 (i.2.val+1))) : RunT N R s (fun i ↦ f i (m i)) := by
  have hm := boxProblemsAlongTree_aux_idx h
  obtain ⟨p,c,e,no,t,wt⟩ := h
  obtain ⟨q,b,a,nb,tb,wb⟩ := init
  obtain ⟨r,d,g,nd,u,wu⟩ := k
  refine ⟨.loop p q r, fun i ↦ (c i).join ((b i).join (.many fun j ↦ d ⟨i,j⟩)),
    fun i ↦ .loop (y := f i) (e i) (a i) (fun j ↦ g ⟨i,j⟩), ?_,
    (t.add ((tb.add (boxProblemsAlongTree_aux_many hm u)).add (.const 1))).add (.const 1),
    wt.max (wb.max (boxProblemsAlongTree_aux_manyBits wu))⟩
  intro i
  simp [Cost.join, Cost.many, no, nb, nd]

theorem boxProblemsAlongTree_aux_source (h : RunT N R s x) :
    Time N (fun i ↦ (s i).words) := by
  obtain ⟨p,c,e,no,t,wt⟩ := h
  exact t.mono fun i ↦ (boxProblemsAlongTree_aux_words (e i)).1

theorem boxProblemsAlongTree_aux_all {P : ∀ i, Fin (m i) → Prop}
    [∀ i, DecidablePred (P i)]
    (h : RunT N R s (fun i ↦ .idx (m i)))
    (test : RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ .bit (decide (P i.1 i.2)))) :
    RunT N R s (fun i ↦ .bit (decide (∀ j, P i j))) := by
  let F := fun i (k : ℕ) ↦ ∀ j, (j : Fin (m i)).val < k → P i j
  let f := fun i k ↦ Value.bit (decide (F i k))
  have ht : RunT N R s (fun i ↦ f i (m i)) := by
    refine boxProblemsAlongTree_aux_loop h ?_ ?_
    · exact boxProblemsAlongTree_aux_bit .eq (pairT h h)
        (fun i ↦ by simp [Prim.eval, F])
    · have hw : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (s i.1).words) :=
        (boxProblemsAlongTree_aux_source h).pull _
      have hm := boxProblemsAlongTree_aux_idx h
      have wi : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
        WordCost.index (hm.pull Sigma.fst)
      have arg : RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1)
          (fun i ↦ .pair (s i.1) (.pair (.idx i.2.val) (f i.1 i.2.val)))
          (fun i ↦ .pair (s i.1) (.pair (.idx i.2.val) (f i.1 i.2.val))) :=
        boxProblemsAlongTree_aux_arg (WordCost.pair hw (WordCost.pair wi (.const 1)))
          (((boxProblemsAlongTree_aux_inputWidth h).pull Sigma.fst).max (.const 0))
      have t := boxProblemsAlongTree_aux_comp (pairT (leftT arg) (leftT (rightT arg))) test
      refine boxProblemsAlongTree_aux_bit .and (pairT (rightT (rightT arg)) t) ?_
      intro i
      have eq : F i.1 (i.2.val + 1) ↔ F i.1 i.2.val ∧ P i.1 i.2 := by
        constructor
        · exact fun ht ↦ ⟨fun j hj ↦ ht j (by omega), ht i.2 (by omega)⟩
        · rintro ⟨ht,hi⟩ j hj
          rcases (Nat.le_of_lt_succ hj).eq_or_lt with e | lt
          · exact (Fin.ext e).symm ▸ hi
          · exact ht j lt
      simp [Prim.eval, f, eq]
  convert ht using 2
  simp [f, F]

end Control
local notation "DoesT" => boxProblemsAlongTree_aux_Computes
local notation "lenT" => boxProblemsAlongTree_aux_len
local notation "compT" => boxProblemsAlongTree_aux_comp

section Bounds

variable {Ω : Type*} {N R m : Ω → ℕ} {s : Ω → Value} {B : ∀ i, Box (m i)}

theorem boxProblemsAlongTree_aux_indexArg (h : RunT N R s (fun i ↦ .idx (m i))) :
    RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ .pair (s i.1) (.idx i.2.val)) :=
  boxProblemsAlongTree_aux_arg (WordCost.pair
    ((boxProblemsAlongTree_aux_source h).pull Sigma.fst)
    (WordCost.index ((boxProblemsAlongTree_aux_idx h).pull Sigma.fst)))
    (((boxProblemsAlongTree_aux_inputWidth h).pull Sigma.fst).max (.const 0))

private theorem boxProblemsAlongTree_aux_present
    (mask : RunT N R s (fun i ↦ (B i).boundMask)) :
    RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1)
      (fun i ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ .bit (decide (((B i.1).lower i.2).isSome ∧ ((B i.1).upper i.2).isSome))) := by
  have arg := boxProblemsAlongTree_aux_indexArg (lenT mask)
  have h := boxProblemsAlongTree_aux_get (j := fun i : Steps m ↦ i.2)
    (compT (leftT arg) (pullT mask Sigma.fst)) (rightT arg)
  exact boxProblemsAlongTree_aux_bit .and h (fun i ↦ by simp [Prim.eval])

private theorem boxProblemsAlongTree_aux_boundedTest
    (mask : RunT N R s (fun i ↦ (B i).boundMask)) :
    RunT N R s (fun i ↦ .bit (decide (B i).Bounded)) := by
  unfold Box.Bounded
  convert boxProblemsAlongTree_aux_all (P := fun i j ↦ ((B i).lower j).isSome = true ∧
    ((B i).upper j).isSome = true) (lenT mask) (boxProblemsAlongTree_aux_present mask) using 2
  simp

private theorem boxProblemsAlongTree_aux_crossedTest
    (mask : RunT N R s (fun i ↦ (B i).boundMask))
    (input : RunT N R s (fun i ↦ (B i).input)) :
    RunT N R s (fun i ↦ .bit (decide (B i).Crossed)) := by
  let P := fun i j ↦ ¬ ∃ a b, (B i).lower j = some a ∧ (B i).upper j = some b ∧ b < a
  have valid : RunT N R s (fun i ↦ .bit (decide (∀ j, P i j))) := by
    refine boxProblemsAlongTree_aux_all (P := P) (lenT mask) ?_
    have arg := boxProblemsAlongTree_aux_indexArg (lenT mask)
    have entries := compT (leftT arg) (pullT input Sigma.fst)
    have lo := boxProblemsAlongTree_aux_get (j := fun i : Steps m ↦ i.2) (leftT (rightT entries)) (rightT arg)
    have hi := boxProblemsAlongTree_aux_get (j := fun i : Steps m ↦ i.2) (leftT (rightT (rightT entries))) (rightT arg)
    let C := fun i : Steps m ↦
      ((B i.1).lower i.2).isSome = true ∧ ((B i.1).upper i.2).isSome = true
    refine boxProblemsAlongTree_aux_branch (P := C)
      (boxProblemsAlongTree_aux_present mask) ?_ ?_
    · let a := fun i : Subtype C ↦ ((B i.val.1).lower i.val.2).getD 0
      let b := fun i : Subtype C ↦ ((B i.val.1).upper i.val.2).getD 0
      have ha (i : Subtype C) : (B i.val.1).lower i.val.2 = some (a i) := by
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp i.property.1
        simp [a, hz]
      have hb (i : Subtype C) : (B i.val.1).upper i.val.2 = some (b i) := by
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp i.property.2
        simp [b, hz]
      have l := pullT lo (Subtype.val (p := C))
      have u := pullT hi (Subtype.val (p := C))
      simp only [ha, hb, Box.endpoint] at l u
      refine boxProblemsAlongTree_aux_bit .leQ (pairT (rightT l) (rightT u)) ?_
      intro i
      simp [Prim.eval, P, ha, hb]
    · refine boxProblemsAlongTree_aux_bit .eq
        (pullT (pairT (rightT arg) (rightT arg)) Subtype.val) ?_
      intro i
      have hp : P i.val.1 i.val.2 := by
        rintro ⟨a,b,ha,hb,_⟩
        exact i.property (by simp [C,ha,hb])
      simp [Prim.eval,hp]
  refine boxProblemsAlongTree_aux_bit .not valid ?_
  intro i
  have hnot : (∀ j, P i j) ↔ ¬ (B i).Crossed := by simp [P,Box.Crossed]
  by_cases h : (B i).Crossed <;> simp [Prim.eval,hnot,h]

end Bounds

section Input

variable {Ω : Type*} {N m t p : Ω → ℕ}

theorem boxProblemsAlongTree_aux_inputWords
    {A : ∀ i, Presentation (m i) (p i)} {B : ∀ i, Box (m i)}
    {T : ∀ i, SpaceTree (m i) (t i)} {c : Ω → ℕ}
    (hm : Time N m) (ht : Time N t) (hp : Time N p)
    (hg : Time N (fun i ↦ (B i).labels.m)) :
    Time N (fun i ↦ (start (.pair (B i).boundMask ((T i).problemInput (A i) (B i) (c i)))).words) := by
  have mat : Time N (fun i ↦ (A i).input.words) := by
    have row := ((hp.add hp).add (.const 1))
    have col := ((hm.add hm).add (.const 1))
    have first := ((hm.mul row).add hm).add (.const 1)
    have second := ((hp.mul col).add hp).add (.const 1)
    refine ((Small.const 1).add (((hp.add (.const 1)).add (first.max second)).add
      (.const 1)) |>.add (.const 1)).mono ?_
    intro i
    cases A i <;> simp only [Presentation.input,Value.words,Value.integerMatrix,Value.integerVector,
      Value.rats, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  have labels : Time N (fun i ↦ (B i).labels.input.words) := by
    refine WordCost.pair (WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_))
      (WordCost.pair (WordCost.vec hm ?_) ?_)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index hg
  have box : Time N (fun i ↦ (B i).input.words) := by
    refine WordCost.pair (WordCost.fractions hm) (WordCost.pair (WordCost.vec hm ?_)
      (WordCost.pair (WordCost.vec hm ?_) (WordCost.pair (WordCost.vec hm (.const 1)) labels)))
    · exact (Small.const 3).mono fun i ↦ by cases (B i.1).lower i.2 <;> simp [Box.endpoint, Value.words]
    · exact (Small.const 3).mono fun i ↦ by cases (B i.1).upper i.2 <;> simp [Box.endpoint, Value.words]
  have tree : Time N (fun i ↦ (T i).input.words) :=
    WordCost.pair (WordCost.vec ht (WordCost.vec (ht.pull _) (.const 1)))
      (WordCost.vec hm (WordCost.index (ht.pull _)))
  refine WordCost.pair (.const 4) (WordCost.pair (WordCost.vec hm (.const 3))
    (WordCost.pair (WordCost.pair mat box) (WordCost.pair tree ?_)))
  refine (Small.const 3).mono fun i ↦ ?_
  split <;> simp [Value.words]

end Input

def boxProblemsAlongTree_aux_trialData {p : ℕ}
    (A : Presentation n p) (B : Box n) (T : SpaceTree n v) (a b : Fin n → ℤ) : Value :=
  .pair (.pair A.input T.input) (.pair (.fractions B.y₀)
    (.pair (.pair (.integerVector a) (.integerVector b))
      (.pair (.integerVector B.profit) B.labels.input)))

/-- One trial has an explicit index for the cap. Its width parameter W
is an upper bound for costs only. -/
def boxProblemsAlongTree_aux_TrialProgram (D g k : ℕ) (q : Program) (d e : ℕ) :=
  ∀ {n v p : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n p)
    (B : Box n) (T : SpaceTree n v) (a b : Fin n → ℤ) (W j : ℕ),
    A.Describes L → B.labels.m ≤ g → T.LeafBounds L D k →
    a ≤ b → (∀ i, b i - a i ≤ (W : ℤ)) →
    let C := { B with lower := some ∘ a, upper := some ∘ b }
    OperationRun q d e (n + W + j + v + p) (n + v + p)
      (.pair (boxProblemsAlongTree_aux_trialData A B T a b) (.idx j))
      (boxProblemsAlongTree_aux_trialOutput C L T j)

private theorem boxProblemsAlongTree_aux_finite
    {D g k d e : ℕ} {q : Program} (trial : boxProblemsAlongTree_aux_TrialProgram D g k q d e)
    {Ω : Type*} {N R n v p W : Ω → ℕ} {s : Ω → Value}
    {A : ∀ i, Presentation (n i) (p i)} {B : ∀ i, Box (n i)}
    {L : ∀ i, RationalSpace (Fin (n i))} {T : ∀ i, SpaceTree (n i) (v i)}
    {a b : ∀ i, Fin (n i) → ℤ}
    (hdim : Time R (fun i ↦ n i + v i + p i))
    (hsize : ∀ i, n i + W i + (T i).B (L i) (B i).y₀.val (W i) + v i + p i ≤ N i)
    (hA : ∀ i, (A i).Describes (L i)) (hg : ∀ i, (B i).labels.m ≤ g)
    (hT : ∀ i, (T i).LeafBounds (L i) D k)
    (hab : ∀ i, a i ≤ b i) (hw : ∀ i j, b i j - a i j ≤ (W i : ℤ))
    (src : RunT N R s (fun i ↦ start (boxProblemsAlongTree_aux_trialData
      (A i) (B i) (T i) (a i) (b i)))) :
    DoesT N R s (fun i ↦ Returns (({ B i with lower := some ∘ a i, upper := some ∘ b i } :
      Box (n i)).Correct (L i))) := by
  let M := fun i ↦ (T i).B (L i) (B i).y₀.val (W i)
  have small : Time N M := Small.base.mono fun i ↦ by
    have := hsize i
    unfold M
    omega
  refine boxProblemsAlongTree_aux_retry (p := q) (d := d) (e := e)
    (dim := fun i ↦ n i + v i + p i) src small hdim ?_
  intro i j hj
  obtain ⟨t,out,e,no,ht,bits,ok⟩ :=
    trial (L i) (A i) (B i) (T i) (a i) (b i) (W i) j (hA i) (hg i) (hT i) (hab i) (hw i)
  refine ⟨t,out,e,no,ht.trans (Nat.pow_le_pow_left ?_ _),
    bits, boxProblemsAlongTree_aux_trialCorrect _ _ _ (a := a i) (b := b i) rfl rfl (hw i) ok⟩
  have := hsize i
  unfold M at hj
  omega

private theorem boxProblemsAlongTree_aux_isFinite (B : Box n) (g c : ℕ)
    (hc : ¬B.Crossed) (hf : B.Bounded) :
    ∃ (a b : Fin n → ℤ), B.lower = some ∘ a ∧ B.upper = some ∘ b ∧
      a ≤ b ∧ ∀ i, b i - a i ≤ (B.width g c : ℤ) := by
  choose a ha using fun i ↦ Option.isSome_iff_exists.mp (hf i).1
  choose b hb using fun i ↦ Option.isSome_iff_exists.mp (hf i).2
  refine ⟨a,b,funext ha,funext hb,fun i ↦ le_of_not_gt fun h ↦
    hc ⟨i,_,_,ha i,hb i,h⟩, ?_⟩
  intro i
  rw [Box.width, ite_eq_right hc, ite_eq_left hf]
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun i ↦ ((B.upper i).getD 0 - (B.lower i).getD 0).toNat) (Finset.mem_univ i)
  simp only [ha, hb, Option.getD_some] at h
  simp only [ha, hb, Option.getD_some]
  omega

private theorem boxProblemsAlongTree_aux_takeEnds {Ω : Type*} {N R n : Ω → ℕ} {s : Ω → Value}
    {a : ∀ i, Fin (n i) → ℤ}
    (h : RunT N R s (fun i ↦ .vec (n i) (fun j ↦ Box.endpoint (some (a i j))))) :
    RunT N R s (fun i ↦ .integerVector (a i)) := by
  refine boxProblemsAlongTree_aux_tab (lenT h) ?_
  have arg := boxProblemsAlongTree_aux_indexArg (lenT h)
  exact rightT (boxProblemsAlongTree_aux_get (j := fun i : Steps n ↦ i.2)
    (compT (leftT arg) (pullT h Sigma.fst)) (rightT arg))

private theorem boxProblemsAlongTree_aux_keep (B : Box n) (L : RationalSpace (Fin n))
    (a b : Fin n → ℤ) (ha : B.lower = some ∘ a) (hb : B.upper = some ∘ b)
    (hab : a ≤ b) {W : ℕ} (hw : ∀ i, b i - a i ≤ (W : ℤ)) :
    B.Narrowed L W (.pair (.bit true) (.pair (.pair (.integerVector a) (.integerVector b))
      (.pair (.bit false) (.bit false)))) := by
  refine .inr ⟨a,b,_,rfl,hab,?_,?_,hw,?_⟩
  · simp [IP.Within,ha,hb,show ∀ i, a i ≤ b i from hab]
  · simp [IP.Within,ha,hb,show ∀ i, a i ≤ b i from hab]
  · rw [← ha, ← hb]
    exact ⟨Iff.rfl,.inl ⟨rfl,fun _ h ↦ h⟩⟩

section Preprocessing

variable {Ω : Type*} {N R n v p c : Ω → ℕ} {s : Ω → Value} {g : ℕ}
  {A : ∀ i, Presentation (n i) (p i)} {B : ∀ i, Box (n i)}
  {L : ∀ i, RationalSpace (Fin (n i))} {T : ∀ i, SpaceTree (n i) (v i)}

private theorem boxProblemsAlongTree_aux_weakenNarrow {m W : ℕ}
    {C : Box m} {U : RationalSpace (Fin m)} {x : Value} {w : ℕ}
    (h : C.Narrowed U w x) (hw : w ≤ W) : C.Narrowed U W x := by
  rcases h with h | ⟨a,b,r,e,ab,ha,hb,hd,ok⟩
  · exact .inl h
  · exact .inr ⟨a,b,r,e,ab,ha,hb,fun i ↦ (hd i).trans (by exact_mod_cast hw),ok⟩

private theorem boxProblemsAlongTree_aux_infinite
    (hg : 1 ≤ g) (size : ∀ i, n i + (B i).width g (c i) + p i ≤ N i)
    (hdim : Time R (fun i ↦ n i + p i))
    (hA : ∀ i, (A i).Describes (L i)) (hG : ∀ i, (B i).labels.m ≤ g)
    (hC : ∀ i, (B i).CircuitBound (L i) (c i))
    (nc : ∀ i, ¬ (B i).Crossed) (nb : ∀ i, ¬ (B i).Bounded)
    (input : RunT N R s (fun i ↦ start (.pair (B i).boundMask
      ((T i).problemInput (A i) (B i) (c i))))) :
    DoesT N R s (fun i ↦ (B i).Narrowed (L i) ((B i).width g (c i))) := by
  obtain ⟨clip,d,e,hclip⟩ := (narrowBoxesFromCircuitBound g hg).2
  have reg := rightT (rightT (rightT (rightT input)))
  simp only [nb, ↓reduceIte] at reg
  have data := leftT (rightT (rightT input))
  have req : RunT N R s (fun i ↦ start (.pair ((B i).problemInput (A i)) (.rat (c i)))) :=
    pairT (leftT input)
      (pairT (pairT (leftT data) (pairT (leftT (rightT input)) (rightT data))) (rightT reg))
  refine boxProblemsAlongTree_aux_call (p := clip) (d := d) (e := e) (m := N)
    (dim := fun i ↦ n i + p i) req Small.base hdim ?_
  intro i
  obtain ⟨h1,h2⟩ := hC i (nc i) (nb i)
  obtain ⟨t,out,run,no,ht,bits,h⟩ := hclip _ _ _ _ (hA i) h1 h2 (hG i)
  have eq : (B i).width g (c i) = 2 * (n i + g) * c i := by simp [Box.width,nc,nb]
  have hle : c i ≤ (B i).width g (c i) := by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have rank : finrank ℚ (L i) ≤ n i := by
    simpa using (L i).finrank_le
  refine ⟨t,out,run,no,ht.trans (Nat.pow_le_pow_left (by have := size i; omega) _),
    bits, boxProblemsAlongTree_aux_weakenNarrow h ?_⟩
  rw [eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

private theorem boxProblemsAlongTree_aux_finiteEnds
    (nc : ∀ i, ¬ (B i).Crossed) (hf : ∀ i, (B i).Bounded)
    (input : RunT N R s (fun i ↦ (B i).input)) :
    DoesT N R s (fun i ↦ (B i).Narrowed (L i) ((B i).width g (c i))) := by
  choose a b ha hb hab hw using fun i ↦ boxProblemsAlongTree_aux_isFinite
    (B i) g (c i) (nc i) (hf i)
  have lo := leftT (rightT input)
  have hi := leftT (rightT (rightT input))
  simp only [ha, hb, Function.comp_apply] at lo hi
  have r := pairT (boxProblemsAlongTree_aux_takeEnds lo) (boxProblemsAlongTree_aux_takeEnds hi)
  have yes : RunT N R s (fun _ ↦ .bit true) :=
    boxProblemsAlongTree_aux_bit .eq (pairT (lenT lo) (lenT lo))
      (fun i ↦ by simp [Prim.eval])
  have no : RunT N R s (fun _ ↦ .bit false) :=
    boxProblemsAlongTree_aux_bit .not yes (fun _ ↦ rfl)
  exact ⟨_, pairT yes (pairT r (pairT no no)), fun i ↦
    boxProblemsAlongTree_aux_keep _ _ _ _ (ha i) (hb i) (hab i) (hw i)⟩

private theorem boxProblemsAlongTree_aux_preprocess
    (hg : 1 ≤ g) (size : ∀ i, n i + (B i).width g (c i) + p i ≤ N i)
    (hdim : Time R (fun i ↦ n i + p i))
    (hA : ∀ i, (A i).Describes (L i)) (hG : ∀ i, (B i).labels.m ≤ g)
    (hC : ∀ i, (B i).CircuitBound (L i) (c i))
    (input : RunT N R s (fun i ↦ start (.pair (B i).boundMask
      ((T i).problemInput (A i) (B i) (c i))))) :
    DoesT N R s (fun i ↦ (B i).Narrowed (L i) ((B i).width g (c i))) := by
  have mask := leftT (rightT input)
  have box := rightT (leftT (rightT (rightT input)))
  refine boxProblemsAlongTree_aux_split (P := fun i ↦ (B i).Crossed)
    (boxProblemsAlongTree_aux_crossedTest mask box) ?_ ?_
  · have one := leftT (leftT input)
    have no : RunT N R s (fun _ ↦ .bit false) :=
      boxProblemsAlongTree_aux_bit .lt (pairT one one) (fun _ ↦ rfl)
    refine ⟨_,pullT (pairT no no) Subtype.val,fun i ↦ .inl ⟨rfl,?_⟩⟩
    obtain ⟨j,a,b,ha,hb,hlt⟩ := i.property
    intro y hy
    exact hlt.not_ge ((hy.2.1.1 j a ha).trans (hy.2.1.2 j b hb))
  · let F := {i // ¬ (B i).Crossed}
    refine boxProblemsAlongTree_aux_split (P := fun i : F ↦ (B i.val).Bounded)
      (pullT (boxProblemsAlongTree_aux_boundedTest mask) Subtype.val) ?_ ?_
    · exact boxProblemsAlongTree_aux_finiteEnds (Ω := {i : F // (B i.val).Bounded}) (g := g)
        (B := fun i ↦ B i.val.val) (L := fun i ↦ L i.val.val) (c := fun i ↦ c i.val.val)
        (fun i ↦ i.val.property) (fun i ↦ i.property) (pullT box (fun i : {i : F // (B i.val).Bounded} ↦ i.val.val))
    · exact boxProblemsAlongTree_aux_infinite (Ω := {i : F // ¬ (B i.val).Bounded})
        (A := fun i ↦ A i.val.val) (B := fun i ↦ B i.val.val) (L := fun i ↦ L i.val.val)
        (T := fun i ↦ T i.val.val) (c := fun i ↦ c i.val.val)
        hg (fun i ↦ size _) (hdim.pull fun i : {i : F // ¬ (B i.val).Bounded} ↦ i.val.val)
        (fun i ↦ hA _) (fun i ↦ hG _) (fun i ↦ hC _)
        (fun i ↦ i.val.property) (fun i ↦ i.property) (pullT input (fun i : {i : F // ¬ (B i.val).Bounded} ↦ i.val.val))

end Preprocessing

/-! ### Restoring the answer after clipping -/

private def boxProblemsAlongTree_aux_empty : Value := .pair (.bit false) (.bit false)

private theorem boxProblemsAlongTree_aux_tag {Ω : Type*} {N R : Ω → ℕ} {s y : Ω → Value}
    (h : RunT N R s y) (tag : ∀ i, y i = boxProblemsAlongTree_aux_empty ∨
      ∃ z, y i = .pair (.bit true) z) :
    RunT N R s (fun i ↦ .bit (decide (y i ≠ boxProblemsAlongTree_aux_empty))) := by
  have hp (i) : ∃ z, y i = .pair (.bit (decide (y i ≠ boxProblemsAlongTree_aux_empty))) z := by
    rcases tag i with he | ⟨z,he⟩
    · exact ⟨.bit false,by simp [he,boxProblemsAlongTree_aux_empty]⟩
    · exact ⟨z,by simp [he,boxProblemsAlongTree_aux_empty]⟩
  choose z hz using hp
  rw [funext hz] at h
  exact leftT h

private def boxProblemsAlongTree_aux_lift (m : ℕ) (r out : Value)
    (ok : Value → Prop) : Prop :=
  (out = boxProblemsAlongTree_aux_empty ∧ ok out) ∨
  ∃ y : Fin m → ℤ, out = .ipAnswer (.optimal y) ∧
    ((r = boxProblemsAlongTree_aux_empty ∧ ok out) ∨
    ∃ w, r = .pair (.bit true) (.integerVector w) ∧ ok (.ipAnswer (.unbounded y w)))

private theorem boxProblemsAlongTree_aux_liftRun {Ω : Type*} {N R m : Ω → ℕ}
    {s r out : Ω → Value} {ok : Ω → Value → Prop}
    (hr : RunT N R s r) (ho : RunT N R s out)
    (h : ∀ i, boxProblemsAlongTree_aux_lift (m i) (r i) (out i) (ok i)) : DoesT N R s ok := by
  have tag := boxProblemsAlongTree_aux_tag ho fun i ↦ by
    rcases h i with ⟨he,_⟩ | ⟨y,he,_⟩
    · exact .inl he
    · exact .inr ⟨_,he⟩
  refine boxProblemsAlongTree_aux_split (P := fun i ↦ out i ≠ boxProblemsAlongTree_aux_empty)
    tag ?_ ?_
  · let F := {i // out i ≠ boxProblemsAlongTree_aux_empty}
    have hp (i : F) := (h i.1).resolve_left (fun a ↦ i.property a.1)
    choose y he hg using hp
    have tag' := boxProblemsAlongTree_aux_tag (pullT hr (Subtype.val (p :=
      fun i ↦ out i ≠ boxProblemsAlongTree_aux_empty))) fun i ↦ by
        rcases hg i with ⟨h₁,_⟩ | ⟨w,hw,_⟩
        · exact .inl h₁
        · exact .inr ⟨_,hw⟩
    refine boxProblemsAlongTree_aux_split
      (P := fun i : F ↦ r i.1 ≠ boxProblemsAlongTree_aux_empty) tag' ?_ ?_
    · let G := {i : F // r i.1 ≠ boxProblemsAlongTree_aux_empty}
      have pos (i : G) := (hg i.1).resolve_left (fun a ↦ i.property a.1)
      choose w hw hgood using pos
      have r' := pullT hr (fun i : G ↦ i.val.val)
      have out' := pullT ho (fun i : G ↦ i.val.val)
      rw [funext hw] at r'
      rw [funext (fun i : G ↦ he i.val)] at out'
      exact ⟨_,pairT (leftT out') (pairT (leftT r')
        (pairT (rightT (rightT out')) (rightT r'))),hgood⟩
    · refine ⟨_,pullT ho (fun i : {i : F // ¬ r i.1 ≠ boxProblemsAlongTree_aux_empty} ↦
        i.val.val),fun i ↦ ?_⟩
      exact ((hg i.val).resolve_right (by
        rintro ⟨w,hw,_⟩
        exact i.property (by simp [hw,boxProblemsAlongTree_aux_empty]))).2
  · refine ⟨_,pullT ho Subtype.val,fun i ↦ ?_⟩
    exact ((h i.val).resolve_right (by
      rintro ⟨y,he,_⟩
      exact i.property (by simp [he,Value.ipAnswer,boxProblemsAlongTree_aux_empty]))).2

private theorem boxProblemsAlongTree_aux_unpack {B : Box n} {L : RationalSpace (Fin n)}
    {W : ℕ} {z : Value} (h : B.Narrowed L W z) (hz : z ≠ boxProblemsAlongTree_aux_empty) :
    ∃ (a b : Fin n → ℤ) (r : Value),
      z = .pair (.bit true) (.pair (.pair (.integerVector a) (.integerVector b)) r) ∧
      a ≤ b ∧ (∀ i, b i - a i ≤ (W : ℤ)) ∧
      ∀ out, Returns (({ B with lower := some ∘ a, upper := some ∘ b } : Box n).Correct L) out →
        boxProblemsAlongTree_aux_lift n r out (Returns (B.Correct L)) := by
  obtain ⟨a,b,r,e,hab,_,_,hw,hfeas,hr⟩ := h.resolve_left (fun h' ↦ hz h'.1)
  refine ⟨a,b,r,e,hab,hw,?_⟩
  rintro _ ⟨ans,rfl,hans⟩
  cases ans with
  | infeasible =>
    refine .inl ⟨rfl,.infeasible,rfl,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := hfeas.mpr ⟨x,hx⟩
    exact hans y hy
  | optimal y =>
    refine .inr ⟨y,rfl,?_⟩
    rcases hr with ⟨hr,ok⟩ | ⟨w,hr,_,_,_,_,ok⟩
    · exact .inl ⟨hr,.optimal y,rfl,ok y hans⟩
    · exact .inr ⟨w,hr,.unbounded y w,rfl,ok y hans.1⟩
  | unbounded y w =>
    exact (boxProblemsAlongTree_aux_bounded
      (B := { B with lower := some ∘ a, upper := some ∘ b })
      (L := L) (fun i ↦ ⟨rfl,rfl⟩) y w hans).elim

private structure boxProblemsAlongTree_aux_Instance (D g k : ℕ) where
  n : ℕ
  v : ℕ
  p : ℕ
  L : RationalSpace (Fin n)
  A : Presentation n p
  B : Box n
  T : SpaceTree n v
  c : ℕ
  desc : A.Describes L
  group : B.labels.m ≤ g
  leaves : T.LeafBounds L D k
  circuit : B.CircuitBound L c

theorem boxProblemsAlongTree_aux_reduce {D g k : ℕ} (hg : 1 ≤ g)
    {q : Program} {d e : ℕ} (trial : boxProblemsAlongTree_aux_TrialProgram D g k q d e) :
    ∃ (program : Program) (degree width : ℕ), ∀ {n v p : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n p) (B : Box n) (T : SpaceTree n v) (c : ℕ),
      A.Describes L → B.labels.m ≤ g → T.LeafBounds L D k → B.CircuitBound L c →
      let W := B.width g c
      OperationRun program degree width (n + W + T.B L B.y₀.val W + v + p) (n + v + p)
        (.pair B.boundMask (T.problemInput A B c)) (Returns (B.Correct L)) := by
  let Ω := boxProblemsAlongTree_aux_Instance D g k
  let W := fun i : Ω ↦ i.B.width g i.c
  let N := fun i : Ω ↦ i.n + W i + i.T.B i.L i.B.y₀.val (W i) + i.v + i.p
  let s := fun i : Ω ↦ start (.pair i.B.boundMask (i.T.problemInput i.A i.B i.c))
  let R := fun i : Ω ↦ i.n + i.v + i.p + (s i).width
  have words : Time N (fun i ↦ (s i).words) := by
    refine boxProblemsAlongTree_aux_inputWords (Ω := Ω) (A := fun i ↦ i.A)
      (B := fun i ↦ i.B) (T := fun i ↦ i.T) (c := fun i ↦ i.c)
      (Small.base.mono ?_) (Small.base.mono ?_) (Small.base.mono ?_)
      ((Small.const g).mono fun i ↦ i.group)
    all_goals intro i; unfold N; omega
  have arg : RunT N R s s := boxProblemsAlongTree_aux_arg words
    (Small.base.mono fun i ↦ Nat.le_add_left _ _)
  obtain ⟨raw,hr,hr'⟩ := boxProblemsAlongTree_aux_preprocess
    (Ω := Ω) (A := fun i ↦ i.A) (B := fun i ↦ i.B) (T := fun i ↦ i.T)
    (c := fun i ↦ i.c) (L := fun i ↦ i.L) (N := N) hg
    (by intro i; unfold N W; omega) (Small.base.mono fun i ↦ by unfold R; omega)
    (fun i ↦ i.desc) (fun i ↦ i.group)
    (fun i ↦ i.circuit) arg
  have tag := boxProblemsAlongTree_aux_tag hr fun i ↦ by
    rcases hr' i with ⟨e,_⟩ | ⟨a,b,r,e,_⟩
    · exact .inl e
    · exact .inr ⟨_,e⟩
  have solve : DoesT N R s (fun i ↦ Returns (i.B.Correct i.L)) := by
    refine boxProblemsAlongTree_aux_split (P := fun i ↦ raw i ≠ boxProblemsAlongTree_aux_empty)
      tag ?_ ?_
    · let F := {i : Ω // raw i ≠ boxProblemsAlongTree_aux_empty}
      choose a b reply eq hab hw restore using fun i : F ↦
        boxProblemsAlongTree_aux_unpack (hr' i.val) i.property
      have raw' := pullT hr (fun i : F ↦ i.val)
      rw [funext eq] at raw'
      have data := pullT arg (fun i : F ↦ i.val)
      have input := rightT (rightT data)
      have box := rightT (leftT input)
      have testInput : RunT (fun i : F ↦ N i.val) (fun i ↦ R i.val) (fun i ↦ s i.val)
          (fun i ↦ start (boxProblemsAlongTree_aux_trialData
            i.val.A i.val.B i.val.T (a i) (b i))) :=
        pairT (leftT data) (pairT (pairT (leftT (leftT input)) (leftT (rightT input)))
          (pairT (leftT box) (pairT (leftT (rightT raw')) (rightT (rightT (rightT box))))))
      obtain ⟨out,run,ok⟩ := boxProblemsAlongTree_aux_finite
        (Ω := F) (A := fun i ↦ i.val.A) (B := fun i ↦ i.val.B) (T := fun i ↦ i.val.T)
        (L := fun i ↦ i.val.L) (N := fun i ↦ N i.val) (W := fun i ↦ W i.val)
        trial (Small.base.mono fun _ ↦ Nat.le_add_right _ _) (fun _ ↦ le_rfl)
        (fun i ↦ i.val.desc) (fun i ↦ i.val.group)
        (fun i ↦ i.val.leaves) hab hw testInput
      exact boxProblemsAlongTree_aux_liftRun (m := fun i : F ↦ i.val.n)
        (rightT (rightT raw')) run (fun i ↦ restore i _ (ok i))
    · refine ⟨_,pullT hr Subtype.val,fun i ↦ ?_⟩
      rcases hr' i.val with ⟨e,h⟩ | ⟨a,b,r,e,_⟩
      · exact ⟨.infeasible,e,h⟩
      · exact (i.property (by simp [e,boxProblemsAlongTree_aux_empty])).elim
  obtain ⟨out,⟨program,c,run,no,small,bits⟩,ok⟩ := solve
  obtain ⟨degree,time⟩ := small.bound
  obtain ⟨width,registers⟩ := bits.bound
  refine ⟨program,degree,width,?_⟩
  intro n v p L A B T ci hA hm hl hc
  let i : Ω := ⟨n,v,p,L,A,B,T,ci,hA,hm,hl,hc⟩
  exact ⟨c i,out i,run i,no i,time i,registers i,ok i⟩

/-! ### Forming the equations for the interfaces -/

section Equations

open GroupSFM GroupConstrainedIP.Certificates

variable {Ω : Type*} {N R m p : Ω → ℕ} {s x y : Ω → Value} {E : Env Ω}

/-- In a batch of table operations the work bound may depend on the number
of rows. The register bound must hold independently of that number. -/
private def boxProblemsAlongTree_aux_batch (N R : Ω → ℕ) (x y : Ω → Value) :=
  ∃ (p : WithLiterals.Code) (t : Ω → Cost), (∀ i, WithLiterals.Exec silent p (x i) (t i) (y i)) ∧
    Time N (fun i ↦ (t i).time) ∧ Time R (fun i ↦ (t i).bits)

private theorem boxProblemsAlongTree_aux_simulate
    (unit : RunT N R s (fun _ ↦ Seed.seed true)) (src : RunT N R s x)
    (prog : boxProblemsAlongTree_aux_batch N R x y) : RunT N R s y := by
  obtain ⟨p,t,ht,hw,hb⟩ := prog
  choose c he hs sb _ using fun i ↦ Seed.Integral.simulate
    (WithLiterals.IExec.rational (ht i)) (le_max_right (t i).bits 3) le_rfl (le_max_left _ _)
  refine compT (pairT unit src) ⟨.code _,c,fun i ↦ .code (he i),
    fun i ↦ (Seed.Integral.noCalls (he i)).1,?_,(hb.max (.const 3)).mono sb⟩
  exact (hw.mul ((Small.const 64).mul ((((Small.const 8).mul hw).add (.const 80)).pow 2))).mono
    fun i ↦ le_trans (Nat.le_add_right ..) (hs i)

def boxProblemsAlongTree_aux_localEnv (x : Ω → Value) :=
  make (fun i ↦ (x i).words) x Small.base

abbrev boxProblemsAlongTree_aux_envOf (_ : RunT N R s x) :=
  boxProblemsAlongTree_aux_localEnv x

/-- An ordinary strongly polynomial subroutine suffices when the number of
input words is itself polynomial in the register allowance. -/
theorem boxProblemsAlongTree_aux_local
    (unit : RunT N R s (fun _ ↦ Seed.seed true)) (src : RunT N R s x)
    (words : Time R (fun i ↦ (x i).words))
    (prog : SP (boxProblemsAlongTree_aux_localEnv x) y) : RunT N R s y := by
  apply boxProblemsAlongTree_aux_simulate unit src
  obtain ⟨p,t,run,fit,_⟩ := prog
  have ex (i) : WithLiterals.Exec silent p (x i) (t i) (y i) := run i
  obtain ⟨d,hd⟩ := fit.time.bound
  obtain ⟨e,he⟩ := fit.bits
  refine ⟨p,t,ex,(((sizeT src).add (.const 2)).pow d).mono hd,?_⟩
  exact (((words.add (boxProblemsAlongTree_aux_width src)).add (.const 2)).pow e).mono
    fun i ↦ he i (x i).width ⟨le_rfl,(ex i).silent.2.le.trans (Nat.zero_le _)⟩

/-- The pivot size is unrestricted here. The determinant is used as a
multiplier in rational registers, never as an iteration count. -/
private theorem boxProblemsAlongTree_aux_residual
    {I : Ω → Instance} {D : Ω → ℕ} (valid : ∀ i, (I i).Promised (D i))
    (data : SP E (fun i ↦ .mat (overQ (I i).A))) :
    SP E (fun i ↦ .mat (overQ (Pivot.K (valid i)))) := by
  have ids := data.greedyOrder data.len.empty (fun i ↦ (valid i).1)
  have block := data.pickRows ids
  have sel : SP E (fun i ↦ .mat (overQ (Pivot.selector (valid i)))) := by
    refine (data.len.identityMatrix.pickRows ids).congr fun i ↦ ?_
    apply congrArg Value.mat
    ext j k
    simp [Pivot.selector,Pivot.rows,overQ,Matrix.one_apply]
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Pivot.nonsingular (valid i)))
  have diag := data.len.identityMatrix.matrixScale inv.fst
  have prod := (data.matrixMul inv.snd block.len).matrixMul sel data.len
  refine Run.congr (x := fun i ↦ Value.mat
    (((Pivot.block (valid i)).det.natAbs : ℚ) • (1 : Matrix (Fin (I i).m) (Fin (I i).m) ℚ) -
      overQ (I i).A * overQ (IP.Lattice.numerator (Pivot.block (valid i))) *
        overQ (Pivot.selector (valid i)))) ?_ fun i ↦ congrArg Value.mat (Pivot.cast_K (valid i)).symm
  refine data.len.vec fun _ l hi ↦ (data.len.pull l).vector fun _ t hj ↦ ?_
  exact ((((diag.pull l).line hi).pull t).entry hj).subQ
    ((((prod.pull l).line hi).pull t).entry hj)

private def boxProblemsAlongTree_aux_basisBit {p : ℕ} : Presentation n p → Prop
  | .basis _ => True
  | .equations _ => False

def boxProblemsAlongTree_aux_equationOutput (L : RationalSpace (Fin n)) (x : Value) :=
  ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin n) ℤ), x = .integerMatrix Q ∧ kernel Q = L ∧ r ≤ n

private theorem boxProblemsAlongTree_aux_basisRun
    (hm : Time R m) (hp : Time R p)
    {L : ∀ i, RationalSpace (Fin (m i))}
    {Φ : ∀ i, Matrix (Fin (m i)) (Fin (p i)) ℤ}
    (h : ∀ i, IntegralBasis (Φ i) (L i))
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (data : RunT N R s (fun i ↦ .integerMatrix (Φ i))) :
    DoesT N R s (fun i ↦ boxProblemsAlongTree_aux_equationOutput (L i)) := by
  let I : Ω → Instance := fun i ↦ ⟨m i,p i,Φ i,0,0⟩
  let D := fun i ↦ Finset.univ.sup
    (fun j : Fin (p i) → Fin (m i) ↦ ((Φ i).submatrix j id).det.natAbs)
  have valid (i) : (I i).Promised (D i) := by
    refine ⟨?_, fun j ↦ Finset.le_sup (f := fun j : Fin (p i) → Fin (m i) ↦
      ((Φ i).submatrix j id).det.natAbs) (Finset.mem_univ j)⟩
    change (overQ (Φ i)).rank = p i
    rw [rank_eq_finrank_span_cols, finrank_span_eq_card (h i).1, Fintype.card_fin]
  let E := boxProblemsAlongTree_aux_localEnv (fun i ↦ Value.integerMatrix (Φ i))
  have input : SP E (fun i ↦ .mat (overQ (I i).A)) := Run.arg E
  have prog := boxProblemsAlongTree_aux_residual valid input
  refine ⟨_,boxProblemsAlongTree_aux_local unit data
    (WordCost.vec hm (WordCost.vec (hp.pull Sigma.fst) (.const 1))) prog,fun i ↦
    ⟨_,Pivot.K (valid i),rfl,?_,le_rfl⟩⟩
  have hl : Cap.rowSpace (Φ i)ᵀ = L i := (h i).2
  have hi : (I i).kernel = Binary.dual (Cap.rowSpace (Φ i)ᵀ) := by
    rw [Cap.dual_rowSpace]
    rfl
  change LinearMap.ker ((Pivot.K (valid i)).map (Int.castRingHom ℚ)).mulVecLin = _
  rw [← Cap.dual_rowSpace,Pivot.rowSpace_K,hi,hl,Binary.dual_dual]

private theorem boxProblemsAlongTree_aux_compressRun
    (hm : Time R m) (hp : Time R p)
    {L : ∀ i, RationalSpace (Fin (m i))}
    {M : ∀ i, Matrix (Fin (p i)) (Fin (m i)) ℤ}
    (h : ∀ i, kernel (M i) = L i)
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (data : RunT N R s (fun i ↦ .integerMatrix (M i))) :
    DoesT N R s (fun i ↦ boxProblemsAlongTree_aux_equationOutput (L i)) := by
  let E := boxProblemsAlongTree_aux_localEnv (fun i ↦ Value.integerMatrix (M i))
  let A := fun i ↦ overQ (M i)
  have input : SP E (fun i ↦ .mat (A i)) := Run.arg E
  have ids := input.greedyOrder (r := fun i ↦ Elimination.count (A i))
    input.len.empty (fun i ↦ (Elimination.count_eq (A i)).symm)
  let Q := fun i ↦ (M i).submatrix (Elimination.selected (A i)) id
  refine ⟨_,boxProblemsAlongTree_aux_local unit data
    (WordCost.vec hp (WordCost.vec (hm.pull Sigma.fst) (.const 1))) (input.pickRows ids),
    fun i ↦ ⟨_,Q i,rfl,?_,(Elimination.count_eq (A i)).trans_le (rank_le_width _)⟩⟩
  have hr : Cap.rowSpace (Q i) = Cap.rowSpace (M i) := Elimination.compressed_span (A i)
  rw [← h]
  change LinearMap.ker ((Q i).map (Int.castRingHom ℚ)).mulVecLin =
    LinearMap.ker ((M i).map (Int.castRingHom ℚ)).mulVecLin
  rw [← Cap.dual_rowSpace,hr,Cap.dual_rowSpace]

theorem boxProblemsAlongTree_aux_equationRun
    (hm : Time R m) (hp : Time R p)
    {L : ∀ i, RationalSpace (Fin (m i))} {A : ∀ i, Presentation (m i) (p i)}
    (h : ∀ i, (A i).Describes (L i))
    (unit : RunT N R s (fun _ ↦ Seed.seed true)) (data : RunT N R s (fun i ↦ (A i).input)) :
    DoesT N R s (fun i ↦ boxProblemsAlongTree_aux_equationOutput (L i)) := by
  let P := fun i ↦ boxProblemsAlongTree_aux_basisBit (A i)
  have isBasis : RunT N R s (fun i ↦ .bit (decide (P i))) := by
    refine boxProblemsAlongTree_aux_bit .fst data ?_
    intro i
    by_cases hp : P i
    · rw [decide_eq_true hp]
      unfold P at hp
      cases he : A i <;> simp [he,boxProblemsAlongTree_aux_basisBit] at hp; rfl
    · rw [decide_eq_false hp]
      unfold P at hp
      cases he : A i <;> simp [he,boxProblemsAlongTree_aux_basisBit] at hp; rfl
  refine boxProblemsAlongTree_aux_split isBasis ?_ ?_
  · have ex (i : Subtype P) : ∃ Φ, A i.val = .basis Φ := by
      have hh := i.property
      unfold P at hh
      cases he : A i.val with
      | basis Φ => exact ⟨Φ,rfl⟩
      | equations M => rw [he] at hh; exact False.elim hh
    choose Φ he using ex
    have hr := pullT data (@Subtype.val _ P)
    simp only [he, Presentation.input] at hr
    exact boxProblemsAlongTree_aux_basisRun (L := fun i : Subtype P ↦ L i.val)
      (Φ := Φ) (hm.pull Subtype.val) (hp.pull Subtype.val)
      (fun i ↦ by simpa only [he i,Presentation.Describes] using h i.val)
      (pullT unit Subtype.val) (rightT (rightT hr))
  · have ex (i : {i // ¬ P i}) : ∃ M, A i.val = .equations M := by
      have hh := i.property
      unfold P at hh
      cases he : A i.val with
      | equations M => exact ⟨M,rfl⟩
      | basis Φ => rw [he] at hh; exact False.elim (hh trivial)
    choose M he using ex
    have hr := pullT data (@Subtype.val _ (fun i ↦ ¬ P i))
    simp only [he, Presentation.input] at hr
    exact boxProblemsAlongTree_aux_compressRun (L := fun i : {i // ¬ P i} ↦ L i.val)
      (M := M) (hm.pull Subtype.val) (hp.pull Subtype.val)
      (fun i ↦ by simpa only [he i,Presentation.Describes] using h i.val)
      (pullT unit Subtype.val) (rightT (rightT hr))

end Equations
end GroupOptimization.DeltaModularIP
end
