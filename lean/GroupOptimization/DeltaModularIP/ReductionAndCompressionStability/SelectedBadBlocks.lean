import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LipschitzBound
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SelectedTriangles
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SmallestMinor

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

section

-- Before the last step at most u witnesses have been chosen. This leaves
-- enough triples for the next witness even at the stated threshold.
open Finset Binary Mark Mark.Thinning in
private theorem selectedBadBlocks_aux_thin [Fintype E] {e : C → Fin 3 → E} {M : Finset C}
    {B : BinarySpace E} {l u : ℕ} (sep : Separated e M) (sum : ∀ c ∈ M, SumLaw B (e c))
    (links : Links B e M u) (large : 2 * ((u+1) * (l+u)) ≤ M.card) :
    ∃ L ⊆ M, L.card = l ∧ Links B e L 0 := by
  by_contra! fail
  have grow (i : ℕ) (hi : i ≤ u+1) :
      ∃ S, Clean e M S ∧ cutOrder B S + i ≤ 2 * (side e M S).card ∧
        (side e M S).card ≤ i * (l+u) := by
    induction i with
    | zero =>
      refine ⟨∅,?_,?_,?_⟩ <;> simp [Clean,side,votes]
    | succ i ih =>
      obtain ⟨S,hs,lo,size⟩ := ih (by omega)
      have enough : l ≤ (side e M Sᶜ).card := by
        have := size.trans (Nat.mul_le_mul_right _ (show i ≤ u by omega))
        have := partition e M S
        rw [Nat.succ_mul u] at large
        omega
      obtain ⟨L,hl,card⟩ := exists_subset_card_eq enough
      have sub : L ⊆ M := hl.trans (filter_subset _ _)
      obtain ⟨T,ht,lt,bound⟩ := witness sep sum links sub (fail L sub card)
      obtain ⟨clean,eq⟩ := clean_union hs ht
      have dis : Disjoint (side e M S) (side e L T) := by
        refine disjoint_left.mpr fun c h h' ↦ ?_
        exact (votes_compl _ _).mp (mem_filter.mp (hl (mem_filter.mp h').1)).2
          (mem_filter.mp h).2
      have more : side e M S ∪ side e L T ⊆ side e M (S ∪ T) := by
        rw [eq]
        exact union_subset_union (Subset.refl _) (filter_subset_filter _ sub)
      have lower := card_le_card more
      rw [card_union_of_disjoint dis] at lower
      refine ⟨S ∪ T,clean,?_,?_⟩
      · have := cutOrder_union_le B S T
        omega
      rw [eq,Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add size (by rwa [card] at bound))
  obtain ⟨S, _, lo, size⟩ := grow (u+1) le_rfl
  have := Thinning.partition e M S
  have link := links S
  rw [min_eq_left (by omega)] at link
  omega

private theorem selectedBadBlocks_aux_disjoint [Fintype C] {U : BinarySpace E}
    {t : C → Fin 3 → E} (fr : Mark.Frame U t) : DisjointTriples t := by
  refine ⟨fr.inj, fun i j ne ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ ⟨b, eq⟩
  exact fr.separate _ (Finset.mem_univ _) _ (Finset.mem_univ _) ne a b eq.symm

private theorem selectedBadBlocks_aux_cuts [Fintype E] [Fintype C] {U : BinarySpace E}
    {t : C → Fin 3 → E} (fr : Mark.Frame U t) : SelectedCuts U t := by
  intro X whole
  rw [sixElementParcels_aux_count whole, sixElementParcels_aux_count
    (sixElementParcels_aux_compl whole), conn_eq]
  simpa only [add_zero] using fr.links X

private theorem selectedBadBlocks_aux_min [Fintype E] [Fintype C] {U : BinarySpace E}
    {t : C → Fin 3 → E} (fr : Mark.Frame U t) :
    ∃ (F : Type) (_ : Fintype F) (W : BinarySpace F) (s : C → Fin 3 → F),
      Mark.Tagged U t W s ∧ Mark.Smallest W s ∧ InternallyFourConnected W := by
  let test (n : ℕ) := ∃ (F : Type) (_ : Fintype F) (W : BinarySpace F) (s : C → Fin 3 → F),
    Mark.Tagged U t W s ∧ SelectedCuts W s ∧ Nat.card F = n
  have some : ∃ n, test n :=
    ⟨_, E, inferInstance, U, t, Mark.Tagged.refl _ _, selectedBadBlocks_aux_cuts fr, rfl⟩
  obtain ⟨F, inst, W, s, tag, kept, size⟩ := Nat.find_spec some
  have many : 6 ≤ Nat.card C := by rw [Nat.card_eq_fintype_card]; exact fr.many
  have sums (i) : ∑ j, column U (t i j) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply]
    change x.val (t i 0) + x.val (t i 1) + x.val (t i 2) = 0
    rw [fr.sums i _ x.property, CharTwo.add_self_eq_zero]
  have least {G : Type} [Fintype G] (Y : BinarySpace G) (u : C → Fin 3 → G)
      (h : KeepsTriples U t Y u) (cuts : SelectedCuts Y u) : Nat.card F ≤ Nat.card G :=
    size.trans_le (Nat.find_min' some ⟨G, inferInstance, Y, u, smallestMinor_aux_keeps.mp h, cuts, rfl⟩)
  obtain ⟨four, _, _, tri, _⟩ := smallestMinor U t many (selectedBadBlocks_aux_disjoint fr)
    sums (selectedBadBlocks_aux_cuts fr) W s (smallestMinor_aux_keeps.mpr tag) kept least
  have dis : DisjointTriples s := by
    refine ⟨fun i ↦ (tri i).1, fun i j ne ↦ Set.disjoint_left.mpr ?_⟩
    obtain ⟨f, _, _, _, eq, _⟩ := tag
    rintro _ ⟨a, rfl⟩ ⟨b, same⟩
    apply fr.separate i (Finset.mem_univ _) j (Finset.mem_univ _) ne a b
    rw [← eq, ← eq, same]
  have fr' := sixElementParcels_aux_frame many dis
    (fun i _ hx ↦ Binary.Triangle.relation (tri i) hx) kept
  refine ⟨F, inst, W, s, tag, ⟨fr', ?_⟩, four⟩
  intro G inst' Y u h links
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact least Y u (smallestMinor_aux_keeps.mpr (tag.trans h))
    (selectedBadBlocks_aux_cuts (h.frame fr' links))

private theorem selectedBadBlocks_aux_simple [Fintype E] (G : Mark.Ends E T)
    (four : ThreeConnected (Binary.dual (Mark.tension G))) :
    Graph.Simple (⟨G.tail, G.head⟩ : Graph E T) := by
  have connDual := (three_iff _).mp four
  have three : Shared.ThreeConnected (Mark.tension G) :=
    ⟨connDual.1, fun X ↦ by simpa only [Binary.cutOrder_dual] using connDual.2 X⟩
  have simple := Shared.Wing.simple_connected three
  constructor
  · intro i eq
    obtain ⟨_, ⟨v, rfl⟩, ne⟩ := simple.live i (Set.mem_univ _)
    apply ne
    change v (G.head i) - v (G.tail i) = 0
    rw [show G.tail i = G.head i from eq, sub_self]
  intro i j eq
  apply simple.distinct i (Set.mem_univ _) j (Set.mem_univ _)
  rintro _ ⟨v, rfl⟩
  change s(G.tail i, G.head i) = s(G.tail j, G.head j) at eq
  change v (G.head i) - v (G.tail i) = v (G.head j) - v (G.tail j)
  rcases Sym2.eq_iff.mp eq with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]
  rw [l, r]
  exact (by decide : ∀ a b : ZMod 2, a - b = b - a) _ _

private theorem selectedBadBlocks_aux_exhibit [Fintype E] [Fintype C] {U : BinarySpace E}
    {t : C → Fin 3 → E} {n n₀ : ℕ} (threshold : ParcelThreshold n n₀)
    (reg : Binary.Regular U) (fr : Mark.Frame U t) (size : n₀ ≤ Nat.card C) :
    Mark.Exhibits U t Finset.univ n := by
  obtain ⟨F, inst, W, s, tag, small, four⟩ := selectedBadBlocks_aux_min fr
  obtain ⟨v, G, cog, a, eq, net⟩ :=
    Mark.GraphReduction.network Mark.boundaryRank (tag.regular reg) small
  let H : Graph F (Fin v) := ⟨G.tail, G.head⟩
  have type : W = H.cut ∨ (H.Simple ∧ W = dual H.cut ∧ ∀ i, H.Star (s i)) := by
    cases cog
    · exact .inl eq
    refine .inr ⟨selectedBadBlocks_aux_simple G ?_, eq, fun i ↦ ?_⟩
    · rw [eq] at four
      exact four.1
    obtain ⟨u, star⟩ := (show ∃ u, Mark.IsStar G (s i) u (a i) from net.form i)
    refine ⟨u, Set.Subset.antisymm ?_ star.2.2.2⟩
    rintro _ ⟨j, rfl⟩
    rcases star.2.2.1 j with l | r
    · exact .inl l.1
    exact .inr r.2
  obtain ⟨τ, f, Q, b, left, off, shape⟩ := threshold H W s type size
    (selectedBadBlocks_aux_disjoint small.toFrame) (Mark.tripleTest W s small.toFrame).1
    (selectedBadBlocks_aux_cuts small.toFrame)
  let g := fun i j ↦ f (i, Sum.inr j)
  have label : Mark.labels (s ∘ τ) g = f := by
    funext z
    rcases z with ⟨i, j | j⟩
    · exact (left i j).symm
    rfl
  apply Mark.transport U t W s _ n tag
  refine ⟨τ, g, Q, b, τ.injective, fun _ ↦ Finset.mem_univ _, ?_, ?_, ?_⟩
  · rw [label]; exact f.injective
  · rw [label]; exact fun z hz ↦ Set.disjoint_left.mp off hz (Set.mem_range_self z)
  rw [Mark.panel, label]
  ext x
  exact (shape x).trans (forall_congr' fun i ↦
    (sixElementParcels_aux_shape (b i) (fun j ↦ x (i, j))).symm)

private theorem selectedBadBlocks_aux_minor [Fintype E] {V : BinarySpace E} {J R : Set E}
    (sim : Simplification (cleared V J) R) {t : C → Fin 3 → R}
    {W : BinarySpace F} {s : C → Fin 3 → F} (tag : Mark.Tagged (proj (cleared V J) R) t W s) :
    CoordinateMinor (sect V Jᶜ) W := by
  have off (i : R) : i.val ∈ Jᶜ := by
    obtain ⟨x, hx, ne⟩ := sim.live i i.property
    exact fun hi ↦ ne ((Shared.Wing.mem_center_iff.mp hx).2 _ hi)
  let g : R → ↥(Jᶜ : Set E) := fun i ↦ ⟨i.val, off i⟩
  have inj : Injective g := fun _ _ eq ↦ Subtype.ext
    (congrArg (Subtype.val : ↥(Jᶜ : Set E) → E) eq)
  have eq : Replication.copies (sect V Jᶜ) g = proj (cleared V J) R := by
    rw [sect, compl_compl, proj, Replication.copies, ← Submodule.map_comp]
    rfl
  have h : Mark.Tagged (sect V Jᶜ) (fun i ↦ g ∘ t i) (proj (cleared V J) R) t := by
    refine ⟨g, ∅, inj, fun _ ↦ Set.notMem_empty _, fun _ _ ↦ rfl, ?_⟩
    have pins : Block.center (sect V Jᶜ) ∅ = sect V Jᶜ := by
      ext x
      simp [Shared.Wing.mem_center_iff]
    rw [pins, eq]
  obtain ⟨f, Q, fi, avoid, _, rfl⟩ := h.trans tag
  let l : F ↪ ↥(Qᶜ : Set ↥(Jᶜ : Set E)) := ⟨fun i ↦ ⟨f i, avoid i⟩,
    fun _ _ h ↦ fi (congrArg Subtype.val h)⟩
  refine ⟨Q, l, ?_⟩
  rw [sect, compl_compl, proj, ← Submodule.map_comp]
  rfl

open Mark in
private theorem selectedBadBlocks_aux_panel [Fintype E] [Fintype C] {V : BinarySpace E}
    {J R : Set E} {a n n₀ ℓ : ℕ} {t : C → Fin 3 → R}
    (sim : Simplification (cleared V J) R) (center : InternalBound (sect V Jᶜ) a)
    (threshold : ParcelThreshold n n₀) (large : max 6 n₀ ≤ ℓ)
    (fr : Frame (proj (cleared V J) R) t)
    (many : 2 * (8 * a + 1) * (ℓ + 8 * a) ≤ Nat.card C) :
    ∃ (τ : Fin n → C) (f : Fin n → Fin 3 → R) (H : Set R) (b : Fin n → Bool),
      Injective τ ∧ Injective (labels (t ∘ τ) f) ∧
      (∀ z, labels (t ∘ τ) f z ∉ H) ∧
      Binary.distance (panel (proj (cleared V J) R) H (t ∘ τ) f) (shape b) ≤ 4 * a := by
  obtain ⟨F, inst, W, s, tag, small, four⟩ := selectedBadBlocks_aux_min fr
  have near := center W (selectedBadBlocks_aux_minor sim tag) four
  rw [dreg_eq] at near
  obtain ⟨Y, reg, cost, sums, loss⟩ :=
    Mark.repair W s Finset.univ a near (fun i _ ↦ small.sums i) small.links
  obtain ⟨L, sub, size, links⟩ := selectedBadBlocks_aux_thin small.separate sums loss
    (l := ℓ) (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_assoc]; exact many)
  have fr' := GraphReduction.frame (show 6 ≤ L.card by rw [size]; omega)
    (fun i hi j hj ↦ small.separate i (sub hi) j (sub hj))
    (fun i _ ↦ small.inj i) (fun i hi ↦ sums i (sub hi)) links
  have ex : Exhibits Y s L n := GraphReduction.restore_labels
    (selectedBadBlocks_aux_exhibit threshold reg fr' (by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, size]; omega))
  obtain ⟨τ, g, Q, b, distinct, _, inj, off, eq⟩ := ex
  obtain ⟨u, H, mono, avoid, keep, pin⟩ := tag.lift Q
  let f := fun i j ↦ u (g i j)
  have label : labels (t ∘ τ) f = u ∘ labels (s ∘ τ) g := by
    funext z
    rcases z with ⟨i, j | j⟩
    · exact (keep _ _).symm
    rfl
  refine ⟨τ, f, H, b, distinct, ?_, ?_, ?_⟩
  · rw [label]; exact mono.comp inj
  · rw [label]; exact fun z ↦ avoid _ (off z)
  rw [← eq, panel, label, ← Replication.copies_comp, ← pin]
  exact (Binary.distance_map_le (Block.center W Q) (Block.center Y Q)
    (Replication.read (ZMod 2) (labels (s ∘ τ) g))).trans
      ((Binary.distance_inf_le W Y (LinearMap.ker (Binary.restrictCoords (ZMod 2) Q))).trans cost)

/-- A representative can lie outside the block. Factor its evaluation through the
block projection before subtracting the private word. -/
private theorem selectedBadBlocks_aux_adapt [Fintype C] {V : BinarySpace E}
    {p : E → C} {J : Set E} (hp : Block.Pivots V p J) (c : C) (e : Fin 3 → E)
    (tri : Binary.Triangle (cleared V J) e)
    (dirs : Set.range (fun j ↦ column (cleared V J) (e j)) =
      {φ | φ ∈ columnSpan (cleared V J) (block p c) ∧ φ ≠ 0}) :
    ∃ g, Mark.Adapts V (block p c) J e g := by
  let D := block p c
  let U := cleared V J
  have priv : Block.Private V D J := hp c
  have whole : Block.Whole p D := fun _ _ eq hi ↦ eq.symm.trans hi
  have pick (j) : ∃ h : Dual (ZMod 2) (D → ZMod 2),
      ∀ x ∈ U, h (Binary.restrictCoords (ZMod 2) D x) = x (e j) := by
    have mem : column U (e j) ∈ columnSpan U D := (show column U (e j) ∈
      {φ | φ ∈ columnSpan U D ∧ φ ≠ 0} from dirs ▸ Set.mem_range_self j).1
    obtain ⟨h, eq⟩ := mem
    exact ⟨h, fun x hx ↦ DFunLike.congr_fun eq ⟨x, hx⟩⟩
  choose h hh using pick
  obtain ⟨f, spec⟩ := Mark.Adaptation.completion priv
  let r := Binary.restrictCoords (ZMod 2) D
  let g : Shared.Wing.Ports E := fun j ↦ (h j).comp (r.comp (LinearMap.id - f))
  have eval (x) (j) : g j x = h j (r (x - f x)) := rfl
  have agree (x) (hx : x ∈ U) (j) : g j x = x (e j) := by
    have zero : f x = 0 := by
      refine (priv x).unique (spec x) ⟨V.zero_mem, by simp, fun i hi ↦ ?_⟩
      exact ((Shared.Wing.mem_center_iff.mp hx).2 i hi.2).symm
    rw [eval, zero, sub_zero]
    exact hh j x hx
  have clear (x) (hx : x ∈ V) : ∃ y ∈ U, r (x - f x) = r y := by
    have mem : r (x - f x) ∈ Binary.project (Block.center V J) D := by
      rw [hp.project_center whole]
      exact ⟨Binary.mem_project.mpr ⟨_, V.sub_mem hx (spec x).1, rfl⟩, LinearMap.mem_ker.mpr
        (funext fun i ↦ sub_eq_zero.mpr ((spec x).2.2 _ i.property).symm)⟩
    obtain ⟨y, hy, eq⟩ := Binary.mem_project.mp mem
    exact ⟨y, hy, eq.symm⟩
  have lift (x) (hx : x ∈ V) : ∃ y ∈ U, ∀ j, g j x = y (e j) := by
    obtain ⟨y, hy, eq⟩ := clear x hx
    exact ⟨y, hy, fun j ↦ (eval x j).trans ((congrArg (h j) eq).trans (hh j y hy))⟩
  refine ⟨g, ⟨?_, Mark.Adaptation.triangle tri lift agree⟩, ?_, agree⟩
  · intro x hx
    constructor
    · intro zero
      obtain ⟨y, hy, eq⟩ := clear x hx
      have vanish (i : D) : y i = 0 := by
        by_cases hz : column U i = 0
        · exact DFunLike.congr_fun hz ⟨y, hy⟩
        have mem : column U i ∈ columnSpan U D := ⟨LinearMap.proj i, rfl⟩
        obtain ⟨j, hj⟩ := dirs.symm ▸ (show column U i ∈
          {φ | φ ∈ columnSpan U D ∧ φ ≠ 0} from ⟨mem, hz⟩)
        exact (DFunLike.congr_fun hj.symm ⟨y, hy⟩).trans ((hh j y hy).symm.trans
          ((congrArg (h j) eq.symm).trans (zero j)))
      refine Binary.mem_sectionSpace.mpr ⟨f x, (spec x).1, ?_, ?_⟩
      · exact funext fun i ↦ show f x i = 0 from by_contra fun k ↦ i.property ((spec x).2.1 k)
      exact funext fun i ↦ (sub_eq_zero.mp ((congrFun eq i).trans (vanish i))).symm
    intro mem j
    obtain ⟨z, hz, pin, eq⟩ := Binary.mem_sectionSpace.mp mem
    have same : f x = z := by
      refine (priv x).unique (spec x) ⟨hz, ?_, fun i hi ↦ congrFun eq ⟨i, hi.1⟩⟩
      exact fun i ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨i, out⟩)
    rw [eval, same, map_sub, show r z = r x from eq, sub_self, map_zero]
  intro x y eq j
  have same : f x = f y := (priv y).unique
    ⟨(spec x).1, (spec x).2.1, fun i hi ↦ ((spec x).2.2 i hi).trans (eq i hi.1)⟩ (spec y)
  rw [eval, eval, same, map_sub r, map_sub r, show r x = r y from funext fun i ↦ eq i i.property]

open Mark in
private theorem selectedBadBlocks_aux_restore [Fintype E] [Fintype C] {V : BinarySpace E}
    {p : E → C} {J R : Set E} {M : Finset C} {t : ↥M → Fin 3 → R} {n a : ℕ}
    (sel : Selection V p J M) (sim : Simplification (cleared V J) R)
    (tri : ∀ i, Binary.Triangle (cleared V J) (Subtype.val ∘ t i))
    (dirs : ∀ i, Set.range (fun j ↦ column (cleared V J) (t i j).val) =
      {φ | φ ∈ columnSpan (cleared V J) (block p i.val) ∧ φ ≠ 0})
    (τ : Fin n → ↥M) (f : Fin n → Fin 3 → R) (H : Set R) (b : Fin n → Bool)
    (distinct : Injective τ) (inj : Injective (labels (t ∘ τ) f))
    (off : ∀ z, labels (t ∘ τ) f z ∉ H)
    (cost : Binary.distance (panel (proj (cleared V J) R) H (t ∘ τ) f) (shape b) ≤ 4 * a) :
    n ≤ layers V + 8 * a := by
  let c := fun i ↦ (τ i).val
  let D := fun i ↦ block p (c i)
  let e := fun i ↦ Subtype.val ∘ t (τ i)
  let u := fun i ↦ Subtype.val ∘ f i
  let P := Subtype.val '' H
  let U := cleared V J
  have retained (i) (x : R) (hx : x.val ∈ D i) : ∃ j, x = t (τ i) j := by
    obtain ⟨v, hv, nz⟩ := sim.live x x.property
    have mem : column U x ∈ columnSpan U (D i) := ⟨LinearMap.proj ⟨x, hx⟩, rfl⟩
    have hit : column U x ∈ Set.range (fun j ↦ column U (t (τ i) j).val) := by
      rw [dirs]
      exact ⟨mem, fun eq ↦ nz (DFunLike.congr_fun eq ⟨v, hv⟩)⟩
    obtain ⟨j, hj⟩ := hit
    exact ⟨j, Subtype.ext (sim.distinct x x.property _ (t (τ i) j).property
      (fun y hy ↦ DFunLike.congr_fun hj.symm ⟨y, hy⟩))⟩
  have apart (i) : Disjoint P (D i) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hi
    obtain ⟨j, rfl⟩ := retained i x hi
    exact off (i, .inl j) hx
  have layout : Mark.Layout D u := by
    have unique (i j) (s r) (eq : u i s = u j r) :
        ((i, Sum.inr s) : Panel n) = (j, Sum.inr r) := inj (Subtype.ext eq)
    have outside (i j) (s) : u i s ∉ D j := by
      intro h
      obtain ⟨r, hr⟩ := retained j (f i s) h
      have eq : ((i, Sum.inr s) : Panel n) = (j, Sum.inl r) := inj hr
      cases eq
    constructor
    · intro i s r eq
      exact Sum.inr.inj (congrArg Prod.snd (unique i i s r eq))
    · intro i
      apply Set.disjoint_left.mpr
      rintro _ hi ⟨s, rfl⟩
      exact outside i i s hi
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro x (hi | ⟨s, rfl⟩) (hj | ⟨r, hr⟩)
    · exact ne (distinct (Subtype.ext ((show p x = c i from hi).symm.trans hj)))
    · subst x
      exact outside j i r hi
    · exact outside i j s hj
    exact ne (congrArg Prod.fst (unique i j s r hr.symm))
  have hp : Block.Pivots V p J := sel.bases
  choose g hg using fun i ↦ selectedBadBlocks_aux_adapt hp (c i) (e i) (tri (τ i)) (dirs (τ i))
  let T := panel (Block.center V J) P e u
  let W := assembly V D u g T
  let Y := assembly V D u g (shape b)
  have bad (i) : Shared.Wing.BadWing V (D i) := by
    have bi := sel.bad (c i) (τ i).property
    exact ⟨(conn_eq _ _).symm.trans bi.1, fun h ↦ bi.2 (good_of_augments h)⟩
  have high : n ≤ Flag.nonregularity Y :=
    Mark.manyFlags V D u g b layout bad (fun i ↦ ⟨(hg i).1, (hg i).2.1⟩)
  have low : Flag.nonregularity W ≤ Flag.nonregularity V := by
    have orig := Mark.original V p J c e u g P hp layout hg apart
    change Flag.nonregularity (assembly V (fun i ↦ Block.fiber p (c i)) u g
      (panel (Block.center V J) P e u)) ≤ _
    rw [orig]
    exact Shared.Wing.chopFlags V _ _
  have same : T = panel (proj (cleared V J) R) H (t ∘ τ) f := by
    change panel (Block.center V J) (Subtype.val '' H) e u =
      panel (Binary.project (Block.center V J) R) H (t ∘ τ) f
    rw [panel, panel, Lifting.pins, Replication.copies_comp]
    congr 1
    funext z
    rcases z with ⟨i, j | j⟩ <;> rfl
  have close : Binary.distance W Y ≤ 4 * a :=
    (Mark.assemblyCost V D u g T (shape b)).trans (same.symm ▸ cost)
  obtain ⟨h₁,h₂,_⟩ := lipschitzBound Y W
  rw [abs_le,layers_eq,layers_eq] at h₁
  rw [dist_eq,Binary.distance_comm] at h₂
  rw [layers_eq]
  omega

/-- Lemma B.13 (Selected bad blocks). Assume κ(V) ≤ k, the bound a on
internally four-connected minors of the center, representatives of all order-two
directions and the whole-block cut condition. For any B.12 threshold for k + 8a + 1
parcels, every ℓ at least six and at least that threshold gives a strict bound. -/
theorem selectedBadBlocks (k a n₀ ℓ : ℕ) (threshold : ParcelThreshold (k + 8 * a + 1) n₀)
    (large : max 6 n₀ ≤ ℓ) [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J : Set E) (M : Finset C) (hk : layers V ≤ k) (center : InternalBound (sect V Jᶜ) a)
    (sel : Selection V p J M) : M.card < 2 * (8 * a + 1) * (ℓ + 8 * a) := by
  by_contra! big
  have many : 6 ≤ M.card := by
    have h := Nat.le_mul_of_pos_left (ℓ + 8 * a) (show 0 < 2 * (8 * a + 1) by omega)
    omega
  obtain ⟨R, hr⟩ := (Block.simplify_eq V J).1
  have sim : Simplification (cleared V J) R := ⟨hr.live, hr.distinct, hr.cover⟩
  obtain ⟨t, dis, projected, dirs, cuts⟩ := selectedTriangles V p J R M sel sim many
  have tri (i) := (selectedTriangles_aux_proj (cleared V J) R (t i)).mp (projected i)
  have card : Nat.card ↥M = M.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have law (i) : Mark.SumLaw (proj (cleared V J) R) (t i) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (tri i).relation hx
  have fr := sixElementParcels_aux_frame (card.symm ▸ many) dis law cuts
  obtain ⟨τ, f, H, b, distinct, inj, off, cost⟩ :=
    selectedBadBlocks_aux_panel sim center threshold large fr (card.symm ▸ big)
  have := selectedBadBlocks_aux_restore sel sim tri dirs τ f H b distinct inj off cost
  omega

end
end GroupOptimization.DeltaModularIP.Reduction
end
