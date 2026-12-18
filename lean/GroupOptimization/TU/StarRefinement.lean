import GroupOptimization.Statements.StarRefinement
import GroupOptimization.Algorithms.GraphFlows
import GroupOptimization.Matroid.Sums

namespace GroupOptimization.StarRefinement

open Set
open scoped BigOperators

variable {v e : ℕ}

open scoped Classical in
private noncomputable def crosses (G : Graph v e) (S : Set (Fin v)) (i : Fin e) : ℕ :=
  if i ∈ cut G S then 1 else 0

private theorem cut_count (G : Graph v e) (S : Set (Fin v)) :
    (cut G S).ncard = ∑ i, crosses G S i := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp only [crosses, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp

/-- Count both sides of each uncrossing inequality one edge ID at a time. -/
private theorem four_regions (G : Graph v e) (A B : Set (Fin v)) :
    (cut G (A ∩ B)).ncard + (cut G (A \ B)).ncard +
        (cut G (B \ A)).ncard + (cut G (A ∪ B)ᶜ).ncard ≤
      2 * ((cut G A).ncard + (cut G B).ncard) := by
  classical
  simp only [cut_count, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : G.tail i ∈ A <;> by_cases hb : G.tail i ∈ B <;>
    by_cases hc : G.head i ∈ A <;> by_cases hd : G.head i ∈ B <;>
    simp [crosses, cut, ha, hb, hc, hd]

/-- On dividing a shore in two, each internal edge between its pieces counts twice. -/
private theorem partition_cut (G : Graph v e) (A B : Set (Fin v)) :
    ∃ k, (cut G (A ∩ B)).ncard + (cut G (A \ B)).ncard = (cut G A).ncard + 2 * k := by
  classical
  let inside (i : Fin e) := if G.tail i ∈ A ∧ G.head i ∈ A then crosses G B i else 0
  refine ⟨∑ i, inside i, ?_⟩
  simp only [cut_count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : G.tail i ∈ A <;> by_cases hb : G.tail i ∈ B <;>
    by_cases hc : G.head i ∈ A <;> by_cases hd : G.head i ∈ B <;>
    simp [inside, crosses, cut, ha, hb, hc, hd]

theorem noncrossing : Noncrossing := by
  classical
  intro v e G hconn A B hA hB
  by_contra! h
  obtain ⟨hab, ha, hb, hout⟩ := h
  obtain ⟨u, hu⟩ := hab
  obtain ⟨w, hw⟩ := hout
  have h₁ := hconn (A ∩ B) ⟨u, hu⟩ ⟨w, fun h ↦ hw (Or.inl h.1)⟩
  have h₂ := hconn (A \ B) ha ⟨u, fun h ↦ h.2 hu.2⟩
  have h₃ := hconn (B \ A) hb ⟨u, fun h ↦ h.2 hu.1⟩
  have h₄ := hconn (A ∪ B)ᶜ ⟨w, hw⟩ ⟨u, fun h ↦ h (Or.inl hu.1)⟩
  have hsum := four_regions G A B
  obtain ⟨k, hk⟩ := partition_cut G A B
  omega

/-! ### Locality of signed gluing -/

theorem Bag.allows_congr {R : Type} [CommRing R] (b : Bag) {x y : ℕ → R}
    (h : EqOn x y b.labels) : b.allows x ↔ b.allows y := by
  have he : (fun i ↦ signed (b.neg i) (x (b.label i))) =
      (fun i ↦ signed (b.neg i) (y (b.label i))) := by
    funext i
    rw [h (show b.label i ∈ b.labels from ⟨i, rfl⟩)]
  unfold Bag.allows
  dsimp only
  simp only [fun i ↦ congrFun he i]

private theorem key_owner {ls : List Link} {l k : Link} {a : ℕ}
    (hn : (ls.flatMap Link.keys).Nodup) (hl : l ∈ ls) (hk : k ∈ ls)
    (hal : a ∈ l.keys) (hak : a ∈ k.keys) : l = k := by
  induction ls with
  | nil => simp at hl
  | cons t ts ih =>
    obtain ⟨_, htail, hd⟩ := List.nodup_append'.mp hn
    rcases List.mem_cons.mp hl with h₁ | h₁ <;> rcases List.mem_cons.mp hk with h₂ | h₂
    · exact h₁.trans h₂.symm
    · subst l
      exact (hd hal (List.mem_flatMap.mpr ⟨_, h₂, hak⟩)).elim
    · subst k
      exact (hd hak (List.mem_flatMap.mpr ⟨_, h₁, hal⟩)).elim
    · exact ih htail h₁ h₂

private def InternalEnds (bs : List Bag) (ls : List Link) : Prop :=
  ∀ l ∈ ls, l.left ∈ bs.map Bag.id ∧ l.right ∈ bs.map Bag.id

private theorem label_at_end {n : ℕ} {T : SumTree} (ht : T.labelling n) {a : ℕ}
    {b : Bag} (hb : b ∈ T.bags) {l : Link} (hl : l ∈ T.links) (ha : a ∈ l.keys)
    (hab : a ∈ b.labels) : l.incident b.id := by
  obtain ⟨k, hk, hi, hak⟩ := (ht.2.2.2.2 b hb a (ht.2.2.2.1 l hl a ha)).mp hab
  rwa [key_owner ht.2.2.1 hk hl hak ha] at hi

/-- A kept bag and an internal link of the replacement share no label. -/
private theorem internal_separate {n : ℕ} {T : SumTree} (ht : T.topology)
    (hlab : T.labelling n) {bs kept : List Bag} (hp : T.bags.Perm (bs ++ kept))
    {ls : List Link} (hl : ∀ l ∈ ls, l ∈ T.links) (hi : InternalEnds bs ls)
    {b : Bag} (hb : b ∈ kept) {a : ℕ} (ha : a ∈ b.labels) : a ∉ linkLabels ls := by
  rintro ⟨l, hls, hak⟩
  have hbT := hp.mem_iff.mpr (List.mem_append_right _ hb)
  have hin := label_at_end hlab hbT (hl l hls) hak ha
  have hn := ((hp.map Bag.id).nodup_iff.mp ht.2.1)
  rw [List.map_append] at hn
  have hbk : b.id ∈ kept.map Bag.id := List.mem_map_of_mem hb
  apply (List.nodup_append'.mp hn).2.2 _ hbk
  rcases hin with h | h <;> rw [h]
  · exact (hi l hls).1
  · exact (hi l hls).2

private theorem glue_after_trace {R : Type} [CommRing R] {n : ℕ} {T U : SumTree}
    {old new kept : List Bag} {added : List Link}
    (ht : T.bags.Perm (old ++ kept)) (hu : U.bags.Perm (new ++ kept))
    (htop : U.topology) (hlab : U.labelling n)
    (hl : ∀ l ∈ added, l ∈ U.links) (hi : InternalEnds new added)
    (B : Set ℕ) (hB : B = patchLabels new \ linkLabels added)
    (htrace : ∀ x : ℕ → R, patchTrace old B x → patchTrace new B x)
    {z : Fin n → R} : T.glued z → U.glued z := by
  classical
  rintro ⟨x, hx, hbx⟩
  obtain ⟨y, hy, hby⟩ := htrace x ⟨x, (fun _ _ ↦ rfl), fun b hb ↦
    hbx b (ht.mem_iff.mpr (List.mem_append_left _ hb))⟩
  let out (a : ℕ) := if a ∈ linkLabels added then y a else x a
  refine ⟨out, ?_, ?_⟩
  · intro j
    have hj : j.val ∉ linkLabels added := by
      rintro ⟨l, hls, hk⟩
      exact j.isLt.not_ge (hlab.2.2.2.1 l (hl l hls) _ hk)
    simpa [out, hj] using hx j
  · intro b hb
    rcases List.mem_append.mp (hu.mem_iff.mp hb) with hn | hk
    · apply (b.allows_congr (x := y) (y := out) ?_).mp (hby b hn)
      intro a ha
      by_cases h : a ∈ linkLabels added
      · simp [out, h]
      · have haB : a ∈ B := hB ▸ ⟨⟨b, hn, ha⟩, h⟩
        simpa [out, h] using hy haB
    · apply (b.allows_congr (x := x) (y := out) ?_).mp
        (hbx b (ht.mem_iff.mpr (List.mem_append_right _ hk)))
      intro a ha
      simp [out, internal_separate htop hlab hu hl hi hk ha]

private theorem patch_glued {R : Type} [CommRing R] {n : ℕ} {T U : SumTree}
    {old new : List Bag} {removed added : List Link} (hp : Patch n T U old new removed added)
    (ht : T.topology) (hlab : T.labelling n) (hi : InternalEnds old removed)
    (hj : InternalEnds new added) (z : Fin n → R)
    (htrace : ∀ x : ℕ → R, let B := patchLabels old \ linkLabels removed
      patchTrace old B x ↔ patchTrace new B x) : T.glued z ↔ U.glued z := by
  obtain ⟨hu, hlu, ⟨kept, hbk, hck⟩, ⟨ls, ks, hls, hks, _⟩, hB, _⟩ := hp
  exact ⟨glue_after_trace hbk hck hu hlu (fun l hl ↦ hks.mem_iff.mpr (by simp [hl]))
      hj _ hB (fun x ↦ (htrace x).mp),
    glue_after_trace hck hbk ht hlab (fun l hl ↦ hls.mem_iff.mpr (by simp [hl]))
      hi _ rfl (fun x ↦ (htrace x).mpr)⟩

private theorem patch_both {n : ℕ} {T U : SumTree}
    {old new : List Bag} {removed added : List Link} (hp : Patch n T U old new removed added)
    (ht : T.topology) (hlab : T.labelling n) (hi : InternalEnds old removed)
    (hj : InternalEnds new added) :
    (∀ z : Fin n → ℤ, T.glued z ↔ U.glued z) ∧
    (∀ z : Fin n → ZMod 2, T.glued z ↔ U.glued z) :=
  ⟨fun z ↦ patch_glued hp ht hlab hi hj z hp.2.2.2.2.2.1,
   fun z ↦ patch_glued hp ht hlab hi hj z hp.2.2.2.2.2.2⟩

private theorem internal_nil (bs : List Bag) : InternalEnds bs [] := by
  simp [InternalEnds]

private theorem arm_ends {b m : Bag} {K : Core b} {A : Set (Fin K.verts)} {a : Arm}
    (ha : a.caps K A m) : sameEnds a.link.left a.link.right a.bag.id m.id := ha.2.1

private theorem internal_arms (m : Bag) (arms : List Arm)
    (ha : ∀ a ∈ arms, sameEnds a.link.left a.link.right a.bag.id m.id) :
    InternalEnds (m :: arms.map Arm.bag) (arms.map Arm.link) := by
  intro l hl
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hl
  have hm : m.id ∈ (m :: arms.map Arm.bag).map Bag.id := by simp
  have hb : a.bag.id ∈ (m :: arms.map Arm.bag).map Bag.id :=
    List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem ha'))
  rcases ha a ha' with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
  · exact ⟨hb, hm⟩
  · exact ⟨hm, hb⟩

private def Preserves (n : ℕ) (T U : SumTree) : Prop :=
  U.topology ∧ U.labelling n ∧ (∀ z : Fin n → ℤ, T.glued z ↔ U.glued z) ∧
    (∀ z : Fin n → ZMod 2, T.glued z ↔ U.glued z)

private theorem patch_preserves {n : ℕ} {T U : SumTree}
    {old new : List Bag} {removed added : List Link} (hp : Patch n T U old new removed added)
    (ht : T.topology) (hlab : T.labelling n) (hi : InternalEnds old removed)
    (hj : InternalEnds new added) : Preserves n T U :=
  ⟨hp.1, hp.2.1, patch_both hp ht hlab hi hj⟩

private theorem display_preserves {n : ℕ} {T U : SumTree} (h : Redisplay n T U)
    (ht : T.topology) (hlab : T.labelling n) : Preserves n T U := by
  obtain ⟨b, c, _, _, hp⟩ := h
  exact patch_preserves hp ht hlab (internal_nil _) (internal_nil _)

private theorem split_preserves {n : ℕ} {T U : SumTree} (h : Split n T U)
    (ht : T.topology) (hlab : T.labelling n) : Preserves n T U := by
  obtain ⟨b, m, arms, K, A, _, _, _, hcase, _, hp⟩ := h
  apply patch_preserves hp ht hlab (internal_nil _) (internal_arms m arms ?_)
  rcases hcase with ⟨_, _, a, d, rfl, ha, hd⟩ | ⟨_, _, d, rfl, hd⟩
  · simpa using And.intro (arm_ends ha) (arm_ends hd)
  · simpa using arm_ends hd

private theorem absorb_preserves {n : ℕ} {O T U : SumTree} (h : Absorb n O T U)
    (ht : T.topology) (hlab : T.labelling n) : Preserves n T U := by
  obtain ⟨b, m, c, l, _, _, hends, _, _, hp⟩ := h
  apply patch_preserves hp ht hlab ?_ (internal_nil _)
  rcases hends with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [InternalEnds, hl, hr]

/-- All recorded operations preserve the projected lattice and the binary cycle supports,
including at checkpoints where a cap has only six occurrences. -/
theorem History.gluing {n k j : ℕ} {T U : SumTree} {seen : ℕ → SumTree → Prop}
    (h : History n T seen U k j) (ht : T.topology) (hl : T.labelling n) :
    U.topology ∧ U.labelling n ∧ (∀ z : Fin n → ℤ, T.glued z ↔ U.glued z) ∧
      (∀ z : Fin n → ZMod 2, T.glued z ↔ U.glued z) := by
  have step {V W : SumTree} (h₁ : Preserves n T V) (h₂ : Preserves n V W) :
      Preserves n T W :=
    ⟨h₂.1, h₂.2.1, fun z ↦ (h₁.2.2.1 z).trans (h₂.2.2.1 z),
      fun z ↦ (h₁.2.2.2 z).trans (h₂.2.2.2 z)⟩
  induction h with
  | start => exact ⟨ht, hl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | display _ hp _ _ ih => exact step ih (display_preserves hp ih.1 ih.2.1)
  | split _ hp _ _ ih => exact step ih (split_preserves hp ih.1 ih.2.1)
  | absorb _ hp _ _ ih => exact step ih (absorb_preserves hp ih.1 ih.2.1)

/-! ### The labelled cut matroid and its tensions -/

open Matrix Module

/-- Components on the full vertex set when only edges in `S` are used. -/
private abbrev Components (G : Graph v e) (S : Set (Fin e)) :=
  Quot (fun u w ↦ ∃ i ∈ S, G.tail i = u ∧ G.head i = w)

private abbrev component (G : Graph v e) (S : Set (Fin e)) (u : Fin v) :
    Components G S := Quot.mk _ u

private theorem component_edge (G : Graph v e) {S : Set (Fin e)} {i : Fin e} (hi : i ∈ S) :
    component G S (G.tail i) = component G S (G.head i) := Quot.sound ⟨_, hi, rfl, rfl⟩

private def onComponents (G : Graph v e) {S : Set (Fin e)} {α : Type} (f : Fin v → α)
    (h : ∀ i ∈ S, f (G.tail i) = f (G.head i)) : Components G S → α :=
  Quot.lift f (by rintro _ _ ⟨i, hi, rfl, rfl⟩; exact h i hi)

private abbrev ratInc (G : Graph v e) := G.incidence.map (fun z ↦ (z : ℚ))

private abbrev shoreMatrix (G : Graph v e) (S : Set (Fin e)) :=
  (ratInc G).submatrix id ((↑) : S → Fin e)

private theorem gradient_apply (G : Graph v e) (S : Set (Fin e)) (p : Fin v → ℚ) (i : S) :
    (shoreMatrix G S).vecMulLinear p i = p (G.head i) - p (G.tail i) := by
  classical
  simp [vecMul, dotProduct, submatrix_apply, ratInc, Polyhedra.Digraph.incidence,
    Int.cast_ite, mul_sub, mul_ite, Finset.sum_sub_distrib]

/-- The kernel of the gradient on a set of edges consists of the componentwise
constant potentials. -/
private def componentPotentials (G : Graph v e) (S : Set (Fin e)) :
    (Components G S → ℚ) ≃ₗ[ℚ] LinearMap.ker (shoreMatrix G S).vecMulLinear where
  toFun p := ⟨p ∘ component G S, funext fun i ↦ by
    rw [gradient_apply]; simp [component_edge G i.property]⟩
  invFun p := onComponents G p.val fun i hi ↦ by
    have h := congrFun p.property (⟨i, hi⟩ : S)
    rwa [gradient_apply, Pi.zero_apply, sub_eq_zero, eq_comm] at h
  left_inv _ := funext fun q ↦ Quot.inductionOn q (fun _ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem graphic_rank_components (G : Graph v e) {M : Matroid (Fin e)}
    (hr : BinaryMatroids.Represents (ratInc G) M) {S : Set (Fin e)} (hS : S ⊆ M.E) :
    BinaryMatroids.rank M S + Nat.card (Components G S) = v := by
  classical
  let := Fintype.ofFinite (Components G S)
  have h := (shoreMatrix G S).vecMulLinear.finrank_range_add_finrank_ker
  rw [← (componentPotentials G S).finrank_eq, ← Matrix.mulVecLin_transpose, ← Matrix.rank,
    Matrix.rank_transpose] at h
  rw [BinaryMatroids.rank_columns hr hS]
  have him : range (shoreMatrix G S).col = (ratInc G).col '' S := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.property, hi⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  rw [Matrix.rank_eq_finrank_span_cols, him] at h
  simpa [Nat.card_eq_fintype_card] using h

private theorem connected_iff_one (G : Graph v e) (u : Fin v) (S : Set (Fin e)) :
    (∀ a b, G.joined S a b) ↔ Nat.card (Components G S) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    exact ⟨⟨fun a b ↦ Quot.inductionOn a (fun i ↦ Quot.inductionOn b (fun j ↦ Quot.eqvGen_sound (h i j)))⟩,
      ⟨component G S u⟩⟩
  · rintro ⟨hs, _⟩ a b
    exact Quot.eqvGen_exact (hs.elim (component G S a) (component G S b))

/-- A set of cographic elements is independent precisely when its deletion
leaves the displaying graph connected. -/
theorem cographic_indep {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hg : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (S : Set (Fin e)) : M.Indep S ↔ ∀ a b, G.joined Sᶜ a b := by
  have h₁ := graphic_rank_components G hr (S := univ) (by simp [hg])
  have h₂ := graphic_rank_components G hr (S := Sᶜ) (by simp [hg])
  have hd := BinaryMatroids.rank_dual M.dual (X := S) (by simp [hg])
  rw [Matroid.dual_dual, Matroid.dual_ground, hg, ← Set.compl_eq_univ_sdiff] at hd
  rw [(connected_iff_one G u univ).mp hc] at h₁
  rw [BinaryMatroids.indep_iff_rank, connected_iff_one G u]
  omega

private theorem joined_same_side {G : Graph v e} {S C : Set (Fin e)} {A : Set (Fin v)}
    (h : cut G A ⊆ C) (hS : Disjoint S C) {a b} (hab : G.joined S a b) :
    a ∈ A ↔ b ∈ A := by
  classical
  induction hab with
  | rel a b hr =>
    obtain ⟨i, hi, rfl, rfl⟩ := hr
    by_contra hne
    exact Set.disjoint_left.mp hS hi (h (show i ∈ cut G A from hne))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- The obstruction to cographic independence is a whole nonempty edge cut. -/
theorem cographic_dep_iff_cut {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hg : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (S : Set (Fin e)) : M.Dep S ↔ ∃ A, (cut G A).Nonempty ∧ cut G A ⊆ S := by
  classical
  rw [← Matroid.not_indep_iff (show S ⊆ M.E by simp [hg]), cographic_indep u hc hg hr]
  constructor
  · intro h
    push Not at h
    obtain ⟨a, b, hab⟩ := h
    let A := {w | G.joined Sᶜ a w}
    have ha : a ∈ A := .refl _
    have hb : b ∉ A := hab
    have hsub : cut G A ⊆ S := by
      intro i hi
      by_contra hS
      have he : G.joined Sᶜ (G.tail i) (G.head i) := .rel _ _ ⟨i, hS, rfl, rfl⟩
      exact hi ⟨fun ht ↦ .trans _ _ _ ht he, fun hh ↦ .trans _ _ _ hh (.symm _ _ he)⟩
    refine ⟨A, ?_, hsub⟩
    by_contra! hempty
    have hn : cut G A ⊆ ∅ := by simp [hempty]
    exact hb ((joined_same_side hn (Set.disjoint_empty _) (hc a b)).mp ha)
  · rintro ⟨A, ⟨i, hi⟩, hS⟩ h
    exact hi (joined_same_side hS disjoint_compl_left (h (G.tail i) (G.head i)))

theorem cographic_circuit_cut {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hg : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    {S : Set (Fin e)} (hS : M.IsCircuit S) : ∃ A, cut G A = S := by
  obtain ⟨A, hne, hsub⟩ := (cographic_dep_iff_cut u hc hg hr S).mp hS.dep
  exact ⟨A, hS.eq_of_dep_subset ((cographic_dep_iff_cut u hc hg hr _).mpr
    ⟨A, hne, Subset.rfl⟩) hsub⟩

private theorem parallel_closure {M : Matroid (Fin e)} {i j : Fin e} (hi : M.IsNonloop i) :
    (i = j ∨ M.IsCircuit {i, j}) ↔ M.closure {i} = M.closure {j} := by
  by_cases h : i = j
  · simp [h]
  · simpa [h] using (hi.closure_eq_closure_iff_isCircuit_of_ne h).symm

/-- Representatives are fixed points of the class map, and two nonloops have
the same class exactly when their singleton closures coincide. -/
private theorem good_classes {M : Matroid (Fin e)} (hE : M.E = univ)
    (hg : GoodSimplification M) :
    ∃ (S : Set (Fin e)) (c : Fin e → Option S),
      4 ≤ S.ncard ∧ BinaryMatroids.KConnected 3 (M.restrict S) ∧
      (∀ i, c i = none ↔ M.IsLoop i) ∧ (∀ j : S, c j = some j) ∧
      ∀ i j, c i ≠ none → (c i = c j ↔ i = j ∨ M.IsCircuit {i, j}) := by
  classical
  obtain ⟨S, _, hsize, hconn, hn, hu⟩ := hg
  have hu' (i) (hi : ¬ M.IsLoop i) : ∃! j : S, i = j.val ∨ M.IsCircuit {i, j.val} := by
    obtain ⟨j, ⟨hj, hcr⟩, huniq⟩ := hu i (hE ▸ mem_univ _) hi
    exact ⟨⟨j, hj⟩, hcr, fun k hk ↦ Subtype.ext (huniq k ⟨k.property, hk⟩)⟩
  let c (i : Fin e) : Option S := if h : M.IsLoop i then none else some (hu' i h).choose
  have hnone (i) : c i = none ↔ M.IsLoop i := by by_cases h : M.IsLoop i <;> simp [c,h]
  have hrep (j : S) : c j = some j := by
    have hj := hn j j.property
    simp only [c, dite_eq_right hj, Option.some.injEq]
    exact (ExistsUnique.unique (hu' j hj) (hu' j hj).choose_spec.1 (Or.inl rfl))
  have hnl (i) (hi : ¬ M.IsLoop i) : M.IsNonloop i :=
    Matroid.isNonloop_iff_mem_compl_loops.mpr ⟨hE ▸ mem_univ _, hi⟩
  refine ⟨S, c, hsize, hconn, hnone, hrep, ?_⟩
  intro i j hi
  have hi' := mt (hnone i).mpr hi
  rw [parallel_closure (hnl i hi')]
  constructor
  · intro h
    have hj' : ¬ M.IsLoop j := fun hj ↦ hi (h.trans ((hnone j).mpr hj))
    have hsame : (hu' i hi').choose = (hu' j hj').choose := by simpa [c, hi', hj'] using h
    have h₁ := (parallel_closure (hnl i hi')).mp (hu' i hi').choose_spec.1
    have h₂ := (parallel_closure (hnl j hj')).mp (hu' j hj').choose_spec.1
    rw [hsame] at h₁
    exact h₁.trans h₂.symm
  · intro h
    have hj' := ((hnl i hi').isNonloop_of_mem_closure
      (h ▸ (M.mem_closure_self i (hE ▸ mem_univ _)))).not_isLoop
    have hcj := (parallel_closure (hnl j hj')).mp (hu' j hj').choose_spec.1
    have he := (hu' i hi').unique (hu' i hi').choose_spec.1
      ((parallel_closure (hnl i hi')).mpr (h.trans hcj))
    simpa only [c, dite_eq_right hi', dite_eq_right hj', Option.some.injEq] using he

private abbrev gradient {R : Type} [Sub R] (G : Graph v e) (p : Fin v → R) (i : Fin e) :=
  p (G.head i) - p (G.tail i)

/-- Normalize the indicator potential of a shore so the gradient on a
specified crossing edge is +1. -/
private theorem unit_tension {G : Graph v e} {A : Set (Fin v)} {i : Fin e}
    (hi : i ∈ cut G A) : ∃ p : Fin v → ℤ, gradient G p i = 1 ∧
    (∀ k ∉ cut G A, gradient G p k = 0) ∧
    ∀ k ∈ cut G A, gradient G p k = 1 ∨ gradient G p k = -1 := by
  classical
  let p (w : Fin v) : ℤ := if (w ∈ A ↔ G.head i ∈ A) then 1 else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · have hh : ¬ (G.tail i ∈ A ↔ G.head i ∈ A) := hi
    simp [gradient, p, hh]
  · intro k hk
    have hh : G.tail k ∈ A ↔ G.head k ∈ A := Classical.not_not.mp hk
    simp [gradient, p, hh]
  · intro k hk
    change ¬ (_ ↔ _) at hk
    by_cases h₁ : G.tail k ∈ A <;> by_cases h₂ : G.head k ∈ A <;>
      by_cases h₃ : G.head i ∈ A <;> simp_all [p, gradient]

/-- One old coordinate can be moved to its representative by subtracting an
integer tension. A bridge can be eliminated without changing any other slot. -/
private theorem transfer_coordinate {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hg : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    {S : Set (Fin e)} (c : Fin e → Option S) (h₀ : ∀ i, c i = none ↔ M.IsLoop i)
    (hs : ∀ j : S, c j = some j)
    (hpar : ∀ i j, c i ≠ none → (c i = c j ↔ i = j ∨ M.IsCircuit {i, j})) (i : Fin e) :
    ∃ (rev : Bool) (p : Fin v → ℤ), ∀ k, gradient G p k =
      (if i = k then 1 else 0) -
      (if (c i).map Subtype.val = some k then signed rev 1 else 0) := by
  classical
  cases he : c i with
  | none =>
    obtain ⟨A, hA⟩ := cographic_circuit_cut u hc hg hr ((h₀ i).mp he).isCircuit
    obtain ⟨p, hi, hoff, _⟩ := unit_tension (i := i) (by simp [hA] : i ∈ cut G A)
    refine ⟨false, p, fun k ↦ ?_⟩
    by_cases h : i = k
    · subst k
      simp [hi]
    · have hzero := hoff k (by simpa [hA] using Ne.symm h)
      simp [h, hzero]
  | some j =>
    by_cases hij : i = j.val
    · exact ⟨false, 0, fun k ↦ by simp [gradient, hij, signed]⟩
    have hcir := ((hpar i j (by simp [he])).mp (he.trans (hs j).symm)).resolve_left hij
    obtain ⟨A, hA⟩ := cographic_circuit_cut u hc hg hr hcir
    obtain ⟨p, hi, hoff, hon⟩ := unit_tension (i := i) (by simp [hA] : i ∈ cut G A)
    let rev := decide (gradient G p j = 1)
    have hj : gradient G p j = -signed rev 1 := by
      rcases hon j (by simp [hA]) with h | h <;> simp [rev, h, signed]
    refine ⟨rev, p, fun k ↦ ?_⟩
    by_cases h : i = k
    · subst k
      simp [hi, Ne.symm hij]
    · by_cases h' : j.val = k
      · subst k
        simpa [he, hij] using hj
      · have hz := hoff k (by simp [hA, Ne.symm h, Ne.symm h'])
        simp [hz, h, h']

/-- Dense numbering by increasing explicit keys. Its forward map counts the
strictly smaller keys, so no choice of a finite enumeration affects the ID. -/
private noncomputable def dense {α : Type} [Finite α] (key : α → ℕ) (inj : Function.Injective key) :
    α ≃ Fin (Nat.card α) := by
  classical
  letI := Fintype.ofFinite α
  let below (x : α) : Set α := {a | key a < key x}
  have proper (x : α) : below x ⊂ univ := by
    apply ssubset_of_subset_of_ne (subset_univ _)
    intro h; have : x ∈ below x := h ▸ mem_univ _
    exact (lt_irrefl (key x) this)
  let f (x : α) : Fin (Nat.card α) := ⟨(below x).ncard,by
    simpa using ncard_lt_ncard (proper x) (Set.toFinite _)⟩
  have mono {x y : α} (h : key x < key y) : f x < f y := by
    apply ncard_lt_ncard _ (Set.toFinite _)
    apply ssubset_of_subset_of_ne (fun a ha ↦ lt_trans ha h)
    intro he
    exact lt_irrefl (key x) (show x ∈ below x from he.symm ▸ (show x ∈ below y from h))
  have hi : Function.Injective f := by
    intro x y h
    rcases lt_trichotomy (key x) (key y) with lt | eq | gt
    · exact ((mono lt).ne h).elim
    · exact inj eq
    · exact ((mono gt).ne h.symm).elim
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp [Nat.card_eq_fintype_card]⟩)

private noncomputable def sortedIndex (S : Set (Fin e)) : S ≃ Fin (Nat.card S) :=
  dense (fun x : S ↦ x.val.val) (Fin.val_injective.comp Subtype.val_injective)

private noncomputable def firstOf (S : Set (Fin e)) (h : S.Nonempty) : Fin e := by
  classical exact S.toFinset.min' (by simpa using h)
private theorem first_mem (S : Set (Fin e)) (h : S.Nonempty) : firstOf S h ∈ S := by
  classical exact Set.mem_toFinset.mp (Finset.min'_mem S.toFinset _)
private theorem first_le (S : Set (Fin e)) (h : S.Nonempty) {i} (hi : i ∈ S) : firstOf S h ≤ i := by
  classical exact Finset.min'_le _ _ (Set.mem_toFinset.mpr hi)

private noncomputable def componentFirst (G : Graph v e) (S : Set (Fin e)) (q : Components G S) : Fin v :=
  firstOf {a | component G S a = q} (Quot.mk_surjective q)
private theorem componentFirst_spec (G : Graph v e) (S : Set (Fin e)) (q : Components G S) :
    component G S (componentFirst G S q) = q :=
  first_mem {a | component G S a = q} (Quot.mk_surjective q)

private noncomputable def componentNumber (G : Graph v e) (S : Set (Fin e)) :
    Components G S ≃ Fin (Nat.card (Components G S)) :=
  dense (fun q ↦ (componentFirst G S q).val)
    (Fin.val_injective.comp (Function.LeftInverse.injective (componentFirst_spec G S)))

/-- Contract all edges outside `S`, retaining the labels in `S` as edge IDs. -/
private noncomputable def quotientGraph (G : Graph v e) (S : Set (Fin e)) :
    Graph (Nat.card (Components G Sᶜ)) (Nat.card S) :=
  let q := (componentNumber G Sᶜ) ∘ component G Sᶜ
  let old (i : Fin (Nat.card S)) := ((sortedIndex S).symm i).val
  ⟨q ∘ G.tail ∘ old, q ∘ G.head ∘ old⟩

private theorem mul_sign (b : Bool) (x : ℤ) : x * signed b 1 = signed b x := by
  cases b <;> simp [signed]

private theorem signed_signed (b d : Bool) (x : ℤ) : signed b (signed d x) = signed (b ^^ d) x := by
  cases b <;> cases d <;> simp [signed]

private theorem class_sum_tension {G : Graph v e} {S : Set (Fin e)} (c : Fin e → Option S)
    (rev : Fin e → Bool) (p : Fin e → Fin v → ℤ)
    (hp : ∀ i k, gradient G (p i) k = (if i = k then 1 else 0) -
      (if (c i).map Subtype.val = some k then signed (rev i) 1 else 0))
    (y : Fin e → ℤ) :
    (∃ f : Fin v → ℤ, ∀ k, y k = gradient G f k) ↔
    ∃ g : Components G Sᶜ → ℤ, ∀ j : S,
      (∑ i, if c i = some j then signed (rev i) (y i) else 0) =
      g (component G Sᶜ (G.head j)) - g (component G Sᶜ (G.tail j)) := by
  classical
  let shift (w : Fin v) := ∑ i, y i * p i w
  let residual (k : Fin e) := ∑ i, if (c i).map Subtype.val = some k
    then signed (rev i) (y i) else 0
  have heq (k : Fin e) : gradient G shift k = y k - residual k := by
    calc
      gradient G shift k = ∑ i, y i * gradient G (p i) k := by
        simp only [shift, gradient, mul_sub, Finset.sum_sub_distrib]
      _ = _ := by
        simp [hp, mul_sub, mul_ite, Finset.sum_sub_distrib, mul_sign, residual]
  have hzero (k : Fin e) (hk : k ∉ S) : residual k = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases h : c i with
    | none => simp
    | some j =>
      have hne : j.val ≠ k := fun h ↦ hk (h ▸ j.property)
      simp [hne]
  have hval (j : S) : residual j = ∑ i, if c i = some j then signed (rev i) (y i) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : c i with
    | none => simp
    | some k => simp [Subtype.ext_iff]
  constructor
  · rintro ⟨f, hf⟩
    let clean (w : Fin v) := f w - shift w
    have hclean (i) : gradient G clean i = residual i := by
      have h₁ := hf i
      have h₂ := heq i
      dsimp only [gradient, clean] at h₁ h₂ ⊢
      omega
    have hdesc (i) (hi : i ∈ Sᶜ) : clean (G.tail i) = clean (G.head i) :=
      (sub_eq_zero.mp ((hclean i).trans (hzero i hi))).symm
    exact ⟨onComponents G clean hdesc, fun j ↦ (hval j).symm.trans (hclean j).symm⟩
  · rintro ⟨g, hg⟩
    let clean := g ∘ component G Sᶜ
    have hc (i) : gradient G clean i = residual i := by
      by_cases h : i ∈ S
      · exact (hg ⟨i, h⟩).symm.trans (hval ⟨i, h⟩).symm
      · simp [clean, gradient, ← component_edge G (show i ∈ Sᶜ from h), hzero i h]
    refine ⟨fun w ↦ shift w + clean w, fun i ↦ ?_⟩
    have ha := hc i
    have hb := heq i
    dsimp only [gradient] at ha hb ⊢
    omega

private noncomputable def contractedCore (b : Bag) (G : Graph v b.edges)
    (S : Set (Fin b.edges)) (c : Fin b.edges → Option S) (rev : Fin b.edges → Bool) : Core b :=
  ⟨_, _, quotientGraph G S, fun i ↦ (c i).map (sortedIndex S), fun i ↦ rev i ^^ b.neg i⟩

private theorem contractedCore_lattice {b : Bag} {G : Graph v b.edges} (hb : b.rep = .cographic v G)
    {S : Set (Fin b.edges)} (c : Fin b.edges → Option S) (rev : Fin b.edges → Bool)
    (p : Fin b.edges → Fin v → ℤ)
    (hp : ∀ i k, gradient G (p i) k = (if i = k then 1 else 0) -
      (if (c i).map Subtype.val = some k then signed (rev i) 1 else 0))
    (x : ℕ → ℤ) :
    let K := contractedCore b G S c rev
    b.allows x ↔ ∃ f : Fin K.verts → ℤ, ∀ j,
      (∑ i, if K.cls i = some j then signed (K.neg i) (x (b.label i)) else 0) =
      gradient K.graph f j := by
  classical
  let E := sortedIndex S
  let V := componentNumber G Sᶜ
  let y i := signed (b.neg i) (x (b.label i))
  have eq_sum (j : S) :
      (∑ i, if c i = some j then signed (rev i) (y i) else 0) =
      ∑ i, if (c i).map E = some (E j) then signed (rev i ^^ b.neg i) (x (b.label i)) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : c i with
    | none => simp
    | some k =>
      by_cases hkj : k = j
      · subst k
        simp [signed_signed, y]
      · have hne : E k ≠ E j := fun h ↦ hkj (E.injective h)
        simp only [Option.map_some, Option.some.injEq, ite_eq_right hkj, ite_eq_right hne]
  change b.allows x ↔ _
  have hb' : b.allows x ↔ ∃ f : Fin v → ℤ, ∀ i, y i = gradient G f i := by
    simp only [Bag.allows, hb, y, gradient]
  rw [hb', class_sum_tension c rev p hp y]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ V.symm, fun j ↦ ?_⟩
    obtain ⟨k, rfl⟩ := E.surjective j
    refine (eq_sum k).symm.trans ?_
    change _ = g (V.symm (V (component G Sᶜ (G.head (E.symm (E k)).val)))) -
      g (V.symm (V (component G Sᶜ (G.tail (E.symm (E k)).val))))
    rw [E.symm_apply_apply, V.symm_apply_apply, V.symm_apply_apply]
    exact hg k
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ V, fun k ↦ (eq_sum k).trans ?_⟩
    have h := hg (E k)
    change _ = g (V (component G Sᶜ (G.head (E.symm (E k)).val))) -
      g (V (component G Sᶜ (G.tail (E.symm (E k)).val))) at h
    rw [E.symm_apply_apply] at h
    exact h

private noncomputable def keptEdge (S : Set (Fin e)) : Fin (Nat.card S) ↪ Fin e :=
  (sortedIndex S).symm.toEmbedding.trans (Function.Embedding.subtype _)

private noncomputable def quotientVertex (G : Graph v e) (S : Set (Fin e)) (a : Fin v) :=
  (componentNumber G Sᶜ) (component G Sᶜ a)

private theorem range_keptEdge (S : Set (Fin e)) : range (keptEdge S) = S := by
  ext i
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((sortedIndex S).symm j).property,
    fun hi ↦ ⟨(sortedIndex S) ⟨i, hi⟩, congrArg Subtype.val ((sortedIndex S).symm_apply_apply _)⟩⟩

private theorem quotient_surj (G : Graph v e) (S : Set (Fin e)) :
    Function.Surjective (quotientVertex G S) :=
  (componentNumber G Sᶜ).surjective.comp Quot.mk_surjective

/-- Reachability after deleting retained edges commutes with contracting
the omitted ones. -/
private theorem quotient_joined {G : Graph v e} {S X : Set (Fin e)} (hX : X ⊆ S) {a b : Fin v} :
    G.joined Xᶜ a b ↔
    (quotientGraph G S).joined ((keptEdge S) ⁻¹' X)ᶜ (quotientVertex G S a) (quotientVertex G S b) := by
  let q := quotientVertex G S
  let E := sortedIndex S
  let V := componentNumber G Sᶜ
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨i, hi, rfl, rfl⟩ := h
      by_cases his : i ∈ S
      · let j := E ⟨i, his⟩
        have hj : keptEdge S j = i := congrArg Subtype.val (E.symm_apply_apply ⟨i, his⟩)
        exact .rel _ _ ⟨j, (show keptEdge S j ∉ X by rwa [hj]),
          congrArg (q ∘ G.tail) hj, congrArg (q ∘ G.head) hj⟩
      · have he := congrArg V (component_edge G (show i ∈ Sᶜ from his))
        change q (G.tail i) = q (G.head i) at he
        rw [show quotientVertex G S (G.tail i) = quotientVertex G S (G.head i) from he]
        exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
  · intro h
    let f := (onComponents G (S := Sᶜ) (component G Xᶜ)
      (fun i hi ↦ component_edge G (show i ∈ Xᶜ from fun hx ↦ hi (hX hx)))) ∘ V.symm
    have hq (v) : f (q v) = component G Xᶜ v := by
      change onComponents G _ _ (V.symm (V (component G Sᶜ v))) = _
      rw [V.symm_apply_apply]
      rfl
    have hf {x y} (hy : (quotientGraph G S).joined ((keptEdge S) ⁻¹' X)ᶜ x y) : f x = f y := by
      induction hy with
      | rel _ _ h =>
        obtain ⟨k, hk, rfl, rfl⟩ := h
        change f (q (G.tail (keptEdge S k))) = f (q (G.head (keptEdge S k)))
        rw [hq, hq]
        exact component_edge G hk
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ij => exact ih.trans ij
    exact Quot.eqvGen_exact ((hq a).symm.trans ((hf h).trans (hq b)))

private theorem quotient_connected {G : Graph v e} (hc : G.Connected) (S : Set (Fin e)) :
    (quotientGraph G S).Connected := by
  intro x y
  obtain ⟨a, rfl⟩ := quotient_surj G S x
  obtain ⟨b, rfl⟩ := quotient_surj G S y
  have h := (quotient_joined (G := G) (S := S) (X := ∅) (empty_subset _) (a := a) (b := b)).mp
  simpa only [Set.preimage_empty, Set.compl_empty] using h (by simpa only [Set.compl_empty] using hc a b)

private theorem quotient_represents {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (S : Set (Fin e)) : ∃ N : Matroid (Fin (Nat.card S)), N.E = univ ∧
    BinaryMatroids.Represents (ratInc (quotientGraph G S)) N.dual ∧
    N.mapEmbedding (keptEdge S) = M.restrict S := by
  obtain ⟨D, ⟨hd, hdrep⟩, _⟩ := BinaryMatroids.exists_column_matroid (ratInc (quotientGraph G S)) univ
  let N := D.dual
  have hn : N.E = univ := hd
  have hnr : BinaryMatroids.Represents (ratInc (quotientGraph G S)) N.dual := by
    change BinaryMatroids.Represents _ D.dual.dual
    rw [Matroid.dual_dual]
    exact hdrep
  have hground : (N.mapEmbedding (keptEdge S)).E = S := by
    change keptEdge S '' N.E = S
    rw [hn, image_univ, range_keptEdge]
  refine ⟨N, hn, hnr, Matroid.ext_indep hground ?_⟩
  intro X hX
  have hsub : X ⊆ S := hground ▸ hX
  rw [Matroid.mapEmbedding_indep_iff, Matroid.restrict_indep_iff, range_keptEdge,
    and_iff_left hsub, and_iff_left hsub, cographic_indep u hc hE hr,
    cographic_indep (quotientVertex G S u) (quotient_connected hc S) hn hnr]
  constructor
  · intro h a b
    exact (quotient_joined hsub).mpr (h _ _)
  · intro h x y
    obtain ⟨a, rfl⟩ := quotient_surj G S x
    obtain ⟨b, rfl⟩ := quotient_surj G S y
    exact (quotient_joined hsub).mp (h a b)

private theorem connected_of_embedding {a b k : ℕ} {M : Matroid (Fin a)} (f : Fin a ↪ Fin b)
    (h : BinaryMatroids.KConnected k (M.mapEmbedding f)) : BinaryMatroids.KConnected k M := by
  intro j hj X hx
  obtain ⟨hX, h₁, h₂, hcut⟩ := hx
  let N := M.mapEmbedding f
  have hdiff : N.E \ f '' X = f '' (M.E \ X) := (Set.image_sdiff f.injective _ _).symm
  have hr (Y : Set (Fin a)) (hy : Y ⊆ M.E) : BinaryMatroids.rank N (f '' Y) = BinaryMatroids.rank M Y := by
    exact congrArg ENat.toNat (M.eRk_map f.injective.injOn hy)
  apply h j hj (f '' X)
  refine ⟨image_mono hX, ?_, ?_, ?_⟩
  · rwa [f.injective.injOn.ncard_image]
  · change j ≤ (N.E \ f '' X).ncard
    rwa [hdiff, f.injective.injOn.ncard_image]
  · change BinaryMatroids.rank N (f '' X) + BinaryMatroids.rank N (N.E \ f '' X) - BinaryMatroids.rank N N.E < j
    rw [hdiff, hr _ hX, hr _ sdiff_subset, show N.E = f '' M.E from rfl, hr _ Subset.rfl]
    exact hcut

private theorem dual_three {a : ℕ} {M : Matroid (Fin a)} (hk : BinaryMatroids.KConnected 3 M) :
    BinaryMatroids.KConnected 3 M.dual := by
  rintro j hj X ⟨hs, h₁, h₂, hcut⟩
  exact hk j hj X ⟨hs, h₁, h₂, (BinaryMatroids.connectivity_dual M hs) ▸ hcut⟩

private theorem small_indep {M : Matroid (Fin e)} (hE : M.E = univ)
    (hk : BinaryMatroids.KConnected 3 M) (he : 4 ≤ e) (X : Set (Fin e)) (hx : X.ncard ≤ 2) : M.Indep X := by
  classical
  have hr : BinaryMatroids.rank M X ≤ X.ncard := by
    rw [← Nat.cast_le (α := ℕ∞), BinaryMatroids.cast_rank, X.toFinite.cast_ncard_eq]
    exact M.eRk_le_encard X
  rw [BinaryMatroids.indep_iff_rank]
  by_contra hne
  have hg : BinaryMatroids.rank M (M.E \ X) ≤ BinaryMatroids.rank M M.E := BinaryMatroids.rank_mono M sdiff_subset
  have hn : X.ncard + Xᶜ.ncard = e := by simpa using X.ncard_add_ncard_compl
  apply hk X.ncard (by omega) X
  refine ⟨by simp [hE], le_rfl, ?_, ?_⟩
  · rw [hE, ← Set.compl_eq_univ_sdiff]
    omega
  · unfold BinaryMatroids.connectivity
    omega

private theorem simple_of_three {G : Graph v e} {M : Matroid (Fin e)} (hE : M.E = univ)
    (hr : BinaryMatroids.Represents (ratInc G) M.dual) (hk : BinaryMatroids.KConnected 3 M) (he : 4 ≤ e) :
    SimpleGraphDisplay G := by
  have hlin (X : Set (Fin e)) (hx : X.ncard ≤ 2) :=
    (hr X (show X ⊆ M.dual.E by simp [hE])).mp (small_indep (M := M.dual) hE (dual_three hk) he X hx)
  constructor
  · intro i hlo
    have hi := (hlin {i} (by simp)).notMem_span (Set.mem_singleton i)
    have hz : (ratInc G).col i = 0 := by ext x; simp [ratInc, Polyhedra.Digraph.incidence, hlo]
    exact hi (hz ▸ Submodule.zero_mem _)
  · intro i j hends
    by_contra hne
    have hpair := hlin {i, j} ((Set.ncard_pair hne).le)
    have hsep := hpair.notMem_span_of_insert (by simpa using hne)
    have hj : (ratInc G).col j ∈ Submodule.span ℚ ((ratInc G).col '' {j}) :=
      Submodule.subset_span (mem_image_of_mem _ (mem_singleton _))
    apply hsep
    rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hc : (ratInc G).col i = (ratInc G).col j := by
        ext x
        simp [ratInc, Polyhedra.Digraph.incidence, ht, hh]
      exact hc ▸ hj
    · have hc : (ratInc G).col i = -(ratInc G).col j := by
        ext x
        simp [ratInc, Polyhedra.Digraph.incidence, ht, hh]
      exact hc ▸ Submodule.neg_mem _ hj

private theorem cut_lower_of_three {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (hk : BinaryMatroids.KConnected 3 M) (he : 4 ≤ e) :
    ∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard := by
  rintro A ⟨a, ha⟩ ⟨b, hb⟩
  by_contra! hlt
  have hi := small_indep hE hk he (cut G A) (by omega)
  have hj := (cographic_indep u hc hE hr _).mp hi a b
  exact hb ((joined_same_side (Subset.rfl (s := cut G A)) disjoint_compl_left hj).mp ha)

private theorem min_degree_three {G : Graph v e} (hl : Loopless G) (he : 4 ≤ e)
    (hcut : ∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard)
    (u : Fin v) : 3 ≤ (cut G {u}).ncard := by
  apply hcut _ (singleton_nonempty u)
  let i : Fin e := ⟨0, by omega⟩
  by_cases h : G.tail i = u
  · exact ⟨G.head i, fun h' ↦ hl i (h.trans h'.symm)⟩
  · exact ⟨G.tail i, h⟩

private theorem four_vertices {G : Graph v e} (u : Fin v) (hs : SimpleGraphDisplay G)
    (hmin : 3 ≤ (cut G {u}).ncard) : 4 ≤ v := by
  classical
  let neighbor (i : Fin e) := if G.tail i = u then G.head i else G.tail i
  have hon (i) (hi : i ∈ cut G {u}) :
      (G.tail i = u ∧ G.head i = neighbor i) ∨ (G.head i = u ∧ G.tail i = neighbor i) := by
    change ¬ (G.tail i = u ↔ G.head i = u) at hi
    by_cases ht : G.tail i = u <;> simp_all [neighbor]
  have hN : (cut G {u}).ncard ≤ ({u}ᶜ : Set (Fin v)).ncard := by
    apply Set.ncard_le_ncard_of_injOn neighbor
    · intro i hi he
      change neighbor i = u at he
      rcases hon i hi with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · exact hs.1 i (ht.trans (hh.trans he).symm)
      · exact hs.1 i ((ht.trans he).trans hh.symm)
    · intro i hi j hj h
      apply hs.2 i j
      rcases hon i hi with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
        rcases hon j hj with ⟨ht', hh'⟩ | ⟨hh', ht'⟩ <;> simp_all [sameEnds]
  have hn : 1 + ({u}ᶜ : Set (Fin v)).ncard = v := by
    simpa using (Set.ncard_add_ncard_compl ({u} : Set (Fin v)))
  omega

/-- A nonempty set of incident vertices bounds the forest rank by its size minus one. -/
private theorem rank_le_vertices {G : Graph v e} {M : Matroid (Fin e)}
    (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M)
    {X : Set (Fin e)} {W : Set (Fin v)} (hw : W.Nonempty)
    (hsub : ∀ i ∈ X, G.tail i ∈ W ∧ G.head i ∈ W) :
    BinaryMatroids.rank M X + 1 ≤ W.ncard := by
  classical
  let project (a : Fin v) : Option (↑Wᶜ : Type) := if h : a ∈ W then none else some ⟨a,h⟩
  let q := onComponents G (S := X) project fun i hi ↦ by simp [project, (hsub i hi).1, (hsub i hi).2]
  have hsur : Function.Surjective q := by
    intro y
    cases y with
    | none => exact ⟨component G X hw.choose, by simp [q, onComponents, project, hw.choose_spec]⟩
    | some a => exact ⟨component G X a, by
        have hn : a.val ∉ W := a.property
        simp [q, onComponents, project, hn]⟩
  have hcard := Nat.card_le_card_of_surjective q hsur
  have hcount := graphic_rank_components G hr (S := X) (by simp [hE])
  have hn : W.ncard + Wᶜ.ncard = v := by simpa using W.ncard_add_ncard_compl
  have hopt : Nat.card (Option (↑Wᶜ : Type)) = Wᶜ.ncard + 1 := by
    change Nat.card (Option (↑Wᶜ : Type)) = Nat.card (↑Wᶜ : Type) + 1
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  omega

private theorem graph_three_vertices {G : Graph v e} (u₀ : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (hk : BinaryMatroids.KConnected 3 M) (he : 4 ≤ e) :
    4 ≤ v ∧ SimpleGraphDisplay G ∧
    ∀ D : Set (Fin v), D.ncard ≤ 2 → ∀ u ∉ D, ∀ w ∉ D,
      G.joined {i | G.tail i ∉ D ∧ G.head i ∉ D} u w := by
  classical
  have hs := simple_of_three hE hr hk he
  have hmin := min_degree_three hs.1 he (cut_lower_of_three u₀ hc hE hr hk he)
  refine ⟨four_vertices u₀ hs (hmin u₀), hs, ?_⟩
  intro D hd u hu w hw
  by_contra hno
  let live : Set (Fin e) := {i | G.tail i ∉ D ∧ G.head i ∉ D}
  let A : Set (Fin v) := {a | G.joined live u a}
  have hua : u ∈ A := .refl _
  have hwa : w ∉ A := hno
  let X : Set (Fin e) := {i | G.tail i ∈ A ∨ G.head i ∈ A}
  have ends (i) (hi : i ∈ X) : G.tail i ∈ A ∪ D ∧ G.head i ∈ A ∪ D := by
    rcases hi with ht | hh
    · refine ⟨Or.inl ht, ?_⟩
      by_cases h₁ : G.head i ∈ D
      · exact Or.inr h₁
      · by_cases h₂ : G.tail i ∈ D
        · have hsep : component G live u ≠ component G live (G.tail i) := by
            let tag := onComponents G (S := live) (fun x ↦ decide (x ∈ D))
              (fun k hk ↦ by simp [hk.1, hk.2])
            intro h
            have := congrArg tag h
            simp [tag, onComponents, hu, h₂] at this
          exact (hsep (Quot.eqvGen_sound ht)).elim
        · exact Or.inl (.trans _ _ _ ht (.rel _ _ ⟨i, ⟨h₂, h₁⟩, rfl, rfl⟩))
    · refine ⟨?_, Or.inl hh⟩
      by_cases ht' : G.tail i ∈ D
      · exact Or.inr ht'
      · have hn : G.head i ∉ D := by
          let tag := onComponents G (S := live) (fun x ↦ decide (x ∈ D))
            (fun k hk ↦ by simp [hk.1, hk.2])
          intro hh'
          have hx := congrArg tag (Quot.eqvGen_sound hh)
          simp [tag, onComponents, hu, hh'] at hx
        exact Or.inl (.trans _ _ _ hh (.symm _ _ (.rel _ _ ⟨i, ⟨ht', hn⟩, rfl, rfl⟩)))
  have other (i) (hi : i ∈ Xᶜ) : G.tail i ∈ Aᶜ ∧ G.head i ∈ Aᶜ :=
    ⟨fun h ↦ hi (Or.inl h), fun h ↦ hi (Or.inr h)⟩
  have sizeA : 3 ≤ X.ncard := (hmin u).trans (Set.ncard_le_ncard (by
    intro i hi
    change ¬ (G.tail i = u ↔ G.head i = u) at hi
    by_cases ht : G.tail i = u
    · exact Or.inl (ht ▸ hua)
    · exact Or.inr ((show G.head i = u by tauto) ▸ hua)))
  have sizeB : 3 ≤ Xᶜ.ncard := (hmin w).trans (Set.ncard_le_ncard (by
    intro i hi hx
    change ¬ (G.tail i = w ↔ G.head i = w) at hi
    have hp := ends i hx
    rcases hp with ⟨ht, hh⟩
    have h₁ : G.tail i ≠ w := fun h ↦ (ht.elim (fun a ↦ hwa (h ▸ a)) (fun d ↦ hw (h ▸ d)))
    have h₂ : G.head i ≠ w := fun h ↦ (hh.elim (fun a ↦ hwa (h ▸ a)) (fun d ↦ hw (h ▸ d)))
    exact hi ⟨fun h ↦ (h₁ h).elim, fun h ↦ (h₂ h).elim⟩))
  have rA := rank_le_vertices (M := M.dual) hE hr ⟨u, Or.inl hua⟩ ends
  have rB := rank_le_vertices (M := M.dual) hE hr ⟨w, hwa⟩ other
  have rtot := graphic_rank_components G hr (S := univ) (by simp [hE])
  rw [(connected_iff_one G u₀ univ).mp hc] at rtot
  have hn : A.ncard + Aᶜ.ncard = v := by simpa using A.ncard_add_ncard_compl
  have ha := Set.ncard_union_le A D
  apply dual_three hk 2 (by decide) X
  refine ⟨by simp [hE], by omega, ?_, ?_⟩
  · rw [Matroid.dual_ground, hE, ← Set.compl_eq_univ_sdiff]
    omega
  · rw [BinaryMatroids.connectivity, Matroid.dual_ground, hE, ← Set.compl_eq_univ_sdiff]
    omega

/-- The integer signed model of a marked bag is obtained by contracting
the edges omitted from a labelled simplification. -/
theorem marked_core {T : SumTree} (hT : T.inputPromise) {b : Bag} (hb : b ∈ T.bags)
    (hm : T.marked b) : ∃ K : Core b, K.models := by
  classical
  obtain ⟨v, G, hG, hc, _, M, hrep, hgood⟩ := hT b hb hm
  obtain ⟨S, c, hsize, hconn, h₀, hs, hpar⟩ := good_classes hrep.1 hgood
  obtain ⟨j, hj⟩ := (Set.ncard_pos S.toFinite).mp (show 0 < S.ncard by omega)
  let u := G.tail j
  have hr : BinaryMatroids.Represents (ratInc G) M.dual := by simpa only [Bag.represents, hG] using hrep.2
  obtain ⟨N, hn, hnrep, heq⟩ := quotient_represents u hc hrep.1 hr S
  have hconn' : BinaryMatroids.KConnected 3 N := connected_of_embedding (keptEdge S) (heq ▸ hconn)
  have hgeom := graph_three_vertices (quotientVertex G S u) (quotient_connected hc S) hn hnrep hconn'
    (show 4 ≤ Nat.card S from hsize)
  choose rev p hp using transfer_coordinate u hc hrep.1 hr c h₀ hs hpar
  let K := contractedCore b G S c rev
  refine ⟨K, hm.1, hgeom.1, hgeom.2.1, hgeom.2.2, ?_, ?_,
    contractedCore_lattice hG c rev p hp⟩
  · intro j
    let k := (sortedIndex S).symm j
    refine ⟨k.val, ?_⟩
    change (c k.val).map (sortedIndex S) = some j
    exact (congrArg (Option.map (sortedIndex S)) (hs k)).trans
      (congrArg some ((sortedIndex S).apply_symm_apply j))
  · refine ⟨M, hrep, ?_, ?_⟩
    · intro i
      change (c i).map (sortedIndex S) = none ↔ _
      simpa only [Option.map_eq_none_iff] using h₀ i
    · intro i j hi
      have hni : c i ≠ none := fun h ↦ hi (by simp [K, contractedCore, h])
      rw [← hpar i j hni]
      change (c i).map (sortedIndex S) = (c j).map (sortedIndex S) ↔ c i = c j
      cases c i <;> cases c j <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
        (sortedIndex S).injective.eq_iff, reduceCtorEq, iff_self]

/-! ### The unchanged-tree branch -/

theorem unmarked_of_zero {T : SumTree} (hz : T.triangleIncidences = 0) {b : Bag} (hb : b ∈ T.bags) :
    ¬ T.marked b := by
  rintro ⟨hc, l, hl, hi, hlen⟩
  let pred (a : Bag) (l : Link) :=
    l.keys.length == 3 && (a.id == l.left || a.id == l.right)
  have hbc : b ∈ T.bags.filter Bag.isCographic := List.mem_filter.mpr ⟨hb, hc⟩
  have hle : T.links.countP (pred b) ≤ T.triangleIncidences :=
    List.le_sum_of_mem (List.mem_map_of_mem hbc)
  have hcnt : T.links.countP (pred b) = 0 := by omega
  have hnot := List.countP_eq_zero.mp hcnt l hl
  exact hnot (by rcases hi with h | h <;> simp [pred, hlen, h])

section CopyProgram

open IntegerTape

private abbrev copyInstr (i : RationalTape.Instr) : Program := .op (.base i)

private abbrev tick : Event := .base .tick

end CopyProgram

/-! ### Exact size accounting for every substitution history -/

private abbrev bagRecord (b : Bag) := List.ofFn b.label

open scoped Classical in
private theorem card_label_fiber (a : ℕ) (b : Bag) (hi : Function.Injective b.label) :
    (bagRecord b).count a = if a ∈ b.labels then 1 else 0 := by
  classical
  have hm : a ∈ bagRecord b ↔ a ∈ b.labels := by simp [bagRecord, Bag.labels]
  split_ifs with h
  · exact List.count_eq_one_of_mem (List.nodup_ofFn.mpr hi) (hm.mpr h)
  · exact List.count_eq_zero.mpr (mt hm.mp h)

private theorem count_flatten {α : Type} (bs : List α) (f : α → List ℕ) (a : ℕ) :
    (bs.flatMap f).count a = (bs.map fun b ↦ (f b).count a).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem count_map_as_sum {α β : Type} [DecidableEq β] (bs : List α) (f : α → β) (a : β) :
    (bs.map f).count a = (bs.map fun b ↦ if f b = a then 1 else 0).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => by_cases h : f b = a <;> simp [ih, h, Nat.add_comm]

private theorem sum_map_add {α : Type} (bs : List α) (f g : α → ℕ) :
    (bs.map fun b ↦ f b + g b).sum = (bs.map f).sum + (bs.map g).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]; omega

private theorem counts_physical {n : ℕ} {T : SumTree} (ht : T.topology) (hl : T.labelling n)
    (a : Fin n) : (T.bags.flatMap bagRecord).count a.val = 1 := by
  classical
  obtain ⟨b, hb, hu⟩ := hl.2.1 a
  rw [count_flatten]
  have he (k) (hk : k ∈ T.bags) : (bagRecord k).count a.val = if id k = b then 1 else 0 := by
    rw [card_label_fiber _ _ (hl.1 k hk).1]
    have hm : a.val ∈ k.labels ↔ k = b := ⟨fun h ↦ hu k ⟨hk, h⟩, fun h ↦ h ▸ hb.2⟩
    simp only [id_eq, hm]
  rw [List.map_congr_left he, ← count_map_as_sum, List.map_id_fun]
  exact List.count_eq_one_of_mem (List.Nodup.of_map Bag.id ht.2.1) hb.1

private theorem counts_virtual {n : ℕ} {T : SumTree} (ht : T.topology) (hl : T.labelling n)
    {l : Link} (hlink : l ∈ T.links) {a : ℕ} (ha : a ∈ l.keys) :
    (T.bags.flatMap bagRecord).count a = 2 := by
  classical
  obtain ⟨hleft, hright, hdel⟩ := ht.2.2.2.1 l hlink
  have hne : l.left ≠ l.right := fun h ↦ hdel (h ▸ Relation.EqvGen.refl _)
  have hkey := hl.2.2.2.1 l hlink a ha
  let flag (v : ℕ) (b : Bag) := if b.id = v then 1 else 0
  have he (b) (hb : b ∈ T.bags) : (bagRecord b).count a = flag l.left b + flag l.right b := by
    rw [card_label_fiber _ _ (hl.1 b hb).1]
    have hi : a ∈ b.labels ↔ b.id = l.left ∨ b.id = l.right :=
      ⟨label_at_end hl hb hlink ha, fun h ↦ (hl.2.2.2.2 b hb a hkey).mpr ⟨l, hlink, h, ha⟩⟩
    rw [hi]
    by_cases h : b.id = l.left <;> by_cases h' : b.id = l.right <;> simp_all [flag]
  rw [count_flatten, List.map_congr_left he, sum_map_add]
  change (T.bags.map fun b ↦ if b.id = l.left then 1 else 0).sum +
    (T.bags.map fun b ↦ if b.id = l.right then 1 else 0).sum = 2
  rw [← count_map_as_sum, ← count_map_as_sum, List.count_eq_one_of_mem ht.2.1 hleft,
    List.count_eq_one_of_mem ht.2.1 hright]

/-- The extra occurrences are exactly the two ends of each virtual slot. -/
theorem occurrences_eq {n : ℕ} {T : SumTree} (ht : T.topology) (hl : T.labelling n) :
    T.occurrences = n + 2 * (T.links.flatMap Link.keys).length := by
  classical
  let keys := T.links.flatMap Link.keys
  have hs : (T.bags.flatMap bagRecord).Perm (List.range n ++ keys ++ keys) := by
    apply List.perm_iff_count.mpr
    intro a
    rw [List.count_append, List.count_append]
    by_cases h : a < n
    · have hk : a ∉ keys := by
        rintro ha
        obtain ⟨l, hm, hk⟩ := List.mem_flatMap.mp ha
        exact h.not_ge (hl.2.2.2.1 l hm a hk)
      rw [counts_physical ht hl ⟨a, h⟩, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr h),
        List.count_eq_zero.mpr hk]
    · rw [List.count_eq_zero.mpr (mt List.mem_range.mp h)]
      by_cases hk : a ∈ keys
      · obtain ⟨l, hm, ha⟩ := List.mem_flatMap.mp hk
        rw [counts_virtual ht hl hm ha, List.count_eq_one_of_mem hl.2.2.1 hk]
      · rw [List.count_eq_zero.mpr hk, List.count_eq_zero.mpr ?_]
        rintro ha
        obtain ⟨b, hm, hb⟩ := List.mem_flatMap.mp ha
        have hab : a ∈ b.labels := by simpa [Bag.labels, bagRecord] using hb
        obtain ⟨l, hm', _, hkl⟩ := (hl.2.2.2.2 b hm a (by omega)).mp hab
        exact hk (List.mem_flatMap.mpr ⟨l, hm', hkl⟩)
  simpa [SumTree.occurrences, keys, List.length_flatMap, bagRecord, Nat.two_mul,
    Function.comp_def, Nat.add_assoc] using hs.length_eq

private theorem patch_account {n : ℕ} {T U : SumTree} {old new : List Bag} {removed added : List Link}
    (hp : Patch n T U old new removed added) :
    U.bags.length + old.length = T.bags.length + new.length ∧
    (U.links.flatMap Link.keys).length + (removed.flatMap Link.keys).length =
    (T.links.flatMap Link.keys).length + (added.flatMap Link.keys).length := by
  obtain ⟨_, _, ⟨kept, hT, hU⟩, ⟨ls, ks, hl, hk, hpairs⟩, _⟩ := hp
  have he : ls.flatMap Link.keys = ks.flatMap Link.keys := by
    clear hl hk
    induction hpairs with
    | nil => rfl
    | cons hab _ ih => simp [← hab.2.1, ih]
  have h₁ := hT.length_eq
  have h₂ := hU.length_eq
  have h₃ := (hl.flatMap_right Link.keys).length_eq
  have h₄ := (hk.flatMap_right Link.keys).length_eq
  simp only [List.length_append, List.flatMap_append, he] at h₁ h₂ h₃ h₄
  omega

private theorem history_counts {n k j : ℕ} {T U : SumTree} {seen : ℕ → SumTree → Prop}
    (h : History n T seen U k j) :
    U.bags.length ≤ T.bags.length + 2*k ∧
    (U.links.flatMap Link.keys).length ≤ (T.links.flatMap Link.keys).length + 6*k := by
  induction h with
  | start => simp
  | display _ h _ _ ih =>
    obtain ⟨b, c, _, _, hp⟩ := h
    obtain ⟨h₁, h₂⟩ := patch_account hp
    simp only [List.length_singleton, List.flatMap_nil, List.length_nil, Nat.add_zero] at h₁ h₂
    omega
  | split _ h _ _ ih =>
    obtain ⟨b, m, arms, K, A, _, _, _, hcase, _, hp⟩ := h
    obtain ⟨h₁, h₂⟩ := patch_account hp
    rcases hcase with ⟨_, _, a, d, rfl, ha, hd⟩ | ⟨_, _, d, rfl, hd⟩
    · simp [-List.length_flatMap, ha.1, hd.1] at h₁ h₂
      omega
    · simp [-List.length_flatMap, hd.1] at h₁ h₂
      omega
  | absorb _ h _ _ ih =>
    obtain ⟨b, m, c, l, _, hl, _, _, _, hp⟩ := h
    obtain ⟨h₁, h₂⟩ := patch_account hp
    simp [-List.length_flatMap, hl] at h₁ h₂
    omega

theorem History.size_bounds {n k j : ℕ} {T U : SumTree} {seen : ℕ → SumTree → Prop}
    (h : History n T seen U k j) (ht : T.topology) (hl : T.labelling n) :
    U.bags.length ≤ T.bags.length + 2*k ∧ U.occurrences ≤ T.occurrences + 12*k := by
  obtain ⟨hb, hj⟩ := history_counts h
  obtain ⟨ht', hl', _⟩ := h.gluing ht hl
  rw [occurrences_eq ht hl, occurrences_eq ht' hl']
  exact ⟨hb, by omega⟩

/-! ### Rooted physical shores -/

private abbrev without (ls : List Link) (l : Link) := ls.filter (fun k ↦ k.id != l.id)

private theorem joined_self (ls : List Link) (a : ℕ) : joined ls a a := .refl _
private theorem joined_rev {ls : List Link} {a b} (h : joined ls a b) : joined ls b a := .symm _ _ h
private theorem joined_cat {ls : List Link} {a b c} (h : joined ls a b) (g : joined ls b c) :
    joined ls a c := .trans _ _ _ h g

private theorem joined_link {ls : List Link} {l : Link} (hl : l ∈ ls) : joined ls l.left l.right :=
  .rel _ _ ⟨l, hl, rfl, rfl⟩

private theorem joined_invariant {ls : List Link} {P : ℕ → Prop}
    (he : ∀ l ∈ ls, P l.left ↔ P l.right) {a b} (h : joined ls a b) : P a ↔ P b := by
  induction h with
  | rel _ _ h => obtain ⟨l, hl, rfl, rfl⟩ := h; exact he l hl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- Every bag belongs to one of the two components of a deleted tree edge. -/
private theorem side_cases {T : SumTree} (ht : T.topology) {l : Link} (hl : l ∈ T.links)
    {a : ℕ} (ha : a ∈ T.bags.map Bag.id) :
    joined (without T.links l) l.left a ∨ joined (without T.links l) l.right a := by
  let ls := without T.links l
  let P b := joined ls l.left b ∨ joined ls l.right b
  have hp : P l.left := Or.inl (joined_self _ _)
  have he (k : Link) (hk : k ∈ T.links) : P k.left ↔ P k.right := by
    by_cases hid : k.id = l.id
    · obtain rfl := List.inj_on_of_nodup_map ht.2.2.1 hk hl hid
      exact iff_of_true hp (Or.inr (joined_self _ _))
    · have hke : k ∈ ls := List.mem_filter.mpr ⟨hk, by simpa using hid⟩
      have hj := joined_link hke
      exact ⟨Or.imp (fun h ↦ joined_cat h hj) (fun h ↦ joined_cat h hj),
        Or.imp (fun h ↦ joined_cat h (joined_rev hj)) (fun h ↦ joined_cat h (joined_rev hj))⟩
  exact (joined_invariant he (ht.2.2.2.2 _ (ht.2.2.2.1 l hl).1 a ha)).mp hp

private theorem same_far {T : SumTree} (ht : T.topology) {l : Link} (hl : l ∈ T.links)
    {r x y : ℕ} (hr : r ∈ T.bags.map Bag.id) (hx : x ∈ T.bags.map Bag.id)
    (hy : y ∈ T.bags.map Bag.id)
    (h₁ : ¬joined (without T.links l) r x) (h₂ : ¬joined (without T.links l) r y) :
    joined (without T.links l) x y := by
  rcases side_cases ht hl hr with h | h <;>
    rcases side_cases ht hl hx with hx | hx <;>
    rcases side_cases ht hl hy with hy | hy <;>
    first | exact joined_cat (joined_rev hx) hy | exact (h₁ (joined_cat (joined_rev h) hx)).elim
          | exact (h₂ (joined_cat (joined_rev h) hy)).elim

private theorem below_iff {T : SumTree} {n : ℕ} (ht : T.topology) (hlab : T.labelling n)
    {r : ℕ} (hr : r ∈ T.bags.map Bag.id) {l : Link} (hl : l ∈ T.links)
    {i : Fin n} {b : Bag} (hb : b ∈ T.bags) (hi : i.val ∈ b.labels) :
    i ∈ T.below r l n ↔ ¬ joined (without T.links l) r b.id := by
  classical
  let ls := without T.links l
  have hbi := List.mem_map_of_mem (f := Bag.id) hb
  have hleft : i ∈ T.leftShore l n ↔ joined ls l.left b.id := by
    constructor
    · rintro ⟨c, hc, hci, hx⟩
      rwa [(hlab.2.1 i).unique ⟨hc, hci⟩ ⟨hb, hi⟩] at hx
    · exact fun h ↦ ⟨b, hb, hi, h⟩
  unfold SumTree.below
  split_ifs with h
  · exact not_congr ⟨fun hx ↦ joined_cat (joined_rev h) (hleft.mp hx),
      fun hx ↦ hleft.mpr (joined_cat h hx)⟩
  · rcases side_cases ht hl hr with h' | h'
    · contradiction
    rw [hleft]
    constructor
    · intro hb' hj
      exact (ht.2.2.2.1 l hl).2.2
        (joined_cat hb' (joined_cat (joined_rev hj) (joined_rev h')))
    · intro hj
      rcases side_cases ht hl hbi with hs | hs
      · exact hs
      · exact (hj (joined_cat (joined_rev h') hs)).elim

/-- A path in a subgraph between different sides of a bridge must reach
the left endpoint of that bridge within the same subgraph. -/
private theorem reach_deleted_end {T : SumTree} (ht : T.topology) {l : Link} (hl : l ∈ T.links)
    {ls : List Link} (hsub : ∀ k ∈ ls, k ∈ T.links) {x y : ℕ} (hxy : joined ls x y)
    (hd : ¬ joined (without T.links l) x y) : joined ls x l.left := by
  classical
  by_contra hmiss
  apply hd
  clear hd
  induction hxy with
  | rel _ _ h =>
    obtain ⟨k, hk, rfl, rfl⟩ := h
    have hne : k.id ≠ l.id := fun h ↦ hmiss ((List.inj_on_of_nodup_map ht.2.2.1
      (hsub _ hk) hl h) ▸ joined_self _ _)
    exact joined_link (List.mem_filter.mpr ⟨hsub _ hk, by simpa using hne⟩)
  | refl => exact joined_self _ _
  | symm _ _ h ih => exact joined_rev (ih (fun hx ↦ hmiss (joined_cat (joined_rev h) hx)))
  | trans _ _ _ h _ ih ij => exact joined_cat (ih hmiss) (ij fun hx ↦ hmiss (joined_cat h hx))

/-- A labelled tree automatically gives nested or disjoint physical shores after rooting. -/
theorem SumTree.laminar_of_topology {T : SumTree} {n : ℕ} (ht : T.topology) (hl : T.labelling n) :
    T.laminar n := by
  classical
  intro root hr l hL k hK
  dsimp only
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨x, hxL, hxK⟩ := Set.not_subset.mp h₁
  obtain ⟨y, hyK, hyL⟩ := Set.not_subset.mp h₂
  obtain ⟨z, hzL, hzK⟩ := Set.not_disjoint_iff.mp h₃
  obtain ⟨bx, ⟨hbx, hpx⟩, _⟩ := hl.2.1 x
  obtain ⟨by', ⟨hby, hpy⟩, _⟩ := hl.2.1 y
  obtain ⟨bz, ⟨hbz, hpz⟩, _⟩ := hl.2.1 z
  have hroot := List.mem_map_of_mem (f := Bag.id) hr
  rw [below_iff ht hl hroot hL hbx hpx] at hxL
  rw [below_iff ht hl hroot hK hbx hpx, not_not] at hxK
  rw [below_iff ht hl hroot hL hby hpy, not_not] at hyL
  rw [below_iff ht hl hroot hK hby hpy] at hyK
  rw [below_iff ht hl hroot hL hbz hpz] at hzL
  rw [below_iff ht hl hroot hK hbz hpz] at hzK
  have hfar := same_far ht hL hroot (List.mem_map_of_mem hbx) (List.mem_map_of_mem hbz) hxL hzL
  have hs (j : Link) (hj : j ∈ without T.links l) := (List.mem_filter.mp hj).1
  have hleft := reach_deleted_end ht hK hs hfar (fun h ↦ hzK (joined_cat hxK h))
  have hright := reach_deleted_end ht hK hs hyL hyK
  exact hxL (joined_cat hright (joined_rev hleft))

/-! ### Endpoints and caps of three-edge cuts -/

private abbrev surviving (G : Graph v e) (D : Set (Fin v)) : Set (Fin e) :=
  {i | G.tail i ∉ D ∧ G.head i ∉ D}

private def VertexConnected (G : Graph v e) : Prop :=
  ∀ D : Set (Fin v), D.ncard ≤ 2 → ∀ a ∉ D, ∀ b ∉ D, G.joined (surviving G D) a b

open scoped Classical in
private noncomputable def shoreEnd (G : Graph v e) (A : Set (Fin v)) (i : Fin e) :=
  if G.tail i ∈ A then G.tail i else G.head i

private theorem cut_compl (G : Graph v e) (A : Set (Fin v)) : cut G Aᶜ = cut G A := by
  classical
  ext i
  simp only [cut, mem_ofPred_eq, mem_compl_iff]
  tauto

private theorem shoreEnd_mem {G : Graph v e} {A : Set (Fin v)} {i : Fin e} (hi : i ∈ cut G A) :
    shoreEnd G A i ∈ A := by
  classical
  change ¬ (_ ↔ _) at hi
  by_cases ht : G.tail i ∈ A <;> simp_all [shoreEnd]

/-- Deleting all the endpoints on one shore separates its remaining vertices
from the opposite shore. -/
private theorem endpoint_cover {G : Graph v e} (hc : VertexConnected G) {A : Set (Fin v)}
    (ha : Aᶜ.Nonempty) (hsize : (shoreEnd G A '' cut G A).ncard ≤ 2) :
    A ⊆ shoreEnd G A '' cut G A := by
  classical
  let D := shoreEnd G A '' cut G A
  have hDA : D ⊆ A := by rintro _ ⟨i, hi, rfl⟩; exact shoreEnd_mem hi
  obtain ⟨w, hw⟩ := ha
  intro u hu
  by_contra hmiss
  have hj := hc D hsize u hmiss w (fun h ↦ hw (hDA h))
  have hdis : Disjoint (surviving G D) (cut G A) := by
    refine Set.disjoint_left.mpr (fun i hi hk ↦ ?_)
    have hh : shoreEnd G A i ∈ D := mem_image_of_mem _ hk
    by_cases hin : G.tail i ∈ A
    · exact hi.1 (by simpa only [shoreEnd, ite_eq_left hin] using hh)
    · exact hi.2 (by simpa only [shoreEnd, ite_eq_right hin] using hh)
  exact hw ((joined_same_side Subset.rfl hdis hj).mp hu)

private theorem endpoint_lower {G : Graph v e} (hc : VertexConnected G) {A : Set (Fin v)}
    (hn : 3 ≤ A.ncard) (ha : Aᶜ.Nonempty) : 3 ≤ (shoreEnd G A '' cut G A).ncard := by
  by_contra! h
  have hh := Set.ncard_le_ncard (endpoint_cover hc ha (by omega))
  omega

private theorem singleton_cut_lower {G : Graph v e} (hv : 4 ≤ v) (hc : VertexConnected G) (u : Fin v) :
    3 ≤ (cut G {u}).ncard := by
  have hn : 1 + ({u}ᶜ : Set (Fin v)).ncard = v := by
    simpa using (Set.ncard_add_ncard_compl ({u} : Set (Fin v)))
  have hne : (({u} : Set (Fin v))ᶜ)ᶜ.Nonempty := by simp
  have h := (endpoint_lower hc (by omega : 3 ≤ ({u}ᶜ : Set (Fin v)).ncard) hne).trans
    (Set.ncard_image_le (cut G {u}ᶜ).toFinite)
  rwa [cut_compl] at h

private theorem pair_cut_sum (G : Graph v e) {u w : Fin v} (hne : u ≠ w) :
    (cut G {u}).ncard + (cut G {w}).ncard = (cut G {u,w}).ncard +
      2 * ({i | sameEnds (G.tail i) (G.head i) u w} : Set (Fin e)).ncard := by
  classical
  let Q := {i | sameEnds (G.tail i) (G.head i) u w}
  have hQ : Q.ncard = ∑ i, if i ∈ Q then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp
  change _ = _ + 2 * Q.ncard
  simp only [hQ, cut_count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h₁ : G.tail i = u <;> by_cases h₂ : G.head i = u <;>
    by_cases h₃ : G.tail i = w <;> by_cases h₄ : G.head i = w <;>
    simp_all [crosses, cut, sameEnds, Q]

private theorem pair_cut_lower {G : Graph v e} (hs : SimpleGraphDisplay G)
    (hm : ∀ u, 3 ≤ (cut G {u}).ncard) {A : Set (Fin v)} (ha : A.ncard = 2) :
    4 ≤ (cut G A).ncard := by
  obtain ⟨u,w,hne,rfl⟩ := Set.ncard_eq_two.mp ha
  have hpair := pair_cut_sum G hne
  have hcard : ({i | sameEnds (G.tail i) (G.head i) u w} : Set (Fin e)).ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro i hi j hj
    apply hs.2
    rcases hi with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases hj with ⟨ht', hh'⟩ | ⟨ht', hh'⟩ <;>
      simp [sameEnds, ht, hh, ht', hh']
  have h₁ := hm u
  have h₂ := hm w
  omega

private theorem geometry_cut_lower {G : Graph v e} (hv : 4 ≤ v) (hs : SimpleGraphDisplay G)
    (hc : VertexConnected G) {A : Set (Fin v)} (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    3 ≤ (cut G A).ncard := by
  by_cases h₁ : 3 ≤ A.ncard
  · exact (endpoint_lower hc h₁ hb).trans (Set.ncard_image_le (cut G A).toFinite)
  by_cases h₂ : 3 ≤ Aᶜ.ncard
  · rw [← cut_compl]
    exact (endpoint_lower hc h₂ (by simpa using ha)).trans (Set.ncard_image_le (cut G Aᶜ).toFinite)
  have hc' : A.ncard + Aᶜ.ncard = v := by simpa using A.ncard_add_ncard_compl
  exact (by decide : 3 ≤ 4).trans (pair_cut_lower hs (singleton_cut_lower hv hc) (by omega))

theorem Core.cut_lower {b : Bag} {K : Core b} (hk : K.models) {A : Set (Fin K.verts)}
    (ha : A.Nonempty) (hb : Aᶜ.Nonempty) : 3 ≤ (cut K.graph A).ncard := by
  obtain ⟨_, hv, hs, hc, _⟩ := hk
  exact geometry_cut_lower hv hs hc ha hb

private theorem shoreEnd_injective {G : Graph v e} (hv : 4 ≤ v) (hs : SimpleGraphDisplay G)
    (hc : VertexConnected G) {A : Set (Fin v)} (hcut : (cut G A).ncard = 3)
    (ha : 2 ≤ A.ncard) (hb : Aᶜ.Nonempty) : Set.InjOn (shoreEnd G A) (cut G A) := by
  have h₃ : 3 ≤ A.ncard := by
    by_contra! h
    have hf := pair_cut_lower hs (singleton_cut_lower hv hc) (by omega : A.ncard = 2)
    omega
  apply Set.injOn_of_ncard_image_eq _ (cut G A).toFinite
  have hl := endpoint_lower hc h₃ hb
  have hu := Set.ncard_image_le (f := shoreEnd G A) (cut G A).toFinite
  omega

private abbrev inside (G : Graph v e) (S : Set (Fin v)) : Set (Fin e) :=
  {i | G.tail i ∈ S ∧ G.head i ∈ S}

private abbrev exits (G : Graph v e) (A P : Set (Fin v)) : Set (Fin e) :=
  {i | i ∈ cut G A ∧ (G.tail i ∈ P ∨ G.head i ∈ P)}

private theorem two_exits {G : Graph v e} (hc : VertexConnected G) {A F P : Set (Fin v)}
    (hf : F.ncard ≤ 1) (hP : P ⊆ A \ F) {u w : Fin v} (hu : u ∈ P)
    (hw : w ∈ A \ F) (hwp : w ∉ P)
    (hsep : ∀ i ∈ inside G (A \ F), G.tail i ∈ P ↔ G.head i ∈ P) :
    2 ≤ (exits G A P).ncard := by
  classical
  by_contra! hsmall
  let N := shoreEnd G Aᶜ '' exits G A P
  let D := F ∪ N
  have hcard : D.ncard ≤ 2 := by
    have h₁ : N.ncard ≤ (exits G A P).ncard := Set.ncard_image_le (exits G A P).toFinite
    have h₂ := Set.ncard_union_le F N
    change (F ∪ N).ncard ≤ 2
    omega
  have hN : N ⊆ Aᶜ := by
    rintro _ ⟨i, hi, rfl⟩
    exact shoreEnd_mem ((cut_compl G A).symm ▸ hi.1)
  have hn (x : Fin v) (hx : x ∈ A \ F) : x ∉ D :=
    fun h ↦ h.elim hx.2 (fun h ↦ hN h hx.1)
  have hj := hc D hcard u (hn u (hP hu)) w (hn w hw)
  have hh : Disjoint (surviving G D) (cut G P) := by
    refine Set.disjoint_left.mpr ?_
    intro i hi hp
    have htf : G.tail i ∉ F := fun h ↦ hi.1 (Or.inl h)
    have hhf : G.head i ∉ F := fun h ↦ hi.2 (Or.inl h)
    by_cases ha : G.tail i ∈ A ∧ G.head i ∈ A
    · exact hp (hsep i ⟨⟨ha.1, htf⟩, ⟨ha.2, hhf⟩⟩)
    · have he : i ∈ exits G A P := by
        change ¬ (G.tail i ∈ P ↔ G.head i ∈ P) at hp
        refine ⟨?_, by tauto⟩
        change ¬ (G.tail i ∈ A ↔ G.head i ∈ A)
        intro heq
        rcases (show G.tail i ∈ P ∨ G.head i ∈ P by tauto) with ht | hh
        · exact ha ⟨(hP ht).1, heq.mp (hP ht).1⟩
        · exact ha ⟨heq.mpr (hP hh).1, (hP hh).1⟩
      have hmem : shoreEnd G Aᶜ i ∈ D := Or.inr (mem_image_of_mem _ he)
      by_cases ht : G.tail i ∈ Aᶜ
      · exact hi.1 (by simpa only [shoreEnd, ite_eq_left ht] using hmem)
      · exact hi.2 (by simpa only [shoreEnd, ite_eq_right ht] using hmem)
  exact hwp ((joined_same_side Subset.rfl hh hj).mp hu)

/-- A shore of a cut of size three stays internally connected after one vertex
deletion. Two components would each require at least two of its three exits. -/
private theorem shore_after_one {G : Graph v e} (hc : VertexConnected G) {A : Set (Fin v)}
    (hcut : (cut G A).ncard = 3) (F : Set (Fin v)) (hf : F.ncard ≤ 1) {u w : Fin v}
    (hu : u ∈ A \ F) (hw : w ∈ A \ F) : G.joined (inside G (A \ F)) u w := by
  classical
  by_contra hno
  let S := A \ F
  let E := inside G S
  let C := S ∩ {a | G.joined E u a}
  let B := S \ C
  have hcu : u ∈ C := ⟨hu, .refl _⟩
  have hbw : w ∈ B := ⟨hw, fun h ↦ hno h.2⟩
  have hi (i : Fin e) (he : i ∈ E) : G.tail i ∈ C ↔ G.head i ∈ C := by
    have hedge : G.joined E (G.tail i) (G.head i) := .rel _ _ ⟨i, he, rfl, rfl⟩
    exact ⟨fun h ↦ ⟨he.2, .trans _ _ _ h.2 hedge⟩,
      fun h ↦ ⟨he.1, .trans _ _ _ h.2 (.symm _ _ hedge)⟩⟩
  have hc₁ := two_exits hc hf (show C ⊆ S from inter_subset_left) hcu hw hbw.2 hi
  have hc₂ := two_exits hc hf (show B ⊆ S from sdiff_subset) hbw hu (fun h ↦ h.2 hcu) (by
    intro i he
    exact ⟨fun h ↦ ⟨he.2, mt (hi i he).mpr h.2⟩, fun h ↦ ⟨he.1, mt (hi i he).mp h.2⟩⟩)
  have hdis : Disjoint (exits G A C) (exits G A B) := by
    refine Set.disjoint_left.mpr ?_
    rintro i ⟨hc', ht | hh⟩ ⟨_, ht' | hh'⟩
    · exact ht'.2 ht
    · exact hc' (iff_of_true ht.1.1 hh'.1.1)
    · exact hc' (iff_of_true ht'.1.1 hh.1.1)
    · exact hh'.2 hh
  have hsub : exits G A C ∪ exits G A B ⊆ cut G A := by rintro _ (h|h) <;> exact h.1
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdis] at hle
  omega

private abbrev CapVertices (A : Set (Fin v)) := Option A
private abbrev CapEdges (G : Graph v e) (A : Set (Fin v)) :=
  {i : Fin e | G.tail i ∈ A ∨ G.head i ∈ A}

private def capKey (A : Set (Fin v)) : CapVertices A → ℕ := Option.elim' 0 (fun i : A ↦ i.val.val+1)

private theorem capKey_inj (A : Set (Fin v)) : Function.Injective (capKey A) := by
  rintro (_ | a) (_ | b) h <;> simp_all [capKey,Fin.ext_iff,Subtype.ext_iff]

private noncomputable def capNumber (A : Set (Fin v)) := dense (capKey A) (capKey_inj A)

open scoped Classical in
private noncomputable def capVertex (A : Set (Fin v)) (u : Fin v) : Fin (Nat.card (CapVertices A)) :=
  (capNumber A) (if h : u ∈ A then some ⟨u,h⟩ else none)

private noncomputable def capPoint (A : Set (Fin v)) := (capNumber A) none

private noncomputable def capGraph (G : Graph v e) (A : Set (Fin v)) :
    Graph (Nat.card (CapVertices A)) (Nat.card (CapEdges G A)) :=
  ⟨capVertex A ∘ G.tail ∘ keptEdge (CapEdges G A), capVertex A ∘ G.head ∘ keptEdge (CapEdges G A)⟩

private theorem capVertex_eq {A : Set (Fin v)} {u w : Fin v} :
    capVertex A u = capVertex A w ↔ u = w ∨ (u ∉ A ∧ w ∉ A) := by
  classical
  rw [capVertex, capVertex, (capNumber A).injective.eq_iff]
  by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> simp_all <;> grind

private theorem capVertex_eq_point {A : Set (Fin v)} {u : Fin v} :
    capVertex A u = capPoint A ↔ u ∉ A := by
  classical
  rw [capVertex, capPoint, (capNumber A).injective.eq_iff]
  by_cases hu : u ∈ A <;> simp [hu]

private theorem capVertex_surjective {A : Set (Fin v)} (ha : Aᶜ.Nonempty) : Function.Surjective (capVertex A) := by
  classical
  intro w
  obtain ⟨z, rfl⟩ := (capNumber A).surjective w
  cases z with
  | none => exact ⟨ha.choose, capVertex_eq_point.mpr ha.choose_spec⟩
  | some z => exact ⟨z.val, by simp [capVertex, z.property]⟩

private theorem joined_hom {G : Graph v e} {v' e' : ℕ} {H : Graph v' e'}
    (q : Fin v → Fin v') {S : Set (Fin e)} {P : Set (Fin e')}
    (h : ∀ i ∈ S, H.joined P (q (G.tail i)) (q (G.head i))) {a b : Fin v}
    (hj : G.joined S a b) : H.joined P (q a) (q b) := by
  induction hj with
  | rel _ _ hh => obtain ⟨i, hi, rfl, rfl⟩ := hh; exact h i hi
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

private theorem cap_paths {G : Graph v e} {A : Set (Fin v)} {D : Set (Fin (Nat.card (CapVertices A)))}
    {S : Set (Fin e)} (hs : ∀ i ∈ S, capVertex A (G.tail i) ∉ D ∧ capVertex A (G.head i) ∉ D)
    {u w} (h : G.joined S u w) :
    (capGraph G A).joined (surviving (capGraph G A) D) (capVertex A u) (capVertex A w) := by
  apply joined_hom _ _ h
  intro i hi
  by_cases hm : i ∈ CapEdges G A
  · obtain ⟨j, hj⟩ := (range_keptEdge (CapEdges G A)).symm ▸ hm
    have ht : (capGraph G A).tail j = capVertex A (G.tail i) := congrArg (capVertex A ∘ G.tail) hj
    have hh : (capGraph G A).head j = capVertex A (G.head i) := congrArg (capVertex A ∘ G.head) hj
    exact .rel _ _ ⟨j, ⟨ht ▸ (hs i hi).1, hh ▸ (hs i hi).2⟩, ht, hh⟩
  · have he : capVertex A (G.tail i) = capVertex A (G.head i) := capVertex_eq.mpr (Or.inr ⟨fun ha ↦ hm (Or.inl ha), fun ha ↦ hm (Or.inr ha)⟩)
    rw [he]
    exact .refl _

private theorem cap_vertex_connectivity {G : Graph v e} (hc : VertexConnected G) {A : Set (Fin v)}
    (ha : Aᶜ.Nonempty) (hcut : (cut G A).ncard = 3) : VertexConnected (capGraph G A) := by
  classical
  intro D hd u hu w hw
  obtain ⟨a, rfl⟩ := capVertex_surjective ha u
  obtain ⟨b, rfl⟩ := capVertex_surjective ha w
  let F := A ∩ capVertex A ⁻¹' D
  have hinj : InjOn (capVertex A) F := fun i hi j _ h ↦
    (capVertex_eq.mp h).resolve_right (fun h ↦ h.1 hi.1)
  have hF : capVertex A '' F ⊆ D := by rintro _ ⟨i, hi, rfl⟩; exact hi.2
  by_cases hcap : capPoint A ∈ D
  · have hnot : capPoint A ∉ capVertex A '' F := by
      rintro ⟨i, hi, h⟩
      exact (capVertex_eq_point.mp h) hi.1
    have hsize := Set.ncard_le_ncard (Set.insert_subset hcap hF)
    rw [Set.ncard_insert_of_notMem hnot, hinj.ncard_image] at hsize
    have hsrc {i} (hi : capVertex A i ∉ D) : i ∈ A \ F :=
      ⟨by by_contra h; exact hi ((capVertex_eq_point.mpr h).symm ▸ hcap), fun h ↦ hi h.2⟩
    apply cap_paths (S := inside G (A \ F)) _ (shore_after_one hc hcut F (by omega) (hsrc hu) (hsrc hw))
    intro i hi
    exact ⟨fun h ↦ hi.1.2 ⟨hi.1.1,h⟩, fun h ↦ hi.2.2 ⟨hi.2.1,h⟩⟩
  · have hpre : capVertex A ⁻¹' D ⊆ A := by
      intro i hi
      by_contra hn
      exact hcap ((capVertex_eq_point.mpr hn) ▸ hi)
    have hsmall : (capVertex A ⁻¹' D).ncard ≤ 2 := by
      have hle := Set.ncard_le_ncard hF
      rw [hinj.ncard_image, show F = capVertex A ⁻¹' D from Set.inter_eq_right.mpr hpre] at hle
      omega
    exact cap_paths (fun _ h ↦ h) (hc (capVertex A ⁻¹' D) hsmall a hu b hw)

private theorem cross_identify {G : Graph v e} {A : Set (Fin v)}
    (hi : InjOn (shoreEnd G A) (cut G A)) {i j : Fin e}
    (hx : i ∈ cut G A) (ht : capVertex A (G.tail i) = capVertex A (G.tail j))
    (hh : capVertex A (G.head i) = capVertex A (G.head j)) : i = j := by
  classical
  have hmem {u w : Fin v} (h : capVertex A u = capVertex A w) : u ∈ A ↔ w ∈ A := by
    rcases capVertex_eq.mp h with rfl | ⟨hu, hw⟩ <;> simp_all
  have ht' := hmem ht
  have hh' := hmem hh
  apply hi hx
  · change ¬ (_ ↔ _)
    exact fun h ↦ hx (ht'.trans (h.trans hh'.symm))
  · by_cases h : G.tail i ∈ A
    · simpa only [shoreEnd, ite_eq_left h, ite_eq_left (ht'.mp h)] using
        (capVertex_eq.mp ht).resolve_right (fun hn ↦ hn.1 h)
    · have h' : G.head i ∈ A := by
        change ¬ (G.tail i ∈ A ↔ G.head i ∈ A) at hx
        tauto
      simpa only [shoreEnd, ite_eq_right h, ite_eq_right (mt ht'.mpr h)] using
        (capVertex_eq.mp hh).resolve_right (fun hn ↦ hn.1 h')

private theorem cross_identify_rev {G : Graph v e} {A : Set (Fin v)}
    (hi : InjOn (shoreEnd G A) (cut G A)) {i j : Fin e}
    (hx : i ∈ cut G A) (ht : capVertex A (G.tail i) = capVertex A (G.head j))
    (hh : capVertex A (G.head i) = capVertex A (G.tail j)) : i = j := by
  classical
  have hmem {u w : Fin v} (h : capVertex A u = capVertex A w) : u ∈ A ↔ w ∈ A := by
    rcases capVertex_eq.mp h with rfl | ⟨hu, hw⟩ <;> simp_all
  have ht' := hmem ht
  have hh' := hmem hh
  have hx' : ¬ (G.tail i ∈ A ↔ G.head i ∈ A) := hx
  apply hi hx
  · exact fun h ↦ hx (ht'.trans (h.symm.trans hh'.symm))
  · by_cases h : G.tail i ∈ A
    · have hn : G.tail j ∉ A := fun h' ↦ hx' (iff_of_true h (hh'.mpr h'))
      simpa only [shoreEnd, ite_eq_left h, ite_eq_right hn] using
        (capVertex_eq.mp ht).resolve_right (fun hn ↦ hn.1 h)
    · have h' : G.head i ∈ A := by tauto
      simpa only [shoreEnd, ite_eq_right h, ite_eq_left (hh'.mp h')] using
        (capVertex_eq.mp hh).resolve_right (fun hn ↦ hn.1 h')

private theorem cap_simple {G : Graph v e} (hs : SimpleGraphDisplay G) {A : Set (Fin v)}
    (hinj : InjOn (shoreEnd G A) (cut G A)) : SimpleGraphDisplay (capGraph G A) := by
  classical
  let f := keptEdge (CapEdges G A)
  have hmem (i) : f i ∈ CapEdges G A := ((sortedIndex (CapEdges G A)).symm i).property
  constructor
  · intro i h
    rcases capVertex_eq.mp h with he | ⟨ht, hh⟩
    · exact hs.1 _ he
    · exact (hmem i).elim ht hh
  · intro i j h
    apply f.injective
    by_cases hx : f i ∈ cut G A
    · rcases h with ⟨ht,hh⟩ | ⟨ht,hh⟩
      · exact cross_identify hinj hx ht hh
      · exact cross_identify_rev hinj hx ht hh
    · have he : G.tail (f i) ∈ A ↔ G.head (f i) ∈ A := Classical.not_not.mp hx
      have ht : G.tail (f i) ∈ A := (hmem i).elim id he.mpr
      have hh := he.mp ht
      apply hs.2
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨(capVertex_eq.mp h₁).resolve_right (fun hn ↦ hn.1 ht),
          (capVertex_eq.mp h₂).resolve_right (fun hn ↦ hn.1 hh)⟩
      · exact Or.inr ⟨(capVertex_eq.mp h₁).resolve_right (fun hn ↦ hn.1 ht),
          (capVertex_eq.mp h₂).resolve_right (fun hn ↦ hn.1 hh)⟩

/-- Geometry of either retained arm, including the cap opposite a singleton shore. -/
private theorem cap_geometry {G : Graph v e} (hv : 4 ≤ v) (hs : SimpleGraphDisplay G)
    (hc : VertexConnected G) {A : Set (Fin v)} (hcut : (cut G A).ncard = 3)
    (ha : 2 ≤ A.ncard) (hb : Aᶜ.Nonempty) :
    4 ≤ Nat.card (CapVertices A) ∧ SimpleGraphDisplay (capGraph G A) ∧
    VertexConnected (capGraph G A) := by
  have hi := shoreEnd_injective hv hs hc hcut ha hb
  have h₃ : 3 ≤ A.ncard := by
    have hle := Set.ncard_le_ncard (show shoreEnd G A '' cut G A ⊆ A by
      rintro _ ⟨i, hi, rfl⟩
      exact shoreEnd_mem hi)
    rwa [hi.ncard_image, hcut] at hle
  exact ⟨by
    classical
    change 4 ≤ Nat.card (Option A)
    change 3 ≤ Nat.card A at h₃
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using Nat.succ_le_succ h₃,
    cap_simple hs hi, cap_vertex_connectivity hc hb hcut⟩

private theorem label_preimage_size {n : ℕ} {T : SumTree} (hl : T.labelling n)
    {b : Bag} (hb : b ∈ T.bags) {l : Link} (hm : l ∈ T.links) (hi : l.incident b.id) :
    (b.label ⁻¹' l.labels).ncard = l.keys.length := by
  have hsub : l.labels ⊆ b.labels := fun a ha ↦
    (hl.2.2.2.2 b hb a (hl.2.2.2.1 l hm a ha)).mpr ⟨l, hm, hi, ha⟩
  rw [Set.ncard_preimage_of_injective_subset_range (hl.1 b hb).1 hsub]
  have he : l.labels = (l.keys.toFinset : Set ℕ) := by ext; simp [Link.labels]
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_flatMap.mp hl.2.2.1).1 l hm)]

private theorem cographic_unique {b : Bag} {v : ℕ} {G : Graph v b.edges} (hG : b.rep = .cographic v G)
    {M N : Matroid (Fin b.edges)} (hm : b.represents M) (hn : b.represents N) : M = N := by
  have hrep {X : Matroid (Fin b.edges)} (hx : b.represents X) :
      X.dual.E = univ ∧ BinaryMatroids.Represents (ratInc G) X.dual :=
    ⟨hx.1, by simpa only [hG] using hx.2⟩
  have he := (BinaryMatroids.exists_column_matroid (ratInc G) univ).unique (hrep hm) (hrep hn)
  simpa only [Matroid.dual_dual] using congrArg Matroid.dual he

private theorem circuit_distinct_classes {b : Bag} {K : Core b} {M : Matroid (Fin b.edges)}
    (h₀ : ∀ i, K.cls i = none ↔ M.IsLoop i)
    (hpar : ∀ i j, K.cls i ≠ none → (K.cls i = K.cls j ↔ i = j ∨ M.IsCircuit {i,j}))
    {P : Set (Fin b.edges)} (hc : M.IsCircuit P) (hcard : P.ncard = 3) :
    (∀ i ∈ P, K.cls i ≠ none) ∧ InjOn K.cls P := by
  have hn (i) (hi : i ∈ P) (h : K.cls i = none) : False := by
    have he := ((h₀ i).mp h).eq_of_isCircuit_mem hc hi
    simp [he] at hcard
  refine ⟨hn, ?_⟩
  intro i hi j hj he
  rcases (hpar i j (hn i hi)).mp he with heq | hp
  · exact heq
  · by_contra hne
    have heq := hc.eq_of_dep_subset hp.dep (Set.insert_subset hi (Set.singleton_subset_iff.mpr hj))
    rw [← heq, Set.ncard_pair hne] at hcard
    contradiction

private theorem projected_cut {b : Bag} {v : ℕ} {G : Graph v b.edges} (hG : b.rep = .cographic v G)
    (hc : G.Connected) (hb : Function.Injective b.label) {M : Matroid (Fin b.edges)}
    (hm : b.represents M) {labels : Set ℕ} (hcir : M.IsCircuit (b.label ⁻¹' labels))
    (hcard : (b.label ⁻¹' labels).ncard = 3) {K : Core b} (hK : K.models) :
    ∃ A, K.projection labels = cut K.graph A ∧ (cut K.graph A).ncard = 3 := by
  classical
  let P := b.label ⁻¹' labels
  have hcut_lower := @Core.cut_lower _ K hK
  change P.ncard = 3 at hcard
  obtain ⟨_, _, _, _, _, ⟨N, hn, h₀, hpar⟩, htens⟩ := hK
  obtain rfl := cographic_unique hG hm hn
  obtain ⟨hnone, hinj⟩ := circuit_distinct_classes h₀ hpar hcir hcard
  have hsome (i : P) : ∃ j, K.cls i = some j := Option.ne_none_iff_exists'.mp (hnone i i.property)
  choose f hf using hsome
  have hfi : Function.Injective f := by
    intro i j he
    exact Subtype.ext (hinj i.property j.property ((hf i).trans (he ▸ (hf j).symm)))
  have hproj : K.projection labels = range f := by
    ext j
    exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, Option.some.inj ((hf ⟨i,hi⟩).symm.trans he)⟩,
      fun ⟨i, he⟩ ↦ ⟨i.val, i.property, he ▸ hf i⟩⟩
  have hpc : (K.projection labels).ncard = 3 := by
    rw [hproj, Set.ncard_range_of_injective hfi]
    exact hcard
  obtain ⟨i₀, hi₀⟩ := (Set.ncard_pos P.toFinite).mp (show 0 < P.ncard by omega)
  have hr : BinaryMatroids.Represents (ratInc G) M.dual := by simpa only [hG] using hm.2
  obtain ⟨D, hD⟩ := cographic_circuit_cut (G.tail i₀) hc hm.1 hr hcir
  change cut G D = P at hD
  obtain ⟨p, hunit, hzero, _⟩ := unit_tension (i := i₀) (hD.symm ▸ hi₀)
  let y (i : Fin b.edges) := signed (b.neg i) (gradient G p i)
  let x := Function.extend b.label y (fun _ ↦ 0)
  have hx (i) : x (b.label i) = y i := hb.extend_apply y _ i
  have hall : b.allows x := by
    simp only [Bag.allows, hG]
    exact ⟨p, fun i ↦ by rw [hx]; cases hb : b.neg i <;> simp [y, hb, signed, gradient]⟩
  obtain ⟨g, hg⟩ := (htens x).mp hall
  let j₀ := f ⟨i₀, hi₀⟩
  have he₀ : K.cls i₀ = some j₀ := hf ⟨i₀, hi₀⟩
  have hy₀ : y i₀ ≠ 0 := by
    change signed (b.neg i₀) (gradient G p i₀) ≠ 0
    rw [hunit]
    cases b.neg i₀ <;> decide
  have hother (i) (hi : i ∉ P) : y i = 0 := by
    have hn := hzero i (hD.symm ▸ hi)
    change signed (b.neg i) (gradient G p i) = 0
    rw [hn]
    cases b.neg i <;> decide
  have hnon : g (K.graph.head j₀) ≠ g (K.graph.tail j₀) := by
    intro he
    have h := hg j₀
    rw [he, sub_self, Finset.sum_eq_single i₀] at h
    · rw [ite_eq_left he₀, hx] at h
      cases hb : K.neg i₀ <;> simp_all [signed]
    · intro i _ hne
      by_cases hp : i ∈ P
      · have hd : K.cls i ≠ some j₀ := fun h ↦ hne (hinj hp hi₀ (h.trans he₀.symm))
        simp [hd]
      · simp [hx, hother i hp, signed]
    · simp
  let A := {v' | g v' = g (K.graph.tail j₀)}
  have hA : A.Nonempty := ⟨_, rfl⟩
  have hAc : Aᶜ.Nonempty := ⟨_, hnon⟩
  have hsub : cut K.graph A ⊆ K.projection labels := by
    intro j hj
    by_contra hn
    have hh := hg j
    have hgz : g (K.graph.head j) = g (K.graph.tail j) := by
      apply sub_eq_zero.mp
      rw [← hh]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : K.cls i = some j
      · have hoff : i ∉ P := fun hi ↦ hn ⟨i, hi, h⟩
        simp [hx, hother i hoff, signed]
      · simp [h]
    exact hj (show (g (K.graph.tail j) = _) ↔ (g (K.graph.head j) = _) by rw [hgz])
  have hmin := hcut_lower hA hAc
  have heq := Set.eq_of_subset_of_ncard_le hsub (hpc ▸ hmin)
  exact ⟨A, heq.symm, heq ▸ hpc⟩

theorem triangle_projects_to_cut {n : ℕ} {T : SumTree} (hp : T.proper n) (hT : T.inputPromise)
    {b : Bag} (hb : b ∈ T.bags) (hcg : b.isCographic) {l : Link} (hl : l ∈ T.links)
    (hi : l.incident b.id) (h₃ : l.keys.length = 3) {K : Core b} (hk : K.models) :
    ∃ A, K.projection l.labels = cut K.graph A ∧ (cut K.graph A).ncard = 3 := by
  obtain ⟨v,G,hG,hgc,_,_⟩ := hT b hb ⟨hcg, l, hl, hi, h₃⟩
  obtain ⟨M, hm, hend⟩ := hp.2.2.1 b hb
  have hcir := hend l hl hi
  simp only [ProperEnd, h₃] at hcir
  exact projected_cut hG hgc (hp.2.1.1 b hb).1 hm hcir.2.1
    ((label_preimage_size hp.2.1 hb hl hi).trans h₃) hk

/-! ### Lifting binary class sums -/

private def classSum {b : Bag} {R : Type} [CommRing R] (K : Core b) (y : Fin b.edges → R)
    (j : Fin K.edges) := ∑ i, if K.cls i = some j then signed (K.neg i) (y i) else 0

private theorem signed_twice {R : Type} [AddGroup R] (s : Bool) (x : R) :
    signed s (signed s x) = x := by cases s <;> simp [signed]

private theorem cast_signed {R : Type} [CommRing R] (s : Bool) (x : ℤ) :
    ((signed s x : ℤ) : R) = signed s (x : R) := by cases s <;> simp [signed]

private theorem classSum_cast {b : Bag} (R : Type) [CommRing R] (K : Core b) (y : Fin b.edges → ℤ)
    (j : Fin K.edges) : ((classSum K y j : ℤ) : R) = classSum K (fun i ↦ (y i : R)) j := by
  classical
  simp only [classSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h <;> simp [cast_signed]

private theorem classSum_add {b : Bag} {R : Type} [CommRing R] (K : Core b)
    (a b' : Fin b.edges → R) (j : Fin K.edges) :
    classSum K (a + b') j = classSum K a j + classSum K b' j := by
  unfold classSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> cases he : K.neg i <;> simp [signed, add_comm]

/-- Give one representative per class an arbitrary correction to the class
sum. Every occurrence receives an integral linear combination of corrections. -/
private theorem class_correction {b : Bag} (K : Core b) (rep : Fin K.edges → Fin b.edges)
    (hrep : ∀ j, K.cls (rep j) = some j) (d : Fin K.edges → ℤ) :
    let correction i := ∑ j, if i = rep j then signed (K.neg i) (d j) else 0
    ∀ j, classSum K correction j = d j := by
  classical
  intro corr j
  have hinj : Function.Injective rep := fun i j h ↦ Option.some.inj ((hrep i).symm.trans (h ▸ hrep j))
  unfold classSum
  rw [Finset.sum_eq_single (rep j)]
  · rw [ite_eq_left (hrep j)]
    have he : corr (rep j) = signed (K.neg (rep j)) (d j) := by
      change (∑ k, if rep j = rep k then _ else _) = _
      simp only [hinj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [he, signed_twice]
  · intro k _ hne
    by_cases hk : K.cls k = some j
    · have hz : corr k = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hi : k ≠ rep i := by
          rintro rfl
          exact hne (congrArg rep (Option.some.inj ((hrep i).symm.trans hk)))
        simp [hi]
      simp [hz, signed]
    · simp [hk]
  · simp

private theorem model_on_edges {b : Bag} {G : Graph v b.edges} (hG : b.rep = .cographic v G)
    {K : Core b} (hk : K.models) (hinj : Function.Injective b.label) (y : Fin b.edges → ℤ) :
    (∃ p : Fin v → ℤ, ∀ i, signed (b.neg i) (y i) = gradient G p i) ↔
    ∃ g : Fin K.verts → ℤ, ∀ j, classSum K y j = gradient K.graph g j := by
  let x := Function.extend b.label y (fun _ ↦ 0)
  have hx (i) : x (b.label i) = y i := hinj.extend_apply y _ i
  simpa only [Bag.allows, hG, hx, classSum, gradient] using hk.2.2.2.2.2.2 x

private abbrev F₂ := ZMod 2
private def liftResidue (a : F₂) : ℤ := a.val

@[simp] private theorem cast_liftResidue (a : F₂) : (liftResidue a : F₂) = a := by
  simp [liftResidue]

/-- An integral model also describes the reduced cut lattice exactly.  The
representative of each class absorbs the even discrepancy in lifting its sum. -/
theorem Core.binary_model {b : Bag} {K : Core b} (hk : K.models) (hinj : Function.Injective b.label)
    (x : ℕ → F₂) : b.allows x ↔ ∃ g : Fin K.verts → F₂, ∀ j,
    classSum K (fun i ↦ x (b.label i)) j = gradient K.graph g j := by
  classical
  have hc := hk.1
  cases hG : b.rep with
  | matrix r A => simp [Bag.isCographic, hG] at hc
  | graphic v G => simp [Bag.isCographic, hG] at hc
  | cographic v G =>
    simp only [Bag.allows, hG]
    constructor
    · rintro ⟨p, hp⟩
      let P := liftResidue ∘ p
      let y i := signed (b.neg i) (gradient G P i)
      have hy (i) : (y i : F₂) = x (b.label i) := by
        simp only [y, gradient, P, Function.comp_apply, cast_signed, Int.cast_sub, cast_liftResidue,
          ← hp, signed_twice]
      obtain ⟨g, hg⟩ := (model_on_edges hG hk hinj y).mp ⟨P, fun i ↦ signed_twice _ _⟩
      refine ⟨fun w ↦ (g w : F₂), fun j ↦ ?_⟩
      simpa only [classSum_cast, hy, gradient, Int.cast_sub] using congrArg (Int.cast : ℤ → F₂) (hg j)
    · rintro ⟨g, hg⟩
      let Q := liftResidue ∘ g
      let y i := liftResidue (x (b.label i))
      let d j := gradient K.graph Q j - classSum K y j
      have hd (j) : (d j : F₂) = 0 := by
        simp only [d, gradient, Q, Function.comp_apply, Int.cast_sub, cast_liftResidue,
          classSum_cast, y, hg, sub_self]
      choose rep hrep using hk.2.2.2.2.1
      let corr (i : Fin b.edges) := ∑ j, if i = rep j then signed (K.neg i) (d j) else 0
      have hsum := class_correction K rep hrep d
      have hz (i) : (corr i : F₂) = 0 := by
        simp only [corr, Int.cast_sum]
        apply Finset.sum_eq_zero
        intro j _
        split_ifs <;> simp [hd, signed]
      have hfit (j) : classSum K (y + corr) j = gradient K.graph Q j := by
        rw [classSum_add, show classSum K corr j = d j from hsum j]
        simp [d]
      obtain ⟨p, hp⟩ := (model_on_edges hG hk hinj (y + corr)).mpr ⟨Q, hfit⟩
      refine ⟨fun w ↦ (p w : F₂), fun i ↦ ?_⟩
      simpa only [Pi.add_apply, cast_signed, Int.cast_add, y, cast_liftResidue, hz, add_zero,
        gradient, Int.cast_sub] using congrArg (Int.cast : ℤ → F₂) (hp i)

/-! ### Tracking old physical bipartitions -/

private theorem joined_map_links {ls ks : List Link} (f : ℕ → ℕ)
    (hedge : ∀ l ∈ ls, joined ks (f l.left) (f l.right)) {a b} (hj : joined ls a b) :
    joined ks (f a) (f b) := by
  induction hj with
  | rel _ _ h => obtain ⟨l, hl, rfl, rfl⟩ := h; exact hedge l hl
  | refl => exact .refl _
  | symm _ _ _ ih => exact joined_rev ih
  | trans _ _ _ _ _ ih ij => exact joined_cat ih ij

private theorem joined_mono_links {ls ks : List Link} (hsub : ∀ l ∈ ls, l ∈ ks) {a b} (hj : joined ls a b) :
    joined ks a b := joined_map_links id (fun l hl ↦ joined_link (hsub l hl)) hj

private theorem rerouted_member {old new : List Bag} {ls ks : List Link}
    (hp : List.Forall₂ (reroutes old new) ls ks) {l : Link} (hl : l ∈ ls) :
    ∃ k ∈ ks, reroutes old new l k := by
  induction hp with
  | nil => simp at hl
  | cons h _ ih =>
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨k,hk,h⟩ := ih hmem
      exact ⟨k,List.mem_cons_of_mem _ hk,h⟩

private def Tracked (n : ℕ) (T U : SumTree) (l : Link) : Prop :=
  ∃ k ∈ U.links, k.id = l.id ∧ k.keys = l.keys ∧ U.leftShore k n = T.leftShore l n

private theorem patch_tracks {n : ℕ} {T U : SumTree} {old new : List Bag} {removed added : List Link}
    (hp : Patch n T U old new removed added) (ht : T.topology) (hl : T.labelling n)
    (hi : InternalEnds old removed) (hub : ℕ) (hhub : ∀ d ∈ new.map Bag.id, joined added hub d)
    {l : Link} (hlT : l ∈ T.links) (hkeep : l ∉ removed) : Tracked n T U l := by
  classical
  obtain ⟨hu, hlu, ⟨kept, hbo, hbn⟩, ⟨ls,ks,hls,hks,hpairs⟩, hbdy, _⟩ := hp
  obtain ⟨k, hk, hroute⟩ := rerouted_member hpairs ((List.mem_append.mp (hls.mem_iff.mp hlT)).resolve_left hkeep)
  have hkU := hks.mem_iff.mpr (List.mem_append_right _ hk)
  have hadd {a} (ha : a ∈ added) : a ∈ without U.links k := by
    refine List.mem_filter.mpr ⟨hks.mem_iff.mpr (List.mem_append_left _ ha), ?_⟩
    have hn := (hks.map Link.id).nodup_iff.mp hu.2.2.1
    rw [List.map_append] at hn
    have hne : a.id ≠ k.id := fun h ↦ (List.nodup_append'.mp hn).2.2
      (List.mem_map_of_mem ha) (h.symm ▸ (List.mem_map_of_mem (f := Link.id) hk))
    simpa using hne
  let f a := if a ∈ old.map Bag.id then hub else a
  have link_end {a d} (h : if a ∈ old.map Bag.id then d ∈ new.map Bag.id else d = a) :
      joined (without U.links k) (f a) d := by
    by_cases ha : a ∈ old.map Bag.id
    · simpa only [f, ite_eq_left ha] using joined_mono_links (fun _ hi ↦ hadd hi)
        (hhub d (by simpa only [ite_eq_left ha] using h))
    · have hd : d = a := by simpa only [ite_eq_right ha] using h
      simp only [f, ite_eq_right ha, hd]
      exact joined_self _ _
  have lift_edge (m) (hm : m ∈ without T.links l) : joined (without U.links k) (f m.left) (f m.right) := by
    obtain ⟨hmt, hne⟩ := List.mem_filter.mp hm
    rcases List.mem_append.mp (hls.mem_iff.mp hmt) with hr | hsur
    · simp only [f, ite_eq_left (hi m hr).1, ite_eq_left (hi m hr).2]
      exact joined_self _ _
    · obtain ⟨a, ha, har⟩ := rerouted_member hpairs hsur
      have hmem : a ∈ without U.links k := List.mem_filter.mpr
        ⟨hks.mem_iff.mpr (List.mem_append_right _ ha), by simpa only [har.1, hroute.1] using hne⟩
      exact joined_cat (link_end har.2.2.1) (joined_cat (joined_link hmem) (joined_rev (link_end har.2.2.2)))
  have phys {i : Fin n} {b c : Bag} (hb : b ∈ T.bags) (hbi : i.val ∈ b.labels)
      (hc : c ∈ U.bags) (hci : i.val ∈ c.labels) : joined (without U.links k) (f b.id) c.id := by
    rcases List.mem_append.mp (hbo.mem_iff.mp hb) with hold | hkept
    · have hx : i.val ∈ patchLabels old \ linkLabels removed := by
        refine ⟨⟨b, hold, hbi⟩, ?_⟩
        rintro ⟨m, hm, hi'⟩
        exact i.isLt.not_ge (hl.2.2.2.1 m (hls.mem_iff.mpr (List.mem_append_left _ hm)) _ hi')
      rw [hbdy] at hx
      obtain ⟨d, hd, hdi⟩ := hx.1
      have he : c = d := (hlu.2.1 i).unique ⟨hc, hci⟩ ⟨hbn.mem_iff.mpr (List.mem_append_left _ hd), hdi⟩
      apply link_end
      simp only [he, ite_eq_left (List.mem_map_of_mem (f := Bag.id) hold)]
      exact List.mem_map_of_mem hd
    · have hn := (hbo.map Bag.id).nodup_iff.mp ht.2.1
      rw [List.map_append] at hn
      have hnot : b.id ∉ old.map Bag.id := fun h ↦ (List.nodup_append'.mp hn).2.2 h
        (List.mem_map_of_mem hkept)
      have hsame : c = b := (hlu.2.1 i).unique ⟨hc, hci⟩
        ⟨hbn.mem_iff.mpr (List.mem_append_right _ hkept), hbi⟩
      apply link_end
      simp [hnot, hsame]
  refine ⟨k, hkU, hroute.1, hroute.2.1, ?_⟩
  ext i
  obtain ⟨b, ⟨hb, hbi⟩, _⟩ := hl.2.1 i
  obtain ⟨c, ⟨hc, hci⟩, _⟩ := hlu.2.1 i
  have hx := phys hb hbi hc hci
  have him {a d} (had : joined (without U.links k) (f a) d) (h : joined (without T.links l) a b.id) :
      joined (without U.links k) d c.id := joined_cat (joined_rev had) (joined_cat (joined_map_links f lift_edge h) hx)
  constructor
  · rintro ⟨c', hc', hci', hjoin⟩
    have he : c' = c := (hlu.2.1 i).unique ⟨hc',hci'⟩ ⟨hc,hci⟩
    subst c'
    rcases side_cases ht hlT (List.mem_map_of_mem hb) with h | h
    · exact ⟨b, hb, hbi, h⟩
    · exact ((hu.2.2.2.1 k hkU).2.2
        (joined_cat hjoin (joined_rev (him (link_end hroute.2.2.2) h)))).elim
  · rintro ⟨b', hb', hbi', hjoin⟩
    have he : b' = b := (hl.2.1 i).unique ⟨hb',hbi'⟩ ⟨hb,hbi⟩
    subst b'
    exact ⟨c, hc, hci, him (link_end hroute.2.2.1) hjoin⟩

private theorem middle_hub {m : Bag} {arms : List Arm}
    (hs : ∀ a ∈ arms, sameEnds a.link.left a.link.right a.bag.id m.id)
    (d) (hd : d ∈ (m :: arms.map Arm.bag).map Bag.id) : joined (arms.map Arm.link) m.id d := by
  simp only [List.map_cons, List.mem_cons, List.mem_map] at hd
  rcases hd with rfl | ⟨b, ⟨a,ha,rfl⟩,rfl⟩
  · exact joined_self _ _
  · have hj := joined_link (List.mem_map_of_mem (f := Arm.link) ha)
    rcases hs a ha with ⟨ht,hh⟩ | ⟨ht,hh⟩ <;> rw [ht,hh] at hj
    · exact joined_rev hj
    · exact hj

theorem History.oldLinks {n s j : ℕ} {T U : SumTree} {seen : ℕ → SumTree → Prop}
    (h : History n T seen U s j) (ht : T.topology) (hl : T.labelling n) : OldLinks n T U := by
  have update {V W : SumTree} (hv : OldLinks n T V)
      (hw : ∀ l ∈ T.links, ∀ k ∈ V.links, k.id = l.id → Tracked n V W k) : OldLinks n T W := by
    intro l hm
    obtain ⟨k,hk,h₁,h₂,h₃⟩ := hv l hm
    obtain ⟨d,hd,h₁',h₂',h₃'⟩ := hw l hm k hk h₁
    exact ⟨d,hd,h₁'.trans h₁,h₂'.trans h₂,h₃'.trans h₃⟩
  induction h with
  | start => exact fun l hl ↦ ⟨l,hl,rfl,rfl,rfl⟩
  | display hist h _ _ ih =>
    obtain ⟨b,c,_,_,hp⟩ := h
    obtain ⟨ht',hl',_⟩ := hist.gluing ht hl
    apply update ih
    intro l hm k hk _
    apply patch_tracks hp ht' hl' (internal_nil _) c.id _ hk (by simp)
    simp [joined_self]
  | split hist h _ _ ih =>
    obtain ⟨b,m,arms,K,A,_,_,_,hcase,_,hp⟩ := h
    obtain ⟨ht',hl',_⟩ := hist.gluing ht hl
    apply update ih
    intro l hm k hk _
    apply patch_tracks hp ht' hl' (internal_nil _) m.id (middle_hub ?_) hk (by simp)
    rcases hcase with ⟨_,_,a,d,rfl,ha,hd⟩ | ⟨_,_,d,rfl,hd⟩
    · simpa using And.intro (arm_ends ha) (arm_ends hd)
    · simpa using arm_ends hd
  | absorb hist h _ _ ih =>
    obtain ⟨b,m,c,d,hfresh,_,hends,_,_,hp⟩ := h
    obtain ⟨ht',hl',_⟩ := hist.gluing ht hl
    apply update ih
    intro l hm k hk hid
    have hnd : k ∉ [d] := by
      intro hd
      have he : k = d := List.mem_singleton.mp hd
      subst d
      exact hfresh (hid.symm ▸ List.mem_map_of_mem (f := Link.id) hm)
    apply patch_tracks hp ht' hl' _ c.id (by simp [joined_self]) hk hnd
    rcases hends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [InternalEnds, h₁, h₂]

theorem History.decomposes {n r k j : ℕ} {T U : SumTree} {seen : ℕ → SumTree → Prop}
    {A : Polyhedra.Mat ℤ r n} {M : Matroid (Fin n)}
    (h : History n T seen U k j) (hd : T.decomposes A M) (hp : U.proper n) :
    U.decomposes A M := by
  obtain ⟨ht, hl, hz, hf⟩ := h.gluing hd.1.1 hd.1.2.1
  exact ⟨hp, SumTree.laminar_of_topology ht hl,
    fun z ↦ (hz z).symm.trans (hd.2.2.1 z),
    fun C ↦ (hf _).symm.trans (hd.2.2.2 C)⟩

theorem History.refinement {n k j : ℕ} {T U : SumTree} {seen : ℕ → SumTree → Prop}
    (h : History n T seen U k j) (ht : T.topology) (hl : T.labelling n)
    (hs : StarOutput T U) (hi : T.triangleIncidences = 0 → U = T) (hc : k ≤ T.triangleIncidences) :
    Refinement n T U seen :=
  ⟨hs, h.oldLinks ht hl, hi, k, hc, ⟨j,h⟩, h.size_bounds ht hl⟩

/-! ### Signed series expansions and free pendant edges -/

private abbrev PathVertex (v : ℕ) {e : ℕ} (extra : Fin e → ℕ) :=
  Fin v ⊕ (Σ j, Fin (extra j))

private abbrev PathSlot {e : ℕ} (extra : Fin e → ℕ) := Σ j, Fin (extra j + 1)

private def pathNode (G : Graph v e) (extra : Fin e → ℕ) (j : Fin e)
    (k : Fin (extra j + 2)) : PathVertex v extra :=
  if h : k.val = 0 then .inl (G.tail j)
  else if h' : k.val = extra j + 1 then .inl (G.head j)
  else .inr ⟨j, ⟨k.val - 1, by have := k.isLt; omega⟩⟩

private def pathSrc (G : Graph v e) (extra : Fin e → ℕ) (free : ℕ)
    (anchor : PathVertex v extra) : PathSlot extra ⊕ Fin free → PathVertex v extra ⊕ Fin free
  | .inl ⟨j,k⟩ => .inl (pathNode G extra j k.castSucc)
  | .inr _ => .inl anchor

private def pathDst (G : Graph v e) (extra : Fin e → ℕ) (free : ℕ) :
    PathSlot extra ⊕ Fin free → PathVertex v extra ⊕ Fin free
  | .inl ⟨j,k⟩ => .inl (pathNode G extra j k.succ)
  | .inr k => .inr k

private def pathPrefix {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) (k : ℕ) : R :=
  ∑ i : Fin q, if i.val < k then y i else 0

private theorem pathPrefix_zero {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) :
    pathPrefix y 0 = 0 := by simp [pathPrefix]

private theorem pathPrefix_end {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) :
    pathPrefix y q = ∑ i, y i := by simp [pathPrefix]

private theorem pathPrefix_succ {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) (k : Fin q) :
    pathPrefix y (k.val+1) = pathPrefix y k.val + y k := by
  have he (i : Fin q) : (if i.val < k.val + 1 then y i else 0) =
      (if i.val < k.val then y i else 0) + (if i = k then y i else 0) := by
    by_cases h : i = k
    · simp [h]
    · have hn : i.val ≠ k.val := fun he ↦ h (Fin.ext he)
      have hlt : i.val < k.val + 1 ↔ i.val < k.val := by omega
      simp [hlt, h]
  simp only [pathPrefix, he, Finset.sum_add_distrib]
  simp

private theorem path_telescope {q : ℕ} {R : Type} [CommRing R] (p : Fin (q+1) → R)
    (y : Fin q → R) (h : ∀ i, y i = p i.succ - p i.castSucc) :
    ∑ i, y i = p (Fin.last q) - p 0 := by
  have hh (k : Fin (q+1)) : pathPrefix y k.val = p k - p 0 := by
    induction k using Fin.induction with
    | zero => simp [pathPrefix_zero]
    | succ k ih =>
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, pathPrefix_succ, ih, h]
      abel
  simpa only [Fin.val_last, pathPrefix_end] using hh (Fin.last q)

private def pathPot {R : Type} [CommRing R] (G : Graph v e) (extra : Fin e → ℕ)
    (g : Fin v → R) (y : PathSlot extra → R) : PathVertex v extra → R
  | .inl u => g u
  | .inr ⟨j,k⟩ => g (G.tail j) + pathPrefix (fun i ↦ y ⟨j,i⟩) (k.val+1)

private theorem pathPot_node {R : Type} [CommRing R] (G : Graph v e) (extra : Fin e → ℕ)
    (g : Fin v → R) (y : PathSlot extra → R)
    (hg : ∀ j, ∑ i, y ⟨j,i⟩ = g (G.head j) - g (G.tail j))
    (j) (k : Fin (extra j+2)) :
    pathPot G extra g y (pathNode G extra j k) =
      g (G.tail j) + pathPrefix (fun i ↦ y ⟨j,i⟩) k.val := by
  by_cases h : k.val = 0
  · simp [pathNode, h, pathPot, pathPrefix_zero]
  by_cases h' : k.val = extra j + 1
  · simp [pathNode, h', pathPot, pathPrefix_end, hg]
  simp only [pathNode, dite_eq_right h, dite_eq_right h', pathPot]
  congr 2
  omega

/-- Integrating an ordered list on each edge gives every integer or binary
tension of the subdivision. Attaching the additional leaves imposes no
condition on their coordinates. -/
private theorem path_potentials {R : Type} [CommRing R] (G : Graph v e) (extra : Fin e → ℕ)
    (free : ℕ) (a : PathVertex v extra) (y : PathSlot extra ⊕ Fin free → R) :
    (∃ p : PathVertex v extra ⊕ Fin free → R, ∀ i, y i = p (pathDst G extra free i) - p (pathSrc G extra free a i)) ↔
      ∃ g : Fin v → R, ∀ j, ∑ i, y (.inl ⟨j,i⟩) = g (G.head j) - g (G.tail j) := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun u ↦ p (.inl (.inl u)), fun j ↦ ?_⟩
    have hh := path_telescope (fun k ↦ p (.inl (pathNode G extra j k)))
      (fun i ↦ y (.inl ⟨j,i⟩)) (fun i ↦ hp (.inl ⟨j,i⟩))
    simpa [pathNode] using hh
  · rintro ⟨g,hg⟩
    let P := pathPot G extra g (fun i ↦ y (.inl i))
    refine ⟨Sum.elim P (fun k ↦ P a + y (.inr k)), ?_⟩
    rintro (⟨j,k⟩ | k)
    · simp only [pathDst, pathSrc, Sum.elim_inl, P, pathPot_node G extra g (fun i ↦ y (.inl i)) hg,
        Fin.val_succ, Fin.val_castSucc, pathPrefix_succ]
      abel
    · simp [pathDst, pathSrc]

private theorem pathNode_adjacent {G : Graph v e} (hl : Loopless G) (extra : Fin e → ℕ)
    (j) (k : Fin (extra j+1)) : pathNode G extra j k.castSucc ≠ pathNode G extra j k.succ := by
  have hk := k.isLt
  have hlt : k.val ≠ extra j+1 := by omega
  simp only [pathNode, Fin.val_castSucc, Fin.val_succ, dite_eq_right hlt, Nat.add_one_ne_zero,
    dite_false]
  split <;> split <;> simp_all [hl j]
  omega

/-- The ordering is an explicit bijection from the occurrence IDs to the
chain positions and the free slots. Each arc may be reversed independently. -/
private structure Expansion (v e m : ℕ) where
  extra : Fin e → ℕ
  free : ℕ
  slot : Fin m ≃ PathSlot extra ⊕ Fin free
  anchor : PathVertex v extra
  flip : Fin m → Bool

private abbrev Expansion.V {m : ℕ} (E : Expansion v e m) := PathVertex v E.extra ⊕ Fin E.free
private noncomputable def Expansion.vertexKey {m : ℕ} (E : Expansion v e m) : E.V → ℕ
  | .inl (.inl u) => u.val
  | .inl (.inr ⟨j,k⟩) => v+(E.slot.symm (.inl ⟨j,k.succ⟩)).val
  | .inr k => v+(E.slot.symm (.inr k)).val

private theorem Expansion.vertexKey_inj {m : ℕ} (E : Expansion v e m) : Function.Injective E.vertexKey := by
  rintro ((u | ⟨j,k⟩) | t) ((w | ⟨a,b⟩) | s) eq
  · exact congrArg (fun z ↦ Sum.inl (Sum.inl z)) (Fin.ext eq)
  all_goals simp only [Expansion.vertexKey,Nat.add_left_cancel_iff,Fin.val_inj,Equiv.apply_eq_iff_eq] at eq
  all_goals first | omega | contradiction | exact congrArg Sum.inr (Sum.inr.inj eq) | skip
  · have he := Sum.inl.inj eq
    obtain rfl := congrArg Sigma.fst he
    have hk := sigma_mk_injective he
    exact congrArg (fun k ↦ Sum.inl (Sum.inr (Sigma.mk j k))) (Fin.succ_injective _ hk)

private noncomputable abbrev Expansion.number {m : ℕ} (E : Expansion v e m) := dense E.vertexKey E.vertexKey_inj

private def Expansion.cls {m : ℕ} (E : Expansion v e m) (i : Fin m) : Option (Fin e) :=
  match E.slot i with | .inl z => some z.1 | .inr _ => none

private def Expansion.occ {m : ℕ} (E : Expansion v e m) (j : Fin e) (k : Fin (E.extra j+1)) :=
  E.slot.symm (.inl ⟨j,k⟩)

private noncomputable def Expansion.graph {m : ℕ} (E : Expansion v e m) (G : Graph v e) :
    Graph (Nat.card E.V) m :=
  let src i := pathSrc G E.extra E.free E.anchor (E.slot i)
  let dst i := pathDst G E.extra E.free (E.slot i)
  ⟨fun i ↦ E.number (if E.flip i then dst i else src i),
   fun i ↦ E.number (if E.flip i then src i else dst i)⟩

private theorem Expansion.loopless {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (hg : Loopless G) : Loopless (E.graph G) := by
  intro i
  have hne : pathSrc G E.extra E.free E.anchor (E.slot i) ≠ pathDst G E.extra E.free (E.slot i) := by
    cases E.slot i with
    | inl z => exact fun he ↦ pathNode_adjacent hg E.extra z.1 z.2 (Sum.inl.inj he)
    | inr k => simp [pathSrc,pathDst]
  cases hf : E.flip i <;> simp only [graph, hf, Bool.false_eq_true, ite_false, ite_true,
    E.number.injective.eq_iff] <;> first | exact E.number.injective.ne hne | exact E.number.injective.ne hne.symm

private theorem Expansion.tension {m : ℕ} {R : Type} [CommRing R] (E : Expansion v e m)
    (G : Graph v e) (x : Fin m → R) :
    (∃ p, x = gradient (E.graph G) p) ↔ ∃ g : Fin v → R, ∀ j,
      ∑ k, signed (E.flip (E.occ j k)) (x (E.occ j k)) = gradient G g j := by
  let y i := signed (E.flip (E.slot.symm i)) (x (E.slot.symm i))
  refine Iff.trans ?_ (path_potentials G E.extra E.free E.anchor y)
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨p ∘ E.number, fun i ↦ ?_⟩
    cases hf : E.flip (E.slot.symm i) <;>
      simp [y, hf, gradient, graph, signed]
  · rintro ⟨p,hp⟩
    refine ⟨p ∘ E.number.symm, funext fun i ↦ ?_⟩
    have hh := hp (E.slot i)
    cases hf : E.flip i <;> simp [y, hf, gradient, graph, signed] at hh ⊢ <;> grind

private theorem Expansion.edge_path {m : ℕ} (E : Expansion v e m) (G : Graph v e) (s) :
    (E.graph G).joined univ
      (E.number (pathSrc G E.extra E.free E.anchor s)) (E.number (pathDst G E.extra E.free s)) := by
  have h : (E.graph G).joined univ ((E.graph G).tail (E.slot.symm s)) ((E.graph G).head (E.slot.symm s)) :=
    .rel _ _ ⟨E.slot.symm s, mem_univ _, rfl, rfl⟩
  cases hf : E.flip (E.slot.symm s) <;> simp [graph, hf] at h
  · exact h
  · exact .symm _ _ h

private theorem Expansion.connected {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (root : Fin v) (hc : G.Connected) : (E.graph G).Connected := by
  let base (x : Fin v) := E.number (.inl (.inl x))
  have walk (j) (k : Fin (E.extra j + 2)) : (E.graph G).joined univ (base (G.tail j))
      (E.number (.inl (pathNode G E.extra j k))) := by
    induction k using Fin.induction with
    | zero => simp [pathNode,base]; exact .refl _
    | succ k ih => exact .trans _ _ _ ih (E.edge_path G (.inl ⟨j,k⟩))
  have orig (a b) : (E.graph G).joined univ (base a) (base b) := by
    apply joined_hom base _ (hc a b)
    intro j _
    simpa [base, pathNode] using walk j (Fin.last (E.extra j+1))
  have toBase (x : PathVertex v E.extra) : (E.graph G).joined univ (base root) (E.number (.inl x)) := by
    rcases x with u | ⟨j,k⟩
    · exact orig _ _
    · refine Relation.EqvGen.trans _ _ _ (orig root (G.tail j)) ?_
      change (E.graph G).joined univ (base (G.tail j)) _
      let t : Fin (E.extra j+2) := ⟨k.val+1, by have := k.isLt; omega⟩
      have hn : k.val ≠ E.extra j := k.isLt.ne
      simpa [pathNode, t, hn] using walk j t
  have toAny (x : E.V) : (E.graph G).joined univ (base root) (E.number x) := by
    rcases x with u | k
    · exact toBase _
    · exact .trans _ _ _ (toBase E.anchor) (E.edge_path G (.inr k))
  intro a b
  obtain ⟨x,rfl⟩ := E.number.surjective a
  obtain ⟨y,rfl⟩ := E.number.surjective b
  exact .trans _ _ _ (.symm _ _ (toAny x)) (toAny y)

private def totals {m : ℕ} {R : Type} [CommRing R] (c : Fin m → Option (Fin e))
    (y : Fin m → R) (j : Fin e) := ∑ i, if c i = some j then y i else 0

private theorem Expansion.totals_eq {m : ℕ} {R : Type} [CommRing R] (E : Expansion v e m)
    (y : Fin m → R) (j : Fin e) :
    totals E.cls y j = ∑ k, y (E.occ j k) := by
  classical
  rw [totals, ← E.slot.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [cls, Equiv.apply_symm_apply, reduceCtorEq, ite_false, Finset.sum_const_zero,
    add_zero, Option.some.injEq]
  rw [Finset.sum_eq_single j]
  · simp [occ]
  · intro k _ h
    simp [h]
  · simp

private theorem Expansion.unsigned_tension {m : ℕ} {R : Type} [CommRing R] (E : Expansion v e m)
    (G : Graph v e) (y : Fin m → R) :
    (∃ p, ∀ i, signed (E.flip i) (y i) = gradient (E.graph G) p i) ↔
    ∃ g : Fin v → R, ∀ j, totals E.cls y j = gradient G g j := by
  simp only [← funext_iff, E.tension G, signed_twice, E.totals_eq]
  
private theorem dep_iff_supported {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (S : Set (Fin e)) :
    M.Dep S ↔ ∃ p : Fin v → ℤ, (∃ i, gradient G p i ≠ 0) ∧ ∀ i ∉ S, gradient G p i = 0 := by
  classical
  rw [cographic_dep_iff_cut u hc hE hr]
  constructor
  · rintro ⟨A,⟨i,hi⟩,hsub⟩
    obtain ⟨p, hone, hzero, _⟩ := unit_tension hi
    exact ⟨p,⟨i,by simp [hone]⟩,fun k hk ↦ hzero k (mt (@hsub k) hk)⟩
  · rintro ⟨p,⟨i,hi⟩,hp⟩
    let A := {w | p w = p (G.tail i)}
    have hine : p (G.head i) ≠ p (G.tail i) := sub_ne_zero.mp hi
    refine ⟨A,⟨i,fun h ↦ hine (h.mp rfl)⟩,fun k hk ↦ ?_⟩
    by_contra h
    have he : p (G.head k) = p (G.tail k) := sub_eq_zero.mp (hp k h)
    exact hk (show (p (G.tail k) = _) ↔ (p (G.head k) = _) by rw [he])

private theorem small_gradient {R : Type} [CommRing R] {G : Graph v e}
    (hc : ∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard)
    {S : Set (Fin e)} (hs : S.ncard ≤ 2) (g : Fin v → R) (hz : ∀ i ∉ S, gradient G g i = 0) :
    ∀ i, gradient G g i = 0 := by
  classical
  intro i
  by_contra h
  let A := {w | g w = g (G.tail i)}
  have hne : g (G.head i) ≠ g (G.tail i) := sub_ne_zero.mp h
  have hsub : cut G A ⊆ S := by
    intro k hk
    by_contra h
    have he : g (G.head k) = g (G.tail k) := sub_eq_zero.mp (hz k h)
    exact hk (show (g (G.tail k) = _) ↔ (g (G.head k) = _) by rw [he])
  have h₁ := hc A ⟨_,rfl⟩ ⟨_,hne⟩
  have h₂ := Set.ncard_le_ncard hsub
  omega

private theorem Expansion.small_dep {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (hcut : ∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard)
    (u : Fin (Nat.card E.V)) (hc : (E.graph G).Connected)
    {M : Matroid (Fin m)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc (E.graph G)) M.dual)
    (S : Set (Fin m)) (hs : S.ncard ≤ 2) :
    M.Dep S ↔ ∃ y : Fin m → ℤ, (∃ i, y i ≠ 0) ∧ (∀ i ∉ S, y i = 0) ∧ ∀ j, totals E.cls y j = 0 := by
  rw [dep_iff_supported u hc hE hr]
  constructor
  · rintro ⟨p,⟨i,hi⟩,hp⟩
    let y k := signed (E.flip k) (gradient (E.graph G) p k)
    have hy (k) (hk : k ∉ S) : y k = 0 := by simp only [y, hp k hk, signed, neg_zero, ite_self]
    obtain ⟨g,hg⟩ := (E.unsigned_tension G y).mp ⟨p,fun k ↦ signed_twice _ _⟩
    let W := some ⁻¹' (E.cls '' S)
    have hw : W.ncard ≤ 2 := calc
      W.ncard ≤ (E.cls '' S).ncard := ncard_le_ncard_of_injOn some (fun _ h ↦ h) (fun _ _ _ _ he ↦ Option.some.inj he)
      _ ≤ S.ncard := ncard_image_le
      _ ≤ 2 := hs
    have hz (k) (hk : k ∉ W) : gradient G g k = 0 := by
      rw [← hg]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a ∈ S
      · have hn : E.cls a ≠ some k := fun he ↦ hk ⟨a,ha,he⟩
        simp [hn]
      · simp [hy a ha]
    exact ⟨y,⟨i,by cases h : E.flip i <;> simpa only [y, signed, h, Bool.false_eq_true, ite_false, ite_true, neg_ne_zero] using hi⟩,hy,
      fun j ↦ (hg j).trans (small_gradient hcut hw g hz j)⟩
  · rintro ⟨y,⟨i,hi⟩,hy,hz⟩
    obtain ⟨p,hp⟩ := (E.unsigned_tension G y).mpr ⟨fun _ ↦ 0,fun j ↦ by simp [gradient,hz]⟩
    refine ⟨p,⟨i,?_⟩, fun k hk ↦ ?_⟩
    · rw [← hp]
      cases h : E.flip i <;> simp [signed,h,hi]
    · simp [← hp, signed, hy k hk]

private theorem totals_kernel {m : ℕ} (c : Fin m → Option (Fin e)) (S : Set (Fin m)) :
    (∃ y : Fin m → ℤ, (∃ i, y i ≠ 0) ∧ (∀ i ∉ S, y i = 0) ∧ ∀ j, totals c y j = 0) ↔
    (∃ i ∈ S, c i = none) ∨ ∃ i ∈ S, ∃ k ∈ S, i ≠ k ∧ c i = c k := by
  classical
  constructor
  · rintro ⟨y,⟨i,hi⟩,hy,hz⟩
    have his : i ∈ S := by_contra fun hn ↦ hi (hy i hn)
    by_cases hci : c i = none
    · exact Or.inl ⟨i,his,hci⟩
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp hci
    right
    refine ⟨i,his,?_⟩
    by_contra! h
    have hv := hz j
    rw [totals, Finset.sum_eq_single i] at hv
    · simpa [hj, hi] using hv
    · intro k _ hki
      by_cases hk : k ∈ S
      · have hn := h k hk hki.symm
        simp [show c k ≠ some j from fun he ↦ hn (hj.trans he.symm)]
      · simp [hy k hk]
    · simp
  · rintro (⟨i,hi,hc⟩ | ⟨i,hi,k,hk,hne,hc⟩)
    · refine ⟨fun a ↦ if a = i then 1 else 0, ⟨i,by simp⟩,
        fun a ha ↦ by simp [show a ≠ i from fun h ↦ ha (h ▸ hi)], fun j ↦ ?_⟩
      apply Finset.sum_eq_zero
      intro a _
      by_cases he : a = i <;> simp_all
    · let y (a : Fin m) : ℤ := (if a = i then 1 else 0) - (if a = k then 1 else 0)
      refine ⟨y, ⟨i,by simp [y,hne]⟩,fun a ha ↦ ?_,fun j ↦ ?_⟩
      · simp [y, show a ≠ i from fun h ↦ ha (h ▸ hi), show a ≠ k from fun h ↦ ha (h ▸ hk)]
      · have hh (a : Fin m) : (if c a = some j then y a else 0) =
            (if a = i then (if c i = some j then 1 else 0) else 0) -
            (if a = k then (if c k = some j then 1 else 0) else 0) := by
          by_cases ha : a = i <;> by_cases hb : a = k <;> by_cases hj : c k = some j <;> simp_all [y]
        simp [totals,hh,Finset.sum_sub_distrib,hc]

private noncomputable def Expansion.bag {m : ℕ} (E : Expansion v e m) (G : Graph v e)
    (id : ℕ) (lab : Fin m → ℕ) (neg : Fin m → Bool) : Bag :=
  ⟨id, m, .cographic _ (E.graph G), lab, neg⟩

private def Expansion.core {m : ℕ} (E : Expansion v e m) (G : Graph v e)
    (id : ℕ) (lab : Fin m → ℕ) (neg : Fin m → Bool) : Core (E.bag G id lab neg) :=
  ⟨v,e,G,E.cls,fun i ↦ E.flip i ^^ neg i⟩

private theorem Expansion.allows {m : ℕ} {R : Type} [CommRing R] (E : Expansion v e m)
    (G : Graph v e) (id : ℕ) (lab : Fin m → ℕ) (neg : Fin m → Bool) (x : ℕ → R) :
    (E.bag G id lab neg).allows x ↔ ∃ g : Fin v → R, ∀ j,
      totals E.cls (fun i ↦ signed (E.flip i ^^ neg i) (x (lab i))) j = gradient G g j := by
  rw [← E.unsigned_tension]
  change (∃ p : Fin (Nat.card E.V) → R, ∀ i, signed (neg i) (x (lab i)) = gradient (E.graph G) p i) ↔ _
  have he (i) : signed (E.flip i) (signed (E.flip i ^^ neg i) (x (lab i))) = signed (neg i) (x (lab i)) := by
    cases E.flip i <;> cases neg i <;> simp [signed]
  simp only [he]

private theorem Expansion.classes {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (hcut : ∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard)
    (u : Fin (Nat.card E.V)) (hc : (E.graph G).Connected)
    {M : Matroid (Fin m)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc (E.graph G)) M.dual) :
    (∀ i, E.cls i = none ↔ M.IsLoop i) ∧
    ∀ i j, E.cls i ≠ none → (E.cls i = E.cls j ↔ i = j ∨ M.IsCircuit {i,j}) := by
  classical
  have small (S : Set (Fin m)) (hs : S.ncard ≤ 2) :=
    (E.small_dep hcut u hc hE hr S hs).trans (totals_kernel E.cls S)
  have h1 (i) : E.cls i = none ↔ M.IsLoop i := by
    rw [← Matroid.singleton_dep, small {i} (by simp)]
    simp
  refine ⟨h1, fun i j hi ↦ ?_⟩
  by_cases hij : i = j
  · simp [hij]
  have ni : M.IsNonloop i := Matroid.isNonloop_iff_mem_compl_loops.mpr
    ⟨hE ▸ mem_univ _, mt (h1 i).mpr hi⟩
  rw [parallel_closure ni]
  by_cases hn : E.cls j = none
  · have hj := (h1 j).mp hn
    have he : M.closure {i} ≠ M.closure {j} := fun h ↦
      (ni.isNonloop_of_mem_closure (h ▸ M.mem_closure_self _ ni.mem_ground)).not_isLoop hj
    simp [hn,hi,he]
  have nj : M.IsNonloop j := Matroid.isNonloop_iff_mem_compl_loops.mpr
    ⟨hE ▸ mem_univ _,mt (h1 j).mpr hn⟩
  rw [ni.closure_eq_closure_iff_eq_or_dep nj, or_iff_right hij,
    Matroid.not_indep_iff (show {i,j} ⊆ M.E by simp [hE]), small _ ((ncard_pair hij).le)]
  simp only [mem_insert_iff, mem_singleton_iff]
  grind

/-- The actual graph display realizes the signed lists, with one nonloop
series class per base edge. Omitted classes are precisely graph bridges. -/
private theorem Expansion.models {m : ℕ} (E : Expansion v e m) (G : Graph v e)
    (hv : 4 ≤ v) (hs : SimpleGraphDisplay G) (hc : VertexConnected G)
    (id : ℕ) (lab : Fin m → ℕ) (neg : Fin m → Bool) : (E.core G id lab neg).models := by
  let u : Fin v := ⟨0,by omega⟩
  have hconn : G.Connected := by
    intro a b
    simpa [surviving] using hc ∅ (by simp) a (by simp) b (by simp)
  have hcut (A : Set (Fin v)) := @geometry_cut_lower _ _ G hv hs hc A
  obtain ⟨D,⟨hD,hr⟩,_⟩ := BinaryMatroids.exists_column_matroid (ratInc (E.graph G)) univ
  have hrep : (E.bag G id lab neg).represents D.dual := by
    refine ⟨?_, ?_⟩
    · change D.dual.E = univ
      simpa only [Matroid.dual_ground] using hD
    simpa [bag,Matroid.dual_dual] using hr
  refine ⟨rfl,hv,hs,hc,fun j ↦ ⟨E.occ j 0,?_⟩,⟨D.dual,hrep,?_⟩,?_⟩
  · change (match E.slot (E.slot.symm _) with | .inl z => some z.1 | .inr _ => none) = some j
    rw [Equiv.apply_symm_apply]
  · exact E.classes hcut (E.number (.inl (.inl u))) (E.connected u hconn) hrep.1
      (by simpa [Matroid.dual_dual] using hr)
  · exact E.allows G id lab neg

private theorem unordered_trans {α : Type} {a b c d u w : α}
    (h : sameEnds a b c d) (k : sameEnds c d u w) : sameEnds a b u w := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [sameEnds]

private theorem unordered_symm {α : Type} {a b c d : α} (h : sameEnds a b c d) :
    sameEnds c d a b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [sameEnds]

private theorem unordered_inj {α β : Type} {f : α → β} (hf : Function.Injective f) {a b c d : α}
    (h : sameEnds (f a) (f b) (f c) (f d)) : sameEnds a b c d := by
  simpa only [sameEnds,hf.eq_iff] using h

private theorem pathNode_injective {G : Graph v e} (hl : Loopless G) (extra : Fin e → ℕ)
    (j) : Function.Injective (pathNode G extra j) := by
  intro k t he
  apply Fin.ext
  dsimp only [pathNode] at he
  have hn := hl j
  split_ifs at he <;> simp_all [Ne.symm hn] <;> omega

private theorem unshared_node {G : Graph v e} {x : Fin e → ℕ} {j d : Fin e} (hne : j ≠ d)
    {k : Fin (x j+2)} {t : Fin (x d+2)} (h : pathNode G x j k = pathNode G x d t) :
    k.val = 0 ∨ k.val = x j + 1 := by
  by_contra! hn
  simp only [pathNode,dite_eq_right hn.1,dite_eq_right hn.2] at h
  split_ifs at h <;> simp_all

private theorem chain_edges_injective {G : Graph v e} (hs : SimpleGraphDisplay G) {x : Fin e → ℕ}
    {a d : PathSlot x}
    (h : sameEnds (pathNode G x a.1 a.2.castSucc) (pathNode G x a.1 a.2.succ)
      (pathNode G x d.1 d.2.castSucc) (pathNode G x d.1 d.2.succ)) : a = d := by
  rcases a with ⟨j,k⟩
  rcases d with ⟨l,t⟩
  by_cases he : j = l
  · subst l
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := unordered_inj (pathNode_injective hs.1 x j) h
    · exact congrArg (Sigma.mk j) (Fin.castSucc_injective _ h₁)
    · have h₁' := congrArg Fin.val h₁
      have h₂' := congrArg Fin.val h₂
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have ends {j' l' : Fin e} (hjl : j' ≠ l') {k' : Fin (x j'+1)} {t' : Fin (x l'+1)}
      (heq : sameEnds (pathNode G x j' k'.castSucc) (pathNode G x j' k'.succ)
        (pathNode G x l' t'.castSucc) (pathNode G x l' t'.succ)) : k'.val = 0 ∧ k'.val = x j' := by
    rcases heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      have ha := unshared_node hjl h₁ <;> have hb := unshared_node hjl h₂ <;>
      simp only [Fin.val_succ, Fin.val_castSucc] at * <;> have := k'.isLt <;> omega
  obtain ⟨h₁,h₂⟩ := ends he h
  obtain ⟨h₃,h₄⟩ := ends (Ne.symm he) (unordered_symm h)
  dsimp only at h₁ h₂ h₃ h₄
  have h' : sameEnds (G.tail j) (G.head j) (G.tail l) (G.head l) := by
    change sameEnds (pathNode G x j k.castSucc) (pathNode G x j k.succ)
      (pathNode G x l t.castSucc) (pathNode G x l t.succ) at h
    simpa only [sameEnds,pathNode,Fin.val_castSucc,Fin.val_succ,← h₂,← h₄,h₁,h₃,
      dite_true, Nat.add_one_ne_zero, dite_false, Sum.inl.injEq] using h
  exact (he (hs.2 _ _ h')).elim

private theorem Expansion.simple {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (hs : SimpleGraphDisplay G) : SimpleGraphDisplay (E.graph G) := by
  refine ⟨E.loopless hs.1, fun i k h ↦ ?_⟩
  let src := pathSrc G E.extra E.free E.anchor
  let dst := pathDst G E.extra E.free
  have orient (i) : sameEnds ((E.graph G).tail i) ((E.graph G).head i)
      (E.number (src (E.slot i))) (E.number (dst (E.slot i))) := by
    cases hf : E.flip i <;> simp [graph,hf,src,dst,sameEnds]
  have hu := unordered_inj E.number.injective (unordered_trans (unordered_symm (orient i)) (unordered_trans h (orient k)))
  apply E.slot.injective
  cases h₁ : E.slot i with
  | inl a =>
    cases h₂ : E.slot k with
    | inl d =>
      rw [h₁,h₂] at hu
      exact congrArg Sum.inl (chain_edges_injective hs (unordered_inj Sum.inl_injective hu))
    | inr b => simp [src,dst,pathSrc,pathDst,h₁,h₂,sameEnds] at hu
  | inr a =>
    cases h₂ : E.slot k with
    | inl d => simp [src,dst,pathSrc,pathDst,h₁,h₂,sameEnds] at hu
    | inr b =>
      simpa [src,dst,pathSrc,pathDst,h₁,h₂,sameEnds] using hu

open scoped Classical in
/-- The initial dense order is adjusted by at most two transpositions. The
same order and the same transpositions are available to the tape evaluator. -/
private noncomputable def putEnd {α} {k : ℕ} (f : Fin k ≃ α) (at_ : Fin k) : Option α → (Fin k ≃ α)
  | none => f
  | some a => f.trans (Equiv.swap (f at_) a)

private noncomputable def endOrder {α} [Finite α] [Nonempty α] (base : Fin (Nat.card α) ≃ α)
    (a b : Option α) : Fin (Nat.card α - 1 + 1) ≃ α :=
  let n := Nat.card α - 1
  let f := (finCongr (show n+1 = Nat.card α by have := Nat.card_pos (α := α); dsimp [n]; omega)).trans base
  putEnd (putEnd f 0 a) (Fin.last n) b

private theorem endOrder_spec {α} [Finite α] [Nonempty α] (base : Fin (Nat.card α) ≃ α)
    (a b : Option α) (hd : ∀ i, a = some i → b ≠ some i) :
    (∀ i, a = some i → endOrder base a b 0 = i) ∧
    (∀ i, b = some i → endOrder base a b (Fin.last _) = i) := by
  classical
  let n := Nat.card α - 1
  let f := (finCongr (show n+1 = Nat.card α by have := Nat.card_pos (α := α); dsimp [n]; omega)).trans base
  change (∀ i, a = some i → putEnd (putEnd f 0 a) (Fin.last n) b 0 = i) ∧ _
  constructor
  · intro i hi
    subst a
    let g := putEnd f 0 (some i)
    have hg : g 0 = i := Equiv.swap_apply_left _ _
    cases b with
    | none => exact hg
    | some j =>
      have ne : i ≠ j := fun e ↦ hd i rfl (congrArg some e.symm)
      have card : 2 ≤ Nat.card α := by
        have hh := Set.ncard_le_ncard (show ({i,j} : Set α) ⊆ univ from subset_univ _)
        simpa [ncard_pair ne] using hh
      have neq : (0 : Fin (n+1)) ≠ Fin.last n := by intro eq; have := congrArg Fin.val eq; simp [n] at this; omega
      exact (Equiv.swap_apply_of_ne_of_ne (g.injective.ne neq) (hg ▸ ne)).trans hg
  · rintro i rfl; exact Equiv.swap_apply_left _ _

private abbrev Fiber {m : ℕ} (c : Fin m → Option (Fin e)) (j : Option (Fin e)) :=
  {i : Fin m // c i = j}

private noncomputable def classOrder {m : ℕ} (c : Fin m → Option (Fin e)) (extra : Fin e → ℕ) (free : ℕ)
    (o : ∀ j, Fin (extra j + 1) ≃ Fiber c (some j)) (f : Fin free ≃ Fiber c none) :
    PathSlot extra ⊕ Fin free ≃ Fin m := by
  let val : PathSlot extra ⊕ Fin free → Fin m := Sum.elim (fun z ↦ (o z.1 z.2).val) (fun k ↦ (f k).val)
  refine Equiv.ofBijective val ⟨?_,?_⟩
  · rintro (⟨j,k⟩ | k) (⟨i,t⟩ | t) h
    · change (o j k).val = (o i t).val at h
      have he := ((o j k).property.symm.trans (congrArg c h)).trans (o i t).property
      obtain rfl := Option.some.inj he
      obtain rfl := (o j).injective (Subtype.ext h)
      rfl
    · have hbad := ((o j k).property.symm.trans (congrArg c h)).trans (f t).property
      contradiction
    · have hbad := ((f k).property.symm.trans (congrArg c h)).trans (o i t).property
      contradiction
    · exact congrArg Sum.inr (f.injective (Subtype.ext h))
  · intro i
    cases h : c i with
    | none =>
      obtain ⟨k,hk⟩ := f.surjective ⟨i,h⟩
      exact ⟨.inr k, congrArg Subtype.val hk⟩
    | some j =>
      obtain ⟨k,hk⟩ := (o j).surjective ⟨i,h⟩
      exact ⟨.inl ⟨j,k⟩, congrArg Subtype.val hk⟩

private noncomputable def selectedExpansion {m : ℕ} (c : Fin m → Option (Fin e)) (hc : ∀ j, ∃ i, c i = some j)
    (a b : (j : Fin e) → Option (Fiber c (some j))) (hd : ∀ j i, a j = some i → b j ≠ some i)
    (u : Fin v) (flip : Fin m → Bool) :
    {E : Expansion v e m // E.cls = c ∧ E.flip = flip ∧
      (∀ j i, a j = some i → E.occ j 0 = i.val) ∧
      (∀ j i, b j = some i → E.occ j (Fin.last _) = i.val)} := by
  classical
  letI (j : Fin e) : Nonempty (Fiber c (some j)) := ⟨⟨(hc j).choose,(hc j).choose_spec⟩⟩
  let base (j : Fin e) := (sortedIndex {i | c i = some j}).symm
  let f (j : Fin e) := endOrder (base j) (a j) (b j)
  have spec (j : Fin e) := endOrder_spec (base j) (a j) (b j) (hd j)
  let x (j : Fin e) := Nat.card (Fiber c (some j)) - 1
  let num := Nat.card (Fiber c none)
  let q := classOrder c x num f (sortedIndex {i | c i = none}).symm
  let E : Expansion v e m := ⟨x,num,q.symm,.inl u,flip⟩
  refine ⟨E,funext fun i ↦ ?_,rfl,fun j i hi ↦ congrArg Subtype.val ((spec j).1 i hi),
    fun j i hi ↦ congrArg Subtype.val ((spec j).2 i hi)⟩
  obtain ⟨s,rfl⟩ := q.surjective i
  simp only [Expansion.cls,E,Equiv.symm_apply_apply]
  cases s with
  | inl z => exact (f z.1 z.2).property.symm
  | inr k => exact ((sortedIndex {i | c i = none}).symm k).property.symm

private theorem path_first_at (G : Graph v e) (extra : Fin e → ℕ) (j)
    (k : Fin (extra j+1)) (u : Fin v) :
    pathNode G extra j k.castSucc = .inl u ↔ k = 0 ∧ G.tail j = u := by
  have hh : k.val ≠ extra j+1 := k.isLt.ne
  by_cases hk : k = 0
  · simp [hk,pathNode]
  have hn : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  simp only [pathNode,Fin.val_castSucc,dite_eq_right hn,dite_eq_right hh,reduceCtorEq,hk,false_and]

private theorem path_last_at (G : Graph v e) (extra : Fin e → ℕ) (j)
    (k : Fin (extra j+1)) (u : Fin v) :
    pathNode G extra j k.succ = .inl u ↔ k = Fin.last _ ∧ G.head j = u := by
  by_cases hk : k = Fin.last _
  · simp [hk,pathNode]
  have hn : k.val + 1 ≠ extra j + 1 := fun h ↦ hk (Fin.ext (Nat.add_right_cancel h))
  simp only [pathNode,Fin.val_succ,Nat.add_one_ne_zero,dite_false,dite_eq_right hn,reduceCtorEq,hk,false_and]

private noncomputable def Expansion.center {m : ℕ} (E : Expansion v e m) (u : Fin v) : Fin (Nat.card E.V) :=
  E.number (.inl (.inl u))

private def EndsAt {m : ℕ} (E : Expansion v e m) (G : Graph v e) (u : Fin v) (i : Fin m) : Prop :=
  (∃ j, G.tail j = u ∧ i = E.occ j 0) ∨ (∃ j, G.head j = u ∧ i = E.occ j (Fin.last _))

private theorem Expansion.at_center {m : ℕ} (E : Expansion v e m) (G : Graph v e) (u : Fin v)
    (ha : E.anchor ≠ .inl u) (i) :
    ((E.graph G).tail i = E.center u ∨ (E.graph G).head i = E.center u) ↔ EndsAt E G u i := by
  let src := pathSrc G E.extra E.free E.anchor
  let dst := pathDst G E.extra E.free
  have horient : ((E.graph G).tail i = E.center u ∨ (E.graph G).head i = E.center u) ↔
      (src (E.slot i) = .inl (.inl u) ∨ dst (E.slot i) = .inl (.inl u)) := by
    cases h : E.flip i <;> simp only [graph,center,h,Bool.false_eq_true,ite_false,ite_true,
      E.number.injective.eq_iff,src,dst] <;> tauto
  rw [horient]
  obtain ⟨s,rfl⟩ := E.slot.symm.surjective i
  simp only [Equiv.apply_symm_apply,EndsAt,occ, E.slot.symm.injective.eq_iff]
  rcases s with ⟨j,k⟩ | t
  · simp only [src,dst,pathSrc,pathDst,Sum.inl.injEq,path_first_at,path_last_at]
    constructor
    · rintro (⟨rfl,ht⟩ | ⟨rfl,hh⟩)
      · exact Or.inl ⟨_,ht,rfl⟩
      · exact Or.inr ⟨_,hh,rfl⟩
    · rintro (⟨j',ht,he⟩ | ⟨j',hh,he⟩) <;> cases he
      · exact Or.inl ⟨rfl,ht⟩
      · exact Or.inr ⟨rfl,hh⟩
  · simp [src,dst,pathSrc,pathDst,ha]

private theorem Expansion.star {m : ℕ} (E : Expansion v e m) {G : Graph v e} (hs : SimpleGraphDisplay G)
    (u : Fin v) (ha : E.anchor ≠ .inl u) {S : Set (Fin m)} (hc : S.ncard = 3)
    (hslot : ∀ i, i ∈ S ↔ EndsAt E G u i)
    (ht : ∀ j, G.tail j = u → E.flip (E.occ j 0) = false)
    (hh : ∀ j, G.head j = u → E.flip (E.occ j (Fin.last _)) = true) : CoherentStar (E.graph G) S := by
  have hsimple := E.simple hs
  have out (i) (hi : i ∈ S) : (E.graph G).tail i = E.center u := by
    rcases (hslot i).mp hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · have hf := ht j hj
      unfold occ at hf ⊢
      simp [graph, hf, pathSrc, pathNode, center, hj]
    · have hf := hh j hj
      unfold occ at hf ⊢
      simp [graph, hf, pathDst, pathNode, center, hj]
  refine ⟨hc,E.center u,Set.ext fun i ↦ (hslot i).trans (E.at_center G u ha i).symm,
    Or.inl ⟨fun i hi ↦ ⟨out i hi,fun he ↦ hsimple.1 i ((out i hi).trans he.symm)⟩,?_⟩⟩
  intro i hi j hj he
  exact hsimple.2 i j (Or.inl ⟨(out i hi).trans (out j hj).symm,he⟩)

private structure Requests {m : ℕ} (G : Graph v e) (c : Fin m → Option (Fin e)) where
  centers : Set (Fin v)
  pick : (u : centers) → (j : Fin e) → (G.tail j = u.val ∨ G.head j = u.val) → Fiber c (some j)
  distinct : ∀ (u w : centers) (_ : u ≠ w) (j) (hu hw), pick u j hu ≠ pick w j hw

private def Requests.slots {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (u : Q.centers) : Set (Fin m) :=
  {i | ∃ j h, (Q.pick u j h).val = i}

private theorem Requests.slot_count {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (hl : Loopless G) (u : Q.centers) :
    (Q.slots u).ncard = (cut G {u.val}).ncard := by
  let f (j : cut G {u.val}) := Q.pick u j.val (by
    have hj := j.property
    change ¬ (_ = u.val ↔ _ = u.val) at hj
    tauto)
  have he : Q.slots u = range (fun j ↦ (f j).val) := by
    ext i
    constructor
    · rintro ⟨j,h,rfl⟩
      have hj : j ∈ cut G {u.val} := by
        change ¬ (_ = u.val ↔ _ = u.val)
        have := hl j
        grind
      exact ⟨⟨j,hj⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,_,rfl⟩
  rw [he,Set.ncard_range_of_injective]
  · rfl
  intro j k h
  exact Subtype.ext (Option.some.inj (((f j).property.symm.trans (congrArg c h)).trans (f k).property))

open scoped Classical in
private noncomputable def Requests.tailPick {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (j : Fin e) : Option (Fiber c (some j)) :=
  if h : G.tail j ∈ Q.centers then some (Q.pick ⟨_,h⟩ j (Or.inl rfl)) else none

open scoped Classical in
private noncomputable def Requests.headPick {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (j : Fin e) : Option (Fiber c (some j)) :=
  if h : G.head j ∈ Q.centers then some (Q.pick ⟨_,h⟩ j (Or.inr rfl)) else none

private theorem Requests.ends_disjoint {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (hl : Loopless G) (j i) (hi : Q.tailPick j = some i) :
    Q.headPick j ≠ some i := by
  intro hh
  unfold tailPick at hi
  unfold headPick at hh
  split at hi <;> try contradiction
  split at hh <;> try contradiction
  have he := (Option.some.inj hi).trans (Option.some.inj hh).symm
  exact Q.distinct _ _ (fun h ↦ hl j (congrArg Subtype.val h)) _ _ _ he

private theorem Requests.head_ne_tail {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (hl : Loopless G) {j l i k}
    (ht : Q.tailPick j = some i) (hh : Q.headPick l = some k) : i.val ≠ k.val := by
  intro he
  have hj := Option.some.inj ((i.property.symm.trans (congrArg c he)).trans k.property)
  subst l
  exact Q.ends_disjoint hl j i ht (hh.trans (congrArg some (Subtype.ext he.symm)))

private def projectedSlots {m : ℕ} (c : Fin m → Option (Fin e)) (S : Set (Fin m)) : Set (Fin e) :=
  {j | ∃ i ∈ S, c i = some j}

private theorem singleton_crosses {G : Graph v e} (hl : Loopless G) (u) (j) :
    j ∈ cut G {u} ↔ G.tail j = u ∨ G.head j = u := by
  change ¬ (_ = u ↔ _ = u) ↔ _
  have := hl j
  grind

private theorem projection_bijection {m : ℕ} {c : Fin m → Option (Fin e)} {S : Set (Fin m)}
    (hc : S.ncard = (projectedSlots c S).ncard) :
    ∃ f : projectedSlots c S ≃ S, ∀ j, c (f j).val = some j.val := by
  classical
  choose pick hi hclass using (fun j : projectedSlots c S ↦ j.property)
  let f (j : projectedSlots c S) : S := ⟨pick j,hi j⟩
  have hf : Function.Injective f := by
    intro j k h
    exact Subtype.ext (Option.some.inj (((hclass j).symm.trans (congrArg (c ∘ Subtype.val) h)).trans (hclass k)))
  have honto : Function.Surjective f := by
    have he : (range f) = univ := eq_of_subset_of_ncard_le (subset_univ _) (by
      rw [ncard_range_of_injective hf,ncard_univ]; exact hc.le)
    exact range_eq_univ.mp he
  exact ⟨Equiv.ofBijective f ⟨hf,honto⟩,hclass⟩

private theorem signed_zero_iff {R : Type} [AddGroup R] (b : Bool) (x : R) :
    signed b x = 0 ↔ x = 0 := by cases b <;> simp [signed]

private theorem signed_dep {G : Graph v e} (u : Fin v) (hc : G.Connected)
    {M : Matroid (Fin e)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (neg : Fin e → Bool) (S : Set (Fin e)) :
    M.Dep S ↔ ∃ y : Fin e → ℤ, (∃ i, y i ≠ 0) ∧ (∀ i ∉ S, y i = 0) ∧
    ∃ p : Fin v → ℤ, ∀ i, signed (neg i) (y i) = gradient G p i := by
  rw [dep_iff_supported u hc hE hr]
  constructor
  · rintro ⟨p,⟨i,hi⟩,hp⟩
    exact ⟨fun k ↦ signed (neg k) (gradient G p k), ⟨i,mt (signed_zero_iff ..).mp hi⟩,
      fun k hk ↦ (signed_zero_iff ..).mpr (hp k hk), p,fun _ ↦ signed_twice ..⟩
  · rintro ⟨y,⟨i,hi⟩,hy,p,hp⟩
    exact ⟨p,⟨i,hp i ▸ mt (signed_zero_iff ..).mp hi⟩,
      fun k hk ↦ hp k ▸ (signed_zero_iff ..).mpr (hy k hk)⟩

private theorem cographic_same_tensions {w : ℕ} {G : Graph v e} {H : Graph w e}
    (u : Fin v) (a : Fin w) (hg : G.Connected) (hh : H.Connected)
    {M : Matroid (Fin e)} (hE : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M.dual)
    (neg sgn : Fin e → Bool)
    (ht : ∀ y : Fin e → ℤ,
      (∃ p : Fin v → ℤ, ∀ i, signed (neg i) (y i) = gradient G p i) ↔
      ∃ p : Fin w → ℤ, ∀ i, signed (sgn i) (y i) = gradient H p i) :
    BinaryMatroids.Represents (ratInc H) M.dual := by
  obtain ⟨D,⟨hd,hdrep⟩,_⟩ := BinaryMatroids.exists_column_matroid (ratInc H) univ
  have hhrep : BinaryMatroids.Represents (ratInc H) D.dual.dual := by rwa [Matroid.dual_dual]
  have hdep (S : Set (Fin e)) : M.Dep S ↔ D.dual.Dep S := by
    simp only [signed_dep u hg hE hr neg, signed_dep a hh (show D.dual.E = univ from hd) hhrep sgn,ht]
  have he : M = D.dual := by
    apply Matroid.ext_indep (hE.trans (show D.dual.E = univ from hd).symm)
    intro S hS
    have hsd : S ⊆ D.dual.E := hd.symm ▸ subset_univ S
    exact not_iff_not.mp (by simpa only [Matroid.not_indep_iff hS,Matroid.not_indep_iff hsd] using hdep S)
  exact he.symm ▸ hhrep

private def redraw (b : Bag) {w : ℕ} (H : Graph w b.edges) (sgn : Fin b.edges → Bool) : Bag :=
  ⟨b.id,b.edges,.cographic w H,b.label,sgn⟩

/-! ### Signed equations for capped shores and bundle middles -/

open scoped Classical in
private noncomputable def refValue {R : Type} [Neg R] (G : Graph v e) (A : Set (Fin v))
    (j : Fin e) (x : R) : R := if G.tail j ∈ A then x else -x

private theorem ref_injective {R : Type} [AddGroup R] (G : Graph v e) (A : Set (Fin v)) (j) :
    Function.Injective (refValue (R := R) G A j) := by
  by_cases h : G.tail j ∈ A <;> simp [refValue,h,Function.Injective]

private theorem ref_gradient {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (p : Fin v → R) (j : cut G A) :
    refValue G A j (gradient G p j) = p (shoreEnd G Aᶜ j) - p (shoreEnd G A j) := by
  by_cases h : G.tail j.val ∈ A <;> simp [refValue,shoreEnd,h,gradient]

private theorem shoreEnd_other {G : Graph v e} {A : Set (Fin v)} (j : cut G A) :
    shoreEnd G Aᶜ j ∉ A := shoreEnd_mem (by rw [cut_compl]; exact j.property)

private def internalFits {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (z : Fin e → R) (p : Fin v → R) : Prop :=
  ∀ i, G.tail i ∈ A → G.head i ∈ A → z i = gradient G p i

/-- Exact elimination of both fresh triples. The three pieces use independent
cap potentials. Translating the second piece by one constant recovers the
original potential. The proof works over the integers and in characteristic two. -/
private theorem two_arm_equations {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (z : Fin e → R) (left middle right : cut G A → R)
    (hc : ∀ j : cut G A, refValue G A j (z j) = left j + middle j + right j) :
    (∃ p, z = gradient G p) ↔
      ∃ (p q : Fin v → R) (a b h : R) (s t : cut G A → R),
        internalFits G A z p ∧ internalFits G Aᶜ z q ∧
        (∀ j : cut G A, left j + s j = a - p (shoreEnd G A j)) ∧
        (∀ j : cut G A, right j + t j = q (shoreEnd G Aᶜ j) - b) ∧
        ∀ j, middle j - s j - t j = h := by
  classical
  constructor
  · rintro ⟨p,rfl⟩
    let s (j : cut G A) := - p (shoreEnd G A j) - left j
    let t (j : cut G A) := p (shoreEnd G Aᶜ j) - right j
    refine ⟨p,p,0,0,0,s,t,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,?_,?_,?_⟩
    · intro j
      dsimp [s]
      abel
    · intro j
      dsimp [t]
      abel
    · intro j
      have hj := hc j
      rw [ref_gradient] at hj
      dsimp [s,t]
      linear_combination -hj
  · rintro ⟨p,q,a,b,h,s,t,hp,hq,hs,ht,hm⟩
    let adjust := a - b + h
    let f (u : Fin v) := if u ∈ A then p u else q u + adjust
    refine ⟨f,funext fun i ↦ ?_⟩
    by_cases hi : i ∈ cut G A
    · let j : cut G A := ⟨i,hi⟩
      apply ref_injective G A i
      change refValue G A j (z j) = refValue G A j (gradient G f j)
      rw [hc,ref_gradient]
      simp only [f,ite_eq_left (shoreEnd_mem j.property),ite_eq_right (shoreEnd_other j),adjust]
      linear_combination hs j + ht j + hm j
    · have hi' : G.tail i ∈ A ↔ G.head i ∈ A := Classical.not_not.mp hi
      by_cases h : G.tail i ∈ A
      · simpa only [gradient,f,ite_eq_left h,ite_eq_left (hi'.mp h)] using hp i h (hi'.mp h)
      · have hh := mt hi'.mpr h
        simpa only [gradient,f,ite_eq_right h,ite_eq_right hh,add_sub_add_right_eq_sub] using hq i h hh

private theorem nested_shore {G : Graph v e}
    (hl : ∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard)
    {A B : Set (Fin v)} (ha : (cut G A).ncard = 3) (hb : (cut G B).ncard = 3)
    (hn : cut G B ≠ cut G A) :
    ∃ C, cut G C = cut G B ∧ (C ⊂ A ∨ C ⊂ Aᶜ) := by
  classical
  have go (C D : Set (Fin v)) (he : cut G C = cut G B) (hd : cut G D = cut G A)
      (hs : C ⊆ D) : C ⊂ D := ssubset_of_subset_of_ne hs
    (fun heq ↦ hn (he.symm.trans ((congrArg (cut G) heq).trans hd)))
  rcases noncrossing v e G hl A B ha hb with h | h | h | h
  · exact ⟨B,rfl,Or.inr (go _ _ rfl (cut_compl ..)
      (fun u hu ha ↦ (h ▸ (show u ∈ A ∩ B from ⟨ha,hu⟩) : u ∈ (∅ : Set (Fin v)))))⟩
  · refine ⟨Bᶜ,cut_compl ..,Or.inr (go _ _ (cut_compl ..) (cut_compl ..) ?_)⟩
    intro u hu ha
    exact (h ▸ (show u ∈ A \ B from ⟨ha,hu⟩) : u ∈ (∅ : Set (Fin v)))
  · refine ⟨B,rfl,Or.inl (go _ _ rfl rfl ?_)⟩
    intro u hu
    by_contra hA
    exact (h ▸ (show u ∈ B \ A from ⟨hu,hA⟩) : u ∈ (∅ : Set (Fin v)))
  · refine ⟨Bᶜ,cut_compl ..,Or.inl (go _ _ (cut_compl ..) rfl ?_)⟩
    intro u hu
    by_contra hn
    have hx : u ∈ (A ∪ B)ᶜ := fun hg ↦ hg.elim hn hu
    exact (h ▸ hx : u ∈ (∅ : Set (Fin v)))

private theorem cap_mem_image {A C : Set (Fin v)} (hsub : C ⊆ A) (u) :
    capVertex A u ∈ capVertex A '' C ↔ u ∈ C := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain rfl | ⟨h,_⟩ := capVertex_eq.mp he
    · exact hw
    · exact (h (hsub hw)).elim
  · exact fun hu ↦ mem_image_of_mem _ hu

private theorem cap_cut_lifts (G : Graph v e) {A C : Set (Fin v)} (hsub : C ⊆ A) :
    keptEdge (CapEdges G A) '' cut (capGraph G A) (capVertex A '' C) = cut G C := by
  ext i
  constructor
  · rintro ⟨j,hj,rfl⟩
    change ¬ (_ ↔ _) at hj ⊢
    simpa only [capGraph,Function.comp_apply,cap_mem_image hsub] using hj
  · intro hi
    have hk : i ∈ CapEdges G A := by
      change ¬ (_ ↔ _) at hi
      by_cases h : G.tail i ∈ C
      · exact Or.inl (hsub h)
      · exact Or.inr (hsub (by tauto))
    obtain ⟨j,rfl⟩ := (range_keptEdge (CapEdges G A)).symm ▸ hk
    refine ⟨j,?_,rfl⟩
    change ¬ (_ ↔ _)
    simpa only [cut,mem_setOf_eq,capGraph,Function.comp_apply,cap_mem_image hsub] using hi

private theorem cap_fresh_star (G : Graph v e) (A : Set (Fin v)) :
    keptEdge (CapEdges G A) '' cut (capGraph G A) {capPoint A} = cut G A := by
  ext i
  have hh (j : Fin (Nat.card (CapEdges G A))) :
      j ∈ cut (capGraph G A) {capPoint A} ↔ keptEdge (CapEdges G A) j ∈ cut G A := by
    simp only [cut, mem_setOf_eq,mem_singleton_iff,capGraph,Function.comp_apply,capVertex_eq_point]
    tauto
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (hh j).mp hj
  · intro hi
    have hk : i ∈ CapEdges G A := by
      change ¬ (_ ↔ _) at hi
      change _ ∨ _
      tauto
    obtain ⟨j,rfl⟩ := (range_keptEdge (CapEdges G A)).symm ▸ hk
    exact ⟨j,(hh j).mpr hi,rfl⟩

private theorem cap_lattice {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (z : Fin (Nat.card (CapEdges G A)) → R) :
    (∃ p, z = gradient (capGraph G A) p) ↔
      ∃ (p : Fin v → R) (a : R), (∀ w ∉ A, p w = a) ∧
        ∀ j, z j = gradient G p (keptEdge (CapEdges G A) j) := by
  classical
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p ∘ capVertex A,p (capPoint A),fun w hw ↦ congrArg p (capVertex_eq_point.mpr hw),fun _ ↦ rfl⟩
  · rintro ⟨p,a,ha,hz⟩
    let q (w : Fin (Nat.card (CapVertices A))) : R :=
      match (capNumber A).symm w with | some b => p b.val | none => a
    have hq (w) : q (capVertex A w) = p w := by
      by_cases h : w ∈ A <;> simp [q,capVertex,h,ha]
    exact ⟨q,funext fun j ↦ by simpa only [gradient,capGraph,Function.comp_apply,hq] using hz j⟩

private theorem degree_sum (G : Graph v e) (hl : Loopless G) :
    ∑ u : Fin v, (cut G {u}).ncard = 2 * e := by
  classical
  simp only [cut_count,Finset.sum_comm (s := Finset.univ (α := Fin v)) (t := Finset.univ (α := Fin e))]
  have h (i : Fin e) (u : Fin v) : crosses G {u} i =
      (if u = G.tail i then 1 else 0) + (if u = G.head i then 1 else 0) := by
    have hn := hl i
    by_cases ht : u = G.tail i <;> by_cases hh : u = G.head i <;>
      simp_all [crosses,singleton_crosses hl,eq_comm]
  simp [h,Finset.sum_add_distrib,Nat.mul_comm]

private theorem core_min_edges {G : Graph v e} (hv : 4 ≤ v) (hs : SimpleGraphDisplay G)
    (hc : VertexConnected G) : 6 ≤ e ∧ (e ≤ 6 → v = 4) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ singleton_cut_lower hv hc u)
  rw [degree_sum G hs.1] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

private theorem Expansion.vertex_count {m : ℕ} (E : Expansion v e m) :
    Nat.card E.V + e = v + m := by
  classical
  have he := Fintype.card_congr E.slot
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at he
  change Nat.card ((Fin v ⊕ (Σ j, Fin (E.extra j))) ⊕ Fin E.free) + e = v + m
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  omega

private theorem Expansion.edge_count {m : ℕ} (E : Expansion v e m) : e ≤ m := by
  have hinj : Function.Injective (fun j ↦ E.occ j 0) := by
    intro i k h
    exact congrArg Sigma.fst (Sum.inl.inj (E.slot.symm.injective h))
  simpa using Fintype.card_le_of_injective _ hinj

private theorem Expansion.six_vertices {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (hv : 4 ≤ v) (hs : SimpleGraphDisplay G) (hc : VertexConnected G) (hm : m ≤ 6) :
    m = 6 ∧ Nat.card E.V = 4 := by
  obtain ⟨he,hv'⟩ := core_min_edges hv hs hc
  have hn := E.edge_count
  have hv₄ := hv' (hn.trans hm)
  have hh := E.vertex_count
  omega

private def bundleGraph {m : ℕ} (lane : Fin m → Fin 3) : Graph 3 m := ⟨lane,fun i ↦ lane i + 1⟩

private def bucket {m : ℕ} {R : Type} [CommRing R] (lane : Fin m → Fin 3) (y : Fin m → R) (j : Fin 3) :=
  ∑ i, if lane i = j then y i else 0

private abbrev circulation {R : Type} [CommRing R] (G : Graph v e) (y : Fin e → R) :=
  G.incidence.map (fun z ↦ (z : R)) *ᵥ y = 0

private theorem at_vertex {R : Type} [CommRing R] (G : Graph v e) (y : Fin e → R) (u : Fin v) :
    (G.incidence.map (fun z ↦ (z : R)) *ᵥ y) u =
      (∑ i, if G.head i = u then y i else 0) - (∑ i, if G.tail i = u then y i else 0) := by
  rw [Matrix.mulVec,dotProduct,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : G.head i = u <;> by_cases ht : G.tail i = u <;>
    simp [Matrix.map_apply, Polyhedra.Digraph.incidence, hh, ht]

private theorem bundle_circulation {m : ℕ} {R : Type} [CommRing R] (lane : Fin m → Fin 3) (y : Fin m → R) :
    circulation (bundleGraph lane) y ↔ ∃ h : R, ∀ j, bucket lane y j = h := by
  have eqn (u : Fin 3) : (((bundleGraph lane).incidence.map (fun z ↦ (z : R))) *ᵥ y) u =
      bucket lane y (u-1) - bucket lane y u := by
    have he (i : Fin m) : (lane i + 1 = u) ↔ lane i = u - 1 := eq_sub_iff_add_eq.symm
    simp only [at_vertex,bundleGraph,bucket,he]
  constructor
  · intro h
    have same (u : Fin 3) : bucket lane y (u-1) = bucket lane y u := by
      apply sub_eq_zero.mp
      rw [← eqn,h]
      rfl
    refine ⟨bucket lane y 0,fun j ↦ ?_⟩
    fin_cases j
    · rfl
    · exact (same 1).symm
    · exact ((same 2).symm.trans (same 1).symm)
  · rintro ⟨h,hh⟩
    ext j
    rw [eqn,hh,hh,sub_self]
    rfl

private theorem sum_via_range {α β R : Type} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : α ↪ β) (x : β → R) (hx : ∀ i ∉ range f, x i = 0) : ∑ i, x i = ∑ a, x (f a) := by
  classical
  rw [← Finset.sum_map]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  exact hx i (by simpa using hi)

private theorem triangle_arcs {G : Graph v e} {S : Set (Fin e)} (h : DirectedTriangle G S) :
    ∃ (u : Fin 3 ↪ Fin v) (a : Fin 3 ↪ Fin e), range a = S ∧
      (∀ j, G.tail (a j) = u j) ∧ ∀ j, G.head (a j) = u (j+1) := by
  obtain ⟨hc,u,hu⟩ := h
  choose f hf ht hh using hu
  have hfi : Function.Injective f := fun i j h ↦ u.injective (((ht i).symm.trans (congrArg G.tail h)).trans (ht j))
  let a : Fin 3 ↪ Fin e := ⟨f,hfi⟩
  refine ⟨u,a,eq_of_subset_of_ncard_le (range_subset_iff.mpr hf) ?_,ht,hh⟩
  rw [Set.ncard_range_of_injective a.injective,hc]
  simp

private theorem triangle_flow {R : Type} [CommRing R] {G : Graph v e} {S : Set (Fin e)}
    (h : DirectedTriangle G S) (y : Fin e → R) (hy : ∀ i ∉ S, y i = 0) :
    circulation G y ↔ ∃ c : R, ∀ i ∈ S, y i = c := by
  classical
  obtain ⟨u,a,rfl,ht,hh⟩ := triangle_arcs h
  have balance (v' : Fin v) : (G.incidence.map (fun z ↦ (z : R)) *ᵥ y) v' =
      (∑ j, if u (j+1) = v' then y (a j) else 0) - (∑ j, if u j = v' then y (a j) else 0) := by
    rw [at_vertex, sum_via_range a _ (fun k hk ↦ by simp [hy k hk]),
      sum_via_range a (fun k ↦ if G.tail k = v' then y k else 0) (fun k hk ↦ by simp [hy k hk])]
    simp only [ht,hh]
  have bat (j : Fin 3) : (G.incidence.map (fun z ↦ (z : R)) *ᵥ y) (u j) = y (a (j-1)) - y (a j) := by
    rw [balance]
    simp only [u.injective.eq_iff, ← eq_sub_iff_add_eq]
    simp
  constructor
  · intro hz
    have he (j : Fin 3) : y (a (j-1)) = y (a j) := sub_eq_zero.mp (by rw [← bat,hz]; rfl)
    refine ⟨y (a 0),?_⟩
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · rfl
    · exact (he 1).symm
    · exact ((he 2).symm.trans (he 1).symm)
  · rintro ⟨c,hc⟩
    ext w
    by_cases hw : w ∈ range u
    · obtain ⟨j,rfl⟩ := hw
      simp [bat,hc _ (mem_range_self _)]
    · rw [balance]
      have hne (j : Fin 3) : u j ≠ w := fun he ↦ hw ⟨j,he⟩
      simp [hne]

private theorem column_sum (A : Matrix (Fin v) (Fin e) ℚ) (y : Fin e → ℚ) :
    (∑ i, y i • A.col i) = A *ᵥ y := by
  ext i
  simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.col_apply,mul_comm]

private theorem graphic_dep {G : Graph v e} {M : Matroid (Fin e)} (hg : M.E = univ)
    (hr : BinaryMatroids.Represents (ratInc G) M) (S : Set (Fin e)) :
    M.Dep S ↔ ∃ y : Fin e → ℚ, (∃ i, y i ≠ 0) ∧ (∀ i ∉ S, y i = 0) ∧ circulation G y := by
  classical
  rw [← Matroid.not_indep_iff (show S ⊆ M.E by simp [hg]),hr _ (by simp [hg])]
  constructor
  · intro hn
    rw [linearIndepOn_iff''] at hn
    push Not at hn
    obtain ⟨t,y,ht,hy,hs,i,hi,hne⟩ := hn
    refine ⟨y,⟨i,hne⟩,fun i h ↦ hy i (mt (@ht i) h),?_⟩
    change (ratInc G) *ᵥ y = 0
    rw [← column_sum,← hs]
    exact (Finset.sum_subset (Finset.subset_univ t) (fun i _ hi ↦ by simp [hy i hi])).symm
  · rintro ⟨y,⟨i,hi⟩,hy,hs⟩ hlin
    apply hi
    have hm : i ∈ S := by_contra fun hn ↦ hi (hy i hn)
    have hb : (∑ i ∈ S.toFinset, y i • (ratInc G).col i) = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun k _ hk ↦ by
        simp [hy k (by simpa using hk)]),column_sum]
      exact hs
    exact linearIndepOn_iff'.mp hlin S.toFinset y (by simp) hb i (by simpa using hm)

private theorem directed_circuit {G : Graph v e} {M : Matroid (Fin e)} (hg : M.E = univ)
    (hr : BinaryMatroids.Represents (ratInc G) M) {S : Set (Fin e)} (h : DirectedTriangle G S) :
    M.IsCircuit S := by
  classical
  have hne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by rw [h.1]; decide)
  refine Matroid.isCircuit_iff_forall_ssubset.mpr ⟨(graphic_dep hg hr S).mpr ?_,fun I hi ↦ ?_⟩
  · let y (i : Fin e) : ℚ := if i ∈ S then 1 else 0
    have ho (i) (hi : i ∉ S) : y i = 0 := by simp [y,hi]
    exact ⟨y,⟨hne.choose,by simp [y,hne.choose_spec]⟩,ho,(triangle_flow h y ho).mpr
      ⟨1,fun i hi ↦ by simp [y,hi]⟩⟩
  · by_contra hn
    obtain ⟨y,⟨i,hf⟩,hy,hcy⟩ := (graphic_dep hg hr I).mp
      ((Matroid.not_indep_iff (by simp [hg])).mp hn)
    obtain ⟨k,hk⟩ := Set.exists_of_ssubset hi
    obtain ⟨c,hc⟩ := (triangle_flow h y (fun i h ↦ hy i (fun him ↦ h (hi.subset him)))).mp hcy
    have him : i ∈ I := by_contra fun hn ↦ hf (hy i hn)
    exact hf (((hc i (hi.subset him)).trans (hc k hk.1).symm).trans (hy k hk.2))

private theorem star_indep {G : Graph v e} {M : Matroid (Fin e)} (hg : M.E = univ)
    (hr : BinaryMatroids.Represents (ratInc G) M) {S : Set (Fin e)} (h : CoherentStar G S) :
    M.Indep S := by
  classical
  by_contra hn
  obtain ⟨y,⟨i,hi⟩,hy,hc⟩ := (graphic_dep hg hr S).mp ((Matroid.not_indep_iff (by simp [hg])).mp hn)
  have his : i ∈ S := by_contra fun h ↦ hi (hy i h)
  obtain ⟨_,u,_,h⟩ := h
  have unique (f : Fin e → Fin v) (hf : InjOn f S) :
      (∑ k, if f k = f i then y k else 0) = y i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne
      by_cases hk : k ∈ S
      · simp [show f k ≠ f i from fun he ↦ hne (hf hk his he)]
      · simp [hy k hk]
    · simp
  have other (f : Fin e → Fin v) (hf : ∀ k ∈ S, f k = u) (w : Fin v) (hw : w ≠ u) :
      (∑ k, if f k = w then y k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ S
    · simp [hf k hk,Ne.symm hw]
    · simp [hy k hk]
  rcases h with ⟨hs,hinj⟩ | ⟨hs,hinj⟩
  · have he := congrFun hc (G.head i)
    rw [at_vertex,unique G.head hinj,other G.tail (fun k hk ↦ (hs k hk).1) _ (hs i his).2] at he
    exact hi (by simpa using he)
  · have he := congrFun hc (G.tail i)
    rw [at_vertex,unique G.tail hinj,other G.head (fun k hk ↦ (hs k hk).1) _ (hs i his).2] at he
    exact hi (by simpa using he)

private theorem star_cut {G : Graph v e} (hl : Loopless G) {S : Set (Fin e)} (h : CoherentStar G S) :
    ∃ u, cut G {u} = S := by
  obtain ⟨_,u,hS,_⟩ := h
  exact ⟨u,Set.ext fun i ↦ (singleton_crosses hl u i).trans (hS ▸ Iff.rfl)⟩

private theorem expanded_proper_triangle {m : ℕ} (E : Expansion v e m) {G : Graph v e}
    (hv : 4 ≤ v) (hs : SimpleGraphDisplay G) (hc : VertexConnected G)
    {M : Matroid (Fin m)} (hg : M.E = univ) (hr : BinaryMatroids.Represents (ratInc (E.graph G)) M.dual)
    {S : Set (Fin m)} (h : CoherentStar (E.graph G) S)
    (hn : ∀ i ∈ S, E.cls i ≠ none) (hinj : InjOn E.cls S) :
    M.IsCircuit S ∧ ∀ D ⊆ S, ¬ M.IsCocircuit D := by
  let u : Fin v := ⟨0,by omega⟩
  let w := E.number (.inl (.inl u))
  have hcon : G.Connected := fun a b ↦ by simpa [surviving] using hc ∅ (by simp) a (by simp) b (by simp)
  have hG := E.connected u hcon
  have hcut (A : Set (Fin v)) := @geometry_cut_lower _ _ G hv hs hc A
  have hcard := h.1
  obtain ⟨t,hstar⟩ := star_cut (E.loopless hs.1) h
  have h₂ := star_indep (show M.dual.E = univ from hg) hr h
  refine ⟨Matroid.isCircuit_iff_forall_ssubset.mpr ⟨?_,?_⟩,fun D hD hd ↦ hd.not_indep (h₂.subset hD)⟩
  · apply (cographic_dep_iff_cut w hG hg hr S).mpr
    exact ⟨{t}, hstar ▸ (Set.ncard_pos S.toFinite).mp (by omega),hstar.subset⟩
  · intro I hI
    by_contra H
    have hncard := Set.ncard_lt_ncard hI
    have hh := ((E.small_dep hcut w hG hg hr I (by omega)).trans (totals_kernel E.cls I)).mp
      ((Matroid.not_indep_iff (by simp [hg])).mp H)
    rcases hh with ⟨i,hi,he⟩ | ⟨i,hi,j,hj,hne,he⟩
    · exact hn i (hI.subset hi) he
    · exact hne (hinj (hI.subset hi) (hI.subset hj) he)

/-- Simultaneously redraw all distinct singleton interfaces with the same
ordered labels and the same represented matroid. Only requested slots need
new local signs. -/
private theorem Core.redraw_fixed {b : Bag} {v : ℕ} {G : Graph v b.edges} (hG : b.rep = .cographic v G)
    (hg : G.Connected) {K : Core b} (hk : K.models) (hinj : Function.Injective b.label)
    {I : Type} (center : I → Fin K.verts) (hi : Function.Injective center)
    (S : I → Set (Fin b.edges)) (hS : ∀ l, (S l).ncard = 3)
    (hd : ∀ l k, l ≠ k → Disjoint (S l) (S k))
    (hc : ∀ l, {j | ∃ i ∈ S l, K.cls i = some j} = cut K.graph {center l})
    (hcut : ∀ l, (cut K.graph {center l}).ncard = 3)
    (E : Expansion K.verts K.edges b.edges) (hcE : E.cls = K.cls)
    (hflip : ∀ i, (∀ l, i ∉ S l) → E.flip i = K.neg i) (hstar : ∀ l, CoherentStar (E.graph K.graph) (S l)) :
    let H := E.graph K.graph
    let sgn := fun i ↦ E.flip i ^^ K.neg i
    H.Connected ∧ SimpleGraphDisplay H ∧ (b.edges ≤ 6 → Nat.card E.V = 4 ∧ b.edges = 6) ∧
      (∀ i, (∀ l, i ∉ S l) → sgn i = false) ∧ (∀ l, CoherentStar H (S l)) ∧
      (∀ M, b.represents M → (redraw b H sgn).represents M ∧
        ∀ l, M.IsCircuit (S l) ∧ ∀ D ⊆ S l, ¬ M.IsCocircuit D) ∧
      (∀ x : ℕ → ℤ, b.allows x ↔ (redraw b H sgn).allows x) ∧
      (∀ x : ℕ → F₂, b.allows x ↔ (redraw b H sgn).allows x) := by
  have hkm := hk
  obtain ⟨_,hv,hs,hvconn,hcls,_⟩ := hkm
  let u : Fin K.verts := ⟨0,by omega⟩
  have hd₀ := singleton_cut_lower hv hvconn u
  obtain ⟨j₀,_⟩ := (Set.ncard_pos (cut K.graph {u}).toFinite).mp (show 0 < _ by omega)
  obtain ⟨i₀,_⟩ := hcls j₀
  let sgn (i) := E.flip i ^^ K.neg i
  have hsign (i) : (E.flip i ^^ sgn i) = K.neg i := by
    cases hf : E.flip i <;> cases hn : K.neg i <;> simp [sgn,hf,hn]
  have hcon : K.graph.Connected := fun a b ↦ by
    simpa [surviving] using hvconn ∅ (by simp) a (by simp) b (by simp)
  have hull {R : Type} [CommRing R] (x : ℕ → R) :
      (redraw b (E.graph K.graph) sgn).allows x ↔ ∃ g : Fin K.verts → R, ∀ j,
      classSum K (fun i ↦ x (b.label i)) j = gradient K.graph g j := by
    change (E.bag K.graph b.id b.label sgn).allows x ↔ _
    have he := E.allows K.graph b.id b.label sgn x
    simp_rw [hsign] at he
    simpa only [hcE,totals,classSum] using he
  refine ⟨E.connected u hcon,E.simple hs,fun hx ↦ ⟨(E.six_vertices hv hs hvconn hx).2,(E.six_vertices hv hs hvconn hx).1⟩,?_,hstar,?_,?_,?_⟩
  · intro i hi
    simp [sgn,hflip i hi]
  · intro M hm
    have rep : (redraw b (E.graph K.graph) sgn).represents M := by
      refine ⟨hm.1,?_⟩
      change BinaryMatroids.Represents (ratInc (E.graph K.graph)) M.dual
      apply cographic_same_tensions (G.tail i₀) (E.number (.inl (.inl u))) hg (E.connected u hcon)
        hm.1 (by simpa only [hG] using hm.2) b.neg sgn
      intro y
      rw [model_on_edges hG hk hinj]
      let x := Function.extend b.label y (fun _ ↦ 0)
      have he (i) : x (b.label i) = y i := hinj.extend_apply y _ i
      simpa only [redraw,Bag.allows,he,gradient] using (hull x).symm
    refine ⟨rep,fun l ↦ ?_⟩
    apply expanded_proper_triangle E hv hs hvconn hm.1 rep.2 (hstar l)
    · obtain ⟨f,hf⟩ := projection_bijection (c := K.cls) (S := S l) (by rw [show projectedSlots K.cls (S l) = _ from hc l,hcut,hS])
      intro i hi
      obtain ⟨j,hj⟩ := f.surjective ⟨i,hi⟩
      rw [hcE,← show (f j).val = i from congrArg Subtype.val hj,hf]
      simp
    · obtain ⟨f,hf⟩ := projection_bijection (c := K.cls) (S := S l) (by rw [show projectedSlots K.cls (S l) = _ from hc l,hcut,hS])
      rintro i hi k hk he
      obtain ⟨j,hj⟩ := f.surjective ⟨i,hi⟩
      obtain ⟨t,ht⟩ := f.surjective ⟨k,hk⟩
      have he' : K.cls (f j).val = K.cls (f t).val := by simpa only [hj,ht,← hcE] using he
      have : j = t := Subtype.ext (Option.some.inj (((hf j).symm.trans he').trans (hf t)))
      exact congrArg Subtype.val (hj.symm.trans ((congrArg f this).trans ht))
  · intro x
    exact (hk.2.2.2.2.2.2 x).trans (hull x).symm
  · intro x
    exact (Core.binary_model hk hinj x).trans (hull x).symm

/-! ### Installing a redrawn bag in its original position -/

private def mapBags (f : Bag → Bag) (T : SumTree) : SumTree := ⟨T.bags.map f,T.links⟩

private theorem mapBags_topology (T : SumTree) (f : Bag → Bag) (hid : ∀ b, (f b).id = b.id)
    (ht : T.topology) : (mapBags f T).topology := by
  have hh : Bag.id ∘ f = Bag.id := funext hid
  simpa only [SumTree.topology,mapBags,List.map_map,hh] using ht

private theorem mapBags_labels {n : ℕ} (T : SumTree) (f : Bag → Bag) (hid : ∀ b, (f b).id = b.id)
    (hl : ∀ b, (f b).labels = b.labels) (ht : T.labelling n)
    (hs : ∀ b ∈ T.bags, Function.Injective (f b).label ∧ ∀ i, (f b).label i < n → (f b).neg i = false) :
    (mapBags f T).labelling n := by
  refine ⟨?_,?_,ht.2.2.1,ht.2.2.2.1,?_⟩
  · rintro _ hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact hs b hb
  · intro i
    obtain ⟨b,⟨hb,hi⟩,hub⟩ := ht.2.1 i
    refine ⟨f b,⟨List.mem_map_of_mem hb,hl b ▸ hi⟩,?_⟩
    rintro _ ⟨hmem,hm⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hmem
    exact congrArg f (hub c ⟨hc,hl c ▸ hm⟩)
  · rintro _ hm a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    simpa only [hl,hid,mapBags] using ht.2.2.2.2 b hb a ha

private theorem one_trace {R : Type} [CommRing R] {b c : Bag} (he : ∀ y : ℕ → R, b.allows y ↔ c.allows y)
    (D : Set ℕ) (x : ℕ → R) : patchTrace [b] D x ↔ patchTrace [c] D x := by
  simp only [patchTrace,List.mem_singleton,forall_eq,he]

open scoped Classical in
private noncomputable def redrawTree (T : SumTree) (b c : Bag) := mapBags (fun x ↦ if x = b then c else x) T

private theorem patch_redraw_at {n : ℕ} {T : SumTree} {b : Bag} (hb : b ∈ T.bags) (ht : T.topology)
    (hl : T.labelling n) {c : Bag} (hid : c.id = b.id) (hs : c.labels = b.labels)
    (hc : Function.Injective c.label ∧ ∀ i, c.label i < n → c.neg i = false)
    (hz : ∀ y : ℕ → ℤ, b.allows y ↔ c.allows y) (hf : ∀ y : ℕ → F₂, b.allows y ↔ c.allows y) :
    let U := redrawTree T b c
    Patch n T U [b] [c] [] [] ∧ U.links = T.links ∧
      (∀ x, x ∈ U.bags ↔ x = c ∨ x ∈ T.bags ∧ x ≠ b) := by
  classical
  let f (x : Bag) := if x = b then c else x
  let U := mapBags f T
  have hId (x) : (f x).id = x.id := by by_cases h : x = b <;> simp [f,h,hid]
  have hLab (x) : (f x).labels = x.labels := by by_cases h : x = b <;> simp [f,h,hs]
  have hsign (x) (hx : x ∈ T.bags) :
      Function.Injective (f x).label ∧ ∀ i, (f x).label i < n → (f x).neg i = false := by
    by_cases h : x = b
    · rw [show f x = c from if_pos h]
      exact hc
    · rw [show f x = x from if_neg h]
      exact hl.1 x hx
  have hperm := List.perm_cons_erase hb
  have hn : b ∉ T.bags.erase b := List.Nodup.not_mem_erase (List.Nodup.of_map Bag.id ht.2.1)
  have hkept : (T.bags.erase b).map f = T.bags.erase b := by
    conv_rhs => rw [← List.map_id (l := T.bags.erase b)]
    apply List.map_congr_left
    intro x hx
    simp [f,show x ≠ b from fun h ↦ hn (h ▸ hx)]
  have hbperm : U.bags.Perm (c :: T.bags.erase b) := by
    simpa only [U,mapBags,List.map_cons,show f b = c by simp [f],hkept] using hperm.map f
  refine ⟨⟨mapBags_topology T f hId ht,mapBags_labels T f hId hLab hl hsign,
    ⟨T.bags.erase b,hperm,hbperm⟩,⟨T.links,T.links,List.Perm.refl _,List.Perm.refl _,?_⟩,?_,
    one_trace hz _,one_trace hf _⟩,rfl,?_⟩
  · apply List.forall₂_same.mpr
    intro l _
    simp [reroutes,hid]
  · simp [patchLabels,hs,linkLabels]
  · intro x
    change x ∈ U.bags ↔ _
    rw [hbperm.mem_iff,List.mem_cons]
    by_cases h : x = b
    · simp [h,hn]
    · simp [List.mem_erase_of_ne h,h]

/-! ### Euler's equality for the explicit link tree -/

private theorem graph_tree_count {G : Graph v e} (u : Fin v) (hc : G.Connected) :
    (∀ i, ¬ G.joined {i}ᶜ (G.tail i) (G.head i)) ↔ e + 1 = v := by
  classical
  obtain ⟨M,⟨hg,hr⟩,_⟩ := BinaryMatroids.exists_column_matroid (ratInc G) univ
  have hrank (S : Set (Fin e)) (h : ∀ a b, G.joined S a b) : BinaryMatroids.rank M S + 1 = v := by
    simpa only [(connected_iff_one G u S).mp h] using
      graphic_rank_components G hr (S := S) (by simp [hg])
  have hfull := hrank univ hc
  constructor
  · intro hb
    obtain ⟨B,hB⟩ := M.exists_isBase
    have he : BinaryMatroids.rank M B = BinaryMatroids.rank M univ := by simp [BinaryMatroids.rank,hB.eRk_eq_eRank]
    have hcon : ∀ a b, G.joined B a b := by
      apply (connected_iff_one G u B).mpr
      have h := graphic_rank_components G hr (S := B) (by simp [hg])
      omega
    have hBU : B = univ := by
      apply Set.eq_univ_of_forall
      intro i
      by_contra hi
      exact hb i (joined_hom id (S := B) (P := ({i}ᶜ : Set (Fin e))) (fun k hk ↦
        .rel _ _ ⟨k,fun he ↦ hi (he ▸ hk),rfl,rfl⟩) (hcon _ _))
    have hcard := BinaryMatroids.indep_iff_rank.mp hB.indep
    rw [hBU] at hcard
    rw [hcard] at hfull
    simpa using hfull
  · intro he i hi
    have hcon : ∀ a b, G.joined {i}ᶜ a b := fun a b ↦ joined_hom id (fun k _ ↦ by
      by_cases h : k = i
      · simpa only [h,id_eq] using hi
      · exact .rel _ _ ⟨k,h,rfl,rfl⟩) (hc a b)
    have hbound : BinaryMatroids.rank M ({i}ᶜ) ≤ (({i}ᶜ : Set (Fin e))).ncard := by
      rw [← Nat.cast_le (α := ℕ∞),BinaryMatroids.cast_rank,Set.Finite.cast_ncard_eq (toFinite _)]
      exact M.eRk_le_encard _
    have hcount : 1 + (({i}ᶜ : Set (Fin e))).ncard = e := by simpa using (ncard_add_ncard_compl ({i} : Set (Fin e)))
    have h := hrank _ hcon
    omega

private def bagAt (T : SumTree) (i : Fin T.bags.length) : ℕ := T.bags[i].id
private def linkAt (T : SumTree) (i : Fin T.links.length) : Link := T.links[i]

private theorem bagAt_range (T : SumTree) (a : ℕ) : a ∈ T.bags.map Bag.id ↔ a ∈ range (bagAt T) := by
  constructor
  · rintro h
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i,hi⟩,congrArg Bag.id he⟩
  · rintro ⟨j,rfl⟩
    exact List.mem_map_of_mem (List.getElem_mem ..)

private theorem bagAt_injective {T : SumTree} (hd : (T.bags.map Bag.id).Nodup) : Function.Injective (bagAt T) := by
  intro i j he
  have hh := List.nodup_iff_injective_getElem.mp hd
  let f (k : Fin T.bags.length) : Fin (T.bags.map Bag.id).length := ⟨k.val,by simpa using k.isLt⟩
  apply Fin.ext
  have h : f i = f j := hh (by simpa [f,bagAt] using he)
  exact congrArg (fun k : Fin (T.bags.map Bag.id).length ↦ k.val) h

private def Endpoints (T : SumTree) : Prop :=
  ∀ l ∈ T.links, l.left ∈ T.bags.map Bag.id ∧ l.right ∈ T.bags.map Bag.id

private noncomputable def indexGraph (T : SumTree) [Nonempty (Fin T.bags.length)] :
    Graph T.bags.length T.links.length :=
  ⟨fun j ↦ Function.invFun (bagAt T) (linkAt T j).left,
   fun j ↦ Function.invFun (bagAt T) (linkAt T j).right⟩

private theorem index_ends {T : SumTree} [Nonempty (Fin T.bags.length)] (he : Endpoints T) (j) :
    bagAt T ((indexGraph T).tail j) = (linkAt T j).left ∧ bagAt T ((indexGraph T).head j) = (linkAt T j).right := by
  obtain ⟨hl,hr⟩ := he (linkAt T j) (List.getElem_mem ..)
  exact ⟨Function.invFun_eq ((bagAt_range ..).mp hl),Function.invFun_eq ((bagAt_range ..).mp hr)⟩

private theorem index_reach {T : SumTree} [Nonempty (Fin T.bags.length)]
    (hd : (T.bags.map Bag.id).Nodup) (he : Endpoints T) (ls : List Link) (S : Set (Fin T.links.length))
    (hS : ∀ j ∈ S, linkAt T j ∈ ls) (hl : ∀ l ∈ ls, ∃ j ∈ S, linkAt T j = l) (a b) :
    (indexGraph T).joined S a b ↔ joined ls (bagAt T a) (bagAt T b) := by
  let f := Function.invFun (bagAt T)
  have hf := Function.leftInverse_invFun (bagAt_injective hd)
  constructor
  · intro h
    induction h with
    | rel _ _ hh =>
      obtain ⟨j,hj,rfl,rfl⟩ := hh
      rw [(index_ends he j).1,(index_ends he j).2]
      exact joined_link (hS j hj)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · have go (c d) (h : joined ls c d) : (indexGraph T).joined S (f c) (f d) := by
      induction h with
      | rel _ _ hh =>
        obtain ⟨l,hm,rfl,rfl⟩ := hh
        obtain ⟨j,hj,rfl⟩ := hl l hm
        exact .rel _ _ ⟨j,hj,rfl,rfl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    intro h
    simpa only [f,hf _] using go _ _ h

private theorem linkAt_surj {T : SumTree} {l : Link} (hl : l ∈ T.links) :
    ∃ j, linkAt T j = l := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hl
  exact ⟨⟨j,hj⟩,he⟩

private theorem tree_count_iff {T : SumTree} (hn : T.bags.map Bag.id ≠ [])
    (hd : (T.bags.map Bag.id).Nodup) (hl : (T.links.map Link.id).Nodup)
    (he : Endpoints T) (hc : ∀ a ∈ T.bags.map Bag.id, ∀ b ∈ T.bags.map Bag.id, joined T.links a b) :
    T.topology ↔ T.links.length + 1 = T.bags.length := by
  have hn' : 0 < T.bags.length := by
    have := List.length_pos_iff.mpr hn
    simpa using this
  let u : Fin T.bags.length := ⟨0,hn'⟩
  letI : Nonempty (Fin T.bags.length) := ⟨u⟩
  have hcG : (indexGraph T).Connected := by
    intro a b
    exact (index_reach hd he _ univ (fun j _ ↦ List.getElem_mem ..) (fun l hm ↦ by
      obtain ⟨j,rfl⟩ := linkAt_surj hm
      exact ⟨j,mem_univ _,rfl⟩) a b).mpr (hc _ ((bagAt_range ..).mpr ⟨a,rfl⟩)
        _ ((bagAt_range ..).mpr ⟨b,rfl⟩))
  have hidx (j k : Fin T.links.length) : (linkAt T j).id = (linkAt T k).id ↔ j = k := by
    constructor
    · intro hh
      have heq := List.inj_on_of_nodup_map hl (List.getElem_mem ..) (List.getElem_mem ..) hh
      exact (List.nodup_iff_injective_getElem.mp (List.Nodup.of_map Link.id hl)) heq
    · rintro rfl
      rfl
  have hdrop (j : Fin T.links.length) :
      (indexGraph T).joined {j}ᶜ ((indexGraph T).tail j) ((indexGraph T).head j) ↔
      joined (without T.links (linkAt T j)) (linkAt T j).left (linkAt T j).right := by
    rw [← (index_ends he j).1, ← (index_ends he j).2]
    apply index_reach hd he
    · intro k hk
      exact List.mem_filter.mpr ⟨List.getElem_mem ..,by simpa [hidx] using hk⟩
    · intro l hm
      obtain ⟨hl',hne⟩ := List.mem_filter.mp hm
      obtain ⟨k,rfl⟩ := linkAt_surj hl'
      exact ⟨k,by simpa [hidx] using hne,rfl⟩
  rw [← graph_tree_count u hcG]
  constructor
  · intro ht j h
    exact (ht.2.2.2.1 _ (List.getElem_mem ..)).2.2 ((hdrop j).mp h)
  · intro h
    refine ⟨hn,hd,hl,fun l hm ↦ ⟨(he l hm).1,(he l hm).2,?_⟩,hc⟩
    obtain ⟨j,rfl⟩ := linkAt_surj hm
    exact mt (hdrop j).mpr (h j)

private structure Layout (T U : SumTree) (old new : List Bag) (removed added : List Link) where
  kept : List Bag
  before : List Link
  after : List Link
  oldBags : T.bags.Perm (old ++ kept)
  newBags : U.bags.Perm (new ++ kept)
  oldLinks : T.links.Perm (removed ++ before)
  newLinks : U.links.Perm (added ++ after)
  pairs : List.Forall₂ (reroutes old new) before after

private theorem pair_back {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_,List.mem_cons_self,hr⟩
    · obtain ⟨x,hx,hr'⟩ := ih hy
      exact ⟨x,List.mem_cons_of_mem _ hx,hr'⟩

private theorem Layout.topology {T U : SumTree} {old new : List Bag} {removed added : List Link}
    (F : Layout T U old new removed added) (ht : T.topology)
    (ho : ∃ i, i ∈ old.map Bag.id) (hn : ∃ i, i ∈ new.map Bag.id)
    (hub : ℕ) (hjoin : ∀ d ∈ new.map Bag.id, joined added hub d)
    (hi : InternalEnds old removed) (ha : InternalEnds new added)
    (hb : (U.bags.map Bag.id).Nodup) (hl : (U.links.map Link.id).Nodup)
    (hcount : added.length + old.length = removed.length + new.length) : U.topology := by
  classical
  have oldids := F.oldBags.map Bag.id
  have newids := F.newBags.map Bag.id
  rw [List.map_append] at oldids newids
  have hdis := (List.nodup_append'.mp (oldids.nodup_iff.mp ht.2.1)).2.2
  have addsub {l} (hl : l ∈ added) : l ∈ U.links := F.newLinks.mem_iff.mpr (List.mem_append_left _ hl)
  have loc {a} (hm : a ∈ new.map Bag.id) : joined U.links hub a :=
    joined_mono_links (fun _ h ↦ addsub h) (hjoin _ hm)
  let f (a : ℕ) := if a ∈ old.map Bag.id then hub else a
  have joinEnd {a d : ℕ} (he : if a ∈ old.map Bag.id then d ∈ new.map Bag.id else d = a) :
      joined U.links (f a) d := by
    by_cases h : a ∈ old.map Bag.id
    · exact (show f a = hub from if_pos h).symm ▸ loc (by simpa only [ite_eq_left h] using he)
    · have hd : d = a := by simpa only [ite_eq_right h] using he
      rw [show f a = a from if_neg h,hd]
      exact joined_self _ _
  have liftEdge (l) (hl : l ∈ T.links) : joined U.links (f l.left) (f l.right) := by
    rcases List.mem_append.mp (F.oldLinks.mem_iff.mp hl) with h | h
    · rw [show f l.left = hub from if_pos (hi l h).1,show f l.right = hub from if_pos (hi l h).2]
      exact joined_self _ _
    · obtain ⟨k,hk,hr⟩ := rerouted_member F.pairs h
      exact joined_cat (joinEnd hr.2.2.1) (joined_cat (joined_link (F.newLinks.mem_iff.mpr
          (List.mem_append_right _ hk))) (joined_rev (joinEnd hr.2.2.2)))
  have cover (d) (hd : d ∈ U.bags.map Bag.id) : ∃ a ∈ T.bags.map Bag.id, joined U.links (f a) d := by
    rcases List.mem_append.mp (newids.mem_iff.mp hd) with h | h
    · obtain ⟨i,hi⟩ := ho
      exact ⟨i,oldids.mem_iff.mpr (List.mem_append_left _ hi),by rw [show f i = hub from if_pos hi]; exact loc h⟩
    · exact ⟨d,oldids.mem_iff.mpr (List.mem_append_right _ h),by
        rw [show f d = d from if_neg (fun hh ↦ hdis hh h)]; exact joined_self _ _⟩
  have hU (d) (hd : d ∈ new.map Bag.id) : d ∈ U.bags.map Bag.id :=
    newids.mem_iff.mpr (List.mem_append_left _ hd)
  have h' {a d} (hm : a ∈ T.bags.map Bag.id)
      (he : if a ∈ old.map Bag.id then d ∈ new.map Bag.id else d = a) : d ∈ U.bags.map Bag.id := by
    by_cases h : a ∈ old.map Bag.id
    · exact hU d (by simpa only [ite_eq_left h] using he)
    · have hd : d = a := by simpa only [ite_eq_right h] using he
      exact hd ▸ newids.mem_iff.mpr (List.mem_append_right _
        ((List.mem_append.mp (oldids.mem_iff.mp hm)).resolve_left h))
  have ends : Endpoints U := by
    intro k hk
    rcases List.mem_append.mp (F.newLinks.mem_iff.mp hk) with h | h
    · exact ⟨hU _ (ha k h).1,hU _ (ha k h).2⟩
    · obtain ⟨l,hl,hr⟩ := pair_back F.pairs h
      have he := ht.2.2.2.1 l (F.oldLinks.mem_iff.mpr (List.mem_append_right _ hl))
      exact ⟨h' he.1 hr.2.2.1,h' he.2.1 hr.2.2.2⟩
  have hnon : U.bags.map Bag.id ≠ [] := by
    obtain ⟨i,hi⟩ := hn
    exact List.ne_nil_of_mem (hU i hi)
  apply (tree_count_iff hnon hb hl ends (fun a ha b hb ↦ ?_)).mpr
  · have he := (tree_count_iff ht.1 ht.2.1 ht.2.2.1
        (fun l hm ↦ ⟨(ht.2.2.2.1 l hm).1,(ht.2.2.2.1 l hm).2.1⟩) ht.2.2.2.2).mp ht
    have h₁ := F.oldBags.length_eq
    have h₂ := F.newBags.length_eq
    have h₃ := F.oldLinks.length_eq
    have h₄ := F.newLinks.length_eq
    have h₅ := F.pairs.length_eq
    simp only [List.length_append] at *
    omega
  · obtain ⟨c,hc,h₁⟩ := cover a ha
    obtain ⟨d,hd,h₂⟩ := cover b hb
    exact joined_cat (joined_rev h₁) (joined_cat (joined_map_links f liftEdge (ht.2.2.2.2 c hc d hd)) h₂)

private theorem Layout.patch {n : ℕ} {T U : SumTree} {old new : List Bag} {removed added : List Link}
    (F : Layout T U old new removed added) (ht : U.topology) (hl : U.labelling n)
    (he : patchLabels old \ linkLabels removed = patchLabels new \ linkLabels added)
    (hz : ∀ x : ℕ → ℤ, patchTrace old (patchLabels old \ linkLabels removed) x ↔
      patchTrace new (patchLabels old \ linkLabels removed) x)
    (hf : ∀ x : ℕ → F₂, patchTrace old (patchLabels old \ linkLabels removed) x ↔
      patchTrace new (patchLabels old \ linkLabels removed) x) : Patch n T U old new removed added :=
  ⟨ht,hl,⟨F.kept,F.oldBags,F.newBags⟩,⟨F.before,F.after,F.oldLinks,F.newLinks,F.pairs⟩,he,hz,hf⟩

/-! ### Explicit lists of class-labelled occurrences -/

private structure Slot (e : ℕ) where
  key : ℕ
  cls : Option (Fin e)
  neg : Bool

private def slotsOf {b : Bag} (K : Core b) : List (Slot K.edges) :=
  List.ofFn fun i ↦ ⟨b.label i,K.cls i,K.neg i⟩

private def slotValues {R : Type} [CommRing R] (xs : List (Slot e)) (x : ℕ → R) (j : Fin e) :=
  (xs.map fun a ↦ if a.cls = some j then signed a.neg (x a.key) else 0).sum

private def fitsSlots {R : Type} [CommRing R] (G : Graph v e) (xs : List (Slot e)) (x : ℕ → R) : Prop :=
  ∃ g, slotValues xs x = gradient G g

private theorem slotValues_fin {R : Type} [CommRing R] (xs : List (Slot e)) (x : ℕ → R) (j : Fin e) :
    slotValues xs x j = ∑ i : Fin xs.length,
      if xs[i].cls = some j then signed xs[i].neg (x xs[i].key) else 0 := by
  rw [slotValues,← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl
  simp

private theorem slotsOf_values {b : Bag} {R : Type} [CommRing R] (K : Core b) (x : ℕ → R) (j) :
    slotValues (slotsOf K) x j = classSum K (fun i ↦ x (b.label i)) j := by
  simp [slotsOf,slotValues,List.map_ofFn,List.sum_ofFn,classSum]

private theorem Core.slots_int {b : Bag} {K : Core b} (hk : K.models) (x : ℕ → ℤ) :
    b.allows x ↔ fitsSlots K.graph (slotsOf K) x := by
  simpa only [fitsSlots,funext_iff,slotsOf_values,classSum,gradient] using hk.2.2.2.2.2.2 x

private theorem Core.slots_binary {b : Bag} {K : Core b} (hk : K.models) (hi : Function.Injective b.label) (x : ℕ → F₂) :
    b.allows x ↔ fitsSlots K.graph (slotsOf K) x := by
  simpa only [fitsSlots,funext_iff,slotsOf_values] using Core.binary_model hk hi x

private theorem slotValues_append {R : Type} [CommRing R] (xs ys : List (Slot e)) (x : ℕ → R) (j) :
    slotValues (xs ++ ys) x j = slotValues xs x j + slotValues ys x j := by
  simp [slotValues]

private theorem slotValues_perm {R : Type} [CommRing R] {xs ys : List (Slot e)} (h : xs.Perm ys) (x : ℕ → R) :
    slotValues xs x = slotValues ys x := funext fun _ ↦ (h.map _).sum_eq

private theorem slotKeys_mem (xs : List (Slot e)) (j : ℕ) :
    j ∈ xs.map Slot.key ↔ ∃ i : Fin xs.length, xs[i].key = j := by
  constructor
  · intro h
    obtain ⟨a,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i,hi⟩,congrArg Slot.key he⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map_of_mem (List.getElem_mem ..)

private def HasClasses (xs : List (Slot e)) : Prop := ∀ j, ∃ a ∈ xs, a.cls = some j

private structure Realizes (G : Graph v e) (xs : List (Slot e)) (id : ℕ) where
  bag : Bag
  core : Core bag
  models : core.models
  id_eq : bag.id = id
  ordering : Fin bag.edges ≃ Fin xs.length
  labels : ∀ i, bag.label i = xs[ordering i].key
  localSigns : ∀ i, bag.neg i = false
  vertices_eq : core.verts = v
  edges_eq : core.edges = e
  vertex : Fin core.verts ≃ Fin v
  edge : Fin core.edges ≃ Fin e
  tails : ∀ j, vertex (core.graph.tail j) = G.tail (edge j)
  heads : ∀ j, vertex (core.graph.head j) = G.head (edge j)
  classes : ∀ i, (core.cls i).map edge = xs[ordering i].cls
  signedModel : ∀ (R : Type) [CommRing R] (x : ℕ → R), bag.allows x ↔ fitsSlots G xs x
  display : ∃ (w : ℕ) (H : Graph w bag.edges), bag.rep = .cographic w H ∧ H.Connected ∧ SimpleGraphDisplay H ∧
    (xs.length ≤ 6 → w = 4 ∧ bag.edges = 6)

private noncomputable def realize {G : Graph v e} (hv : 4 ≤ v) (hs : SimpleGraphDisplay G)
    (hc : VertexConnected G) (xs : List (Slot e)) (hall : HasClasses xs) (id : ℕ) : Realizes G xs id := by
  classical
  let u : Fin v := ⟨0,by omega⟩
  let c (i : Fin xs.length) := xs[i].cls
  let sg (i : Fin xs.length) := xs[i].neg
  have hcls (j : Fin e) : ∃ i, c i = some j := by
    obtain ⟨a,ha,hj⟩ := hall j
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i,hi⟩,hj⟩
  let noReq (j : Fin e) : Option (Fiber c (some j)) := none
  let h := selectedExpansion c hcls noReq noReq (by simp [noReq]) u sg
  let E := h.val
  have he : E.cls = c := h.property.1
  have hf : E.flip = sg := h.property.2.1
  let lab (i : Fin xs.length) := xs[i].key
  let neg (_ : Fin xs.length) := false
  let b := E.bag G id lab neg
  let K := E.core G id lab neg
  refine ⟨b,K,E.models G hv hs hc id lab neg,rfl,Equiv.refl _,fun _ ↦ rfl,fun _ ↦ rfl,
    rfl,rfl,Equiv.refl _,Equiv.refl _,fun _ ↦ rfl,fun _ ↦ rfl,fun i ↦ ?_,?_,?_⟩
  · change (E.cls i).map (fun j ↦ j) = c i
    rw [congrFun he i]
    cases c i <;> rfl
  · intro R inst x
    simpa only [he,hf,neg,Bool.xor_false,totals,slotValues_fin,c,sg,lab,fitsSlots,funext_iff]
      using E.allows G id lab neg x
  · have hG : G.Connected := fun a b ↦ by simpa [surviving] using hc ∅ (by simp) a (by simp) b (by simp)
    exact ⟨_,E.graph G,rfl,E.connected u hG,E.simple hs,fun hm ↦ ⟨(E.six_vertices hv hs hc hm).2,
      (E.six_vertices hv hs hc hm).1⟩⟩

private def slotProjection (xs : List (Slot e)) (S : Set ℕ) : Set (Fin e) :=
  {j | ∃ a ∈ xs, a.key ∈ S ∧ a.cls = some j}

private theorem Realizes.labels_eq {G : Graph v e} {xs : List (Slot e)} {id : ℕ}
    (F : Realizes G xs id) : F.bag.labels = {j | j ∈ xs.map Slot.key} := by
  ext i
  change i ∈ F.bag.labels ↔ i ∈ xs.map Slot.key
  rw [slotKeys_mem]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨F.ordering j,(F.labels j).symm⟩
  · rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩ := F.ordering.surjective j
    exact ⟨k,(F.labels k).trans hj⟩

private theorem Realizes.projection {G : Graph v e} {xs : List (Slot e)} {id : ℕ}
    (F : Realizes G xs id) (S : Set ℕ) :
    F.edge '' (F.core.projection S) = slotProjection xs S := by
  ext j
  constructor
  · rintro ⟨l,⟨i,hi,hc⟩,rfl⟩
    refine ⟨xs[F.ordering i],List.getElem_mem ..,F.labels i ▸ hi,(F.classes i).symm.trans ?_⟩
    rw [hc]; rfl
  · rintro ⟨a,hm,ha,hc⟩
    obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨i,hi⟩ := F.ordering.surjective ⟨k,hk⟩
    have he' : xs[F.ordering i] = a := (congrArg (fun k : Fin xs.length ↦ xs[k]) hi).trans he
    have hcls := (F.classes i).trans ((congrArg Slot.cls he').trans hc)
    cases hh : F.core.cls i with
    | none => simp [hh] at hcls
    | some l =>
      exact ⟨l,⟨i,(F.labels i).trans (congrArg Slot.key he') ▸ ha,hh⟩,by simpa [hh] using hcls⟩

open scoped Classical in
private noncomputable def lowerEdge (S : Set (Fin e)) (j : Fin e) : Option (Fin (Nat.card S)) :=
  if h : j ∈ S then some ((sortedIndex S) ⟨j,h⟩) else none

private theorem lowerEdge_eq {S : Set (Fin e)} {j k} :
    lowerEdge S j = some k ↔ j = keptEdge S k := by
  classical
  by_cases h : j ∈ S
  · simp only [lowerEdge,h,dite_true,Option.some.injEq,keptEdge,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,Function.Embedding.coe_subtype]
    exact ⟨fun he ↦ congrArg Subtype.val ((sortedIndex S).apply_eq_iff_eq_symm_apply.mp he),
      fun he ↦ (sortedIndex S).apply_eq_iff_eq_symm_apply.mpr (Subtype.ext he)⟩
  · have hn : j ≠ keptEdge S k := fun he ↦ h (he ▸ ((sortedIndex S).symm k).property)
    simp only [lowerEdge,dite_eq_right h,reduceCtorEq,false_iff]
    exact hn

private noncomputable def lowerSlot (S : Set (Fin e)) (a : Slot e) : Slot (Nat.card S) :=
  ⟨a.key,a.cls.bind (lowerEdge S),a.neg⟩

private theorem lowerSlot_some {S : Set (Fin e)} {a : Slot e} {k} :
    (lowerSlot S a).cls = some k ↔ a.cls = some (keptEdge S k) := by
  cases h : a.cls <;> simp only [lowerSlot,h,Option.bind_none,Option.bind_some,Option.some.injEq,reduceCtorEq,iff_self]
  exact lowerEdge_eq

private theorem lowerSlot_map {S : Set (Fin e)} {a : Slot e} (hs : ∀ j, a.cls = some j → j ∈ S) :
    (lowerSlot S a).cls.map (keptEdge S) = a.cls := by
  cases h : a.cls with
  | none => simp [lowerSlot,h]
  | some j =>
    obtain ⟨k,hk⟩ := (range_keptEdge S).symm ▸ hs j h
    rw [show (lowerSlot S a).cls = some k from lowerSlot_some.mpr (hk ▸ h),Option.map_some,hk]

private theorem lowerSlot_values {R : Type} [CommRing R] (S : Set (Fin e)) (xs : List (Slot e))
    (x : ℕ → R) (k) : slotValues (xs.map (lowerSlot S)) x k = slotValues xs x (keptEdge S k) := by
  simp only [slotValues,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  dsimp only [Function.comp_apply]
  by_cases h : a.cls = some (keptEdge S k)
  · simp only [ite_eq_left (lowerSlot_some.mpr h),ite_eq_left h]; rfl
  · simp only [ite_eq_right (mt lowerSlot_some.mp h),ite_eq_right h]

private theorem lowerSlot_projection (S : Set (Fin e)) (xs : List (Slot e)) (D : Set ℕ) :
    slotProjection (xs.map (lowerSlot S)) D = keptEdge S ⁻¹' slotProjection xs D := by
  ext k
  constructor
  · rintro ⟨a,hm,ha,hc⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨t,ht,ha,lowerSlot_some.mp hc⟩
  · rintro ⟨t,ht,hD,hcls⟩
    exact ⟨_,List.mem_map_of_mem ht,hD,lowerSlot_some.mpr hcls⟩

private theorem lowerSlot_fits {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (xs : List (Slot e)) (x : ℕ → R) :
    fitsSlots (capGraph G A) (xs.map (lowerSlot (CapEdges G A))) x ↔
      ∃ (p : Fin v → R) (a : R), (∀ w ∉ A, p w = a) ∧
        ∀ j ∈ CapEdges G A, slotValues xs x j = gradient G p j := by
  rw [fitsSlots,cap_lattice]
  simp only [lowerSlot_values]
  refine exists_congr fun p ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h j hj
    obtain ⟨k,rfl⟩ := (range_keptEdge (CapEdges G A)).symm ▸ hj
    exact h k
  · intro h j
    exact h _ ((sortedIndex (CapEdges G A)).symm j).property

private theorem realizes_capped {b : Bag} (K : Core b) {A : Set (Fin K.verts)} (ha : Aᶜ.Nonempty)
    (xs : List (Slot K.edges)) {id : ℕ} {l : Link}
    (F : Realizes (capGraph K.graph A) (xs.map (lowerSlot (CapEdges K.graph A))) id)
    (hstay : ∀ a ∈ xs, ∀ j, a.cls = some j → j ∈ CapEdges K.graph A)
    (hmatch : ∀ i a, a ∈ xs → b.label i = a.key → a.cls = K.cls i)
    (hfresh : slotProjection xs l.labels = cut K.graph A) : Capped K A F.core l := by
  let S := CapEdges K.graph A
  let q := F.vertex.symm ∘ capVertex A
  let lift := F.edge.toEmbedding.trans (keptEdge S)
  have hcomp (j) : lift j = keptEdge S (F.edge j) := rfl
  refine ⟨F.models,q,lift,F.vertex.symm.surjective.comp (capVertex_surjective ha),?_,?_,?_,?_,?_⟩
  · intro u w
    simp only [q,Function.comp_apply,F.vertex.symm.injective.eq_iff,capVertex_eq]
  · change range (keptEdge S ∘ F.edge) = S
    rw [Set.range_comp,F.edge.surjective.range_eq,Set.image_univ,range_keptEdge]
  · intro j
    refine Or.inl ⟨?_,?_⟩
    · exact F.vertex.symm_apply_eq.mpr (F.tails j).symm |>.symm
    · exact F.vertex.symm_apply_eq.mpr (F.heads j).symm |>.symm
  · intro i j he
    let k := F.ordering j
    have hk : k.val < xs.length := calc
      k.val < (xs.map (lowerSlot S)).length := k.isLt
      _ = xs.length := List.length_map _
    let t := xs[k.val]
    have hp : (xs.map (lowerSlot S))[k] = lowerSlot S t := by
      change (xs.map (lowerSlot S))[k.val] = lowerSlot S xs[k.val]
      rw [List.getElem_map]
    have hm : t ∈ xs := List.getElem_mem ..
    have heq : b.label i = t.key := he.trans ((F.labels j).trans (congrArg Slot.key hp))
    have hcls := (F.classes j).trans (congrArg Slot.cls hp)
    rw [show (F.core.cls j).map lift = ((F.core.cls j).map F.edge).map (keptEdge S) by
      cases F.core.cls j <;> rfl, hcls,lowerSlot_map (hstay _ hm)]
    exact hmatch i _ hm heq
  · change (keptEdge S ∘ F.edge) '' F.core.projection l.labels = _
    rw [Set.image_comp,F.projection,lowerSlot_projection,hfresh,Set.image_preimage_eq_inter_range,range_keptEdge]
    exact Set.inter_eq_self_of_subset_left (by
      intro i hi
      change ¬ (_ ↔ _) at hi
      change _ ∨ _
      tauto)

private def capFit {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v)) (z : Fin e → R) : Prop :=
  ∃ (p : Fin v → R) (a : R), (∀ w ∉ A, p w = a) ∧ ∀ j ∈ CapEdges G A, z j = gradient G p j

private theorem capFit_left {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v)) (z : Fin e → R) :
    capFit G A z ↔ ∃ (p : Fin v → R) (a : R), internalFits G A z p ∧
      ∀ j : cut G A, refValue G A j (z j) = a - p (shoreEnd G A j) := by
  classical
  constructor
  · rintro ⟨p,a,hp,hz⟩
    refine ⟨p,a,fun i hi _ ↦ hz i (Or.inl hi),fun j ↦ ?_⟩
    have hm : j.val ∈ CapEdges G A := by
      have h := j.property
      change ¬ (_ ↔ _) at h
      change _ ∨ _
      tauto
    rw [hz _ hm,ref_gradient,hp _ (shoreEnd_other j)]
  · rintro ⟨p,a,hp,hz⟩
    let q (w) := if w ∈ A then p w else a
    refine ⟨q,a,fun w hw ↦ if_neg hw,fun i hi ↦ ?_⟩
    by_cases hx : i ∈ cut G A
    · let j : cut G A := ⟨i,hx⟩
      apply ref_injective G A i
      change refValue G A j (z j) = refValue G A j (gradient G q j)
      simpa only [ref_gradient,q,ite_eq_left (shoreEnd_mem j.property),ite_eq_right (shoreEnd_other j)] using hz j
    · have hsame : G.tail i ∈ A ↔ G.head i ∈ A := Classical.not_not.mp hx
      have ht := hi.elim id hsame.mpr
      simpa only [gradient,q,ite_eq_left ht,ite_eq_left (hsame.mp ht)] using hp i ht (hsame.mp ht)

private theorem capFit_right {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v)) (z : Fin e → R) :
    capFit G Aᶜ z ↔ ∃ (p : Fin v → R) (a : R), internalFits G Aᶜ z p ∧
      ∀ j : cut G A, refValue G A j (z j) = p (shoreEnd G Aᶜ j) - a := by
  classical
  rw [capFit_left]
  refine exists_congr fun p ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have h (i) : refValue G Aᶜ i (z i) = -(refValue G A i (z i)) := by
    by_cases ht : G.tail i ∈ A <;> simp [refValue,ht]
  constructor
  · intro H j
    have hh := H ⟨j.val,(cut_compl G A).symm ▸ j.property⟩
    rw [h] at hh
    exact eq_sub_of_add_eq (by linear_combination -hh)
  · intro H j
    have hh := H ⟨j.val,(cut_compl G A) ▸ j.property⟩
    rw [h]
    linear_combination -hh

open scoped Classical in
private noncomputable def refFlip (G : Graph v e) (A : Set (Fin v)) (j : Fin e) : Bool :=
  decide (G.tail j ∉ A)

private theorem ref_signed {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v)) (i) (x : R) :
    refValue G A i (signed (refFlip G A i) x) = x := by
  by_cases ht : G.tail i ∈ A <;> simp [refValue,refFlip,signed,ht]

private theorem ref_add {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v)) (i) (x y : R) :
    refValue G A i (x+y) = refValue G A i x + refValue G A i y := by
  by_cases ht : G.tail i ∈ A <;> simp [refValue,ht,add_comm]

private noncomputable def freshSlots (G : Graph v e) (A : Set (Fin v)) (idx : Fin 3 ≃ cut G A)
    (key : Fin 3 → ℕ) : List (Slot e) :=
  List.ofFn fun k ↦ ⟨key k,some (idx k).val,refFlip G A (idx k)⟩

private theorem freshSlots_inside {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) (x : ℕ → R) {j} (hj : j ∉ cut G A) :
    slotValues (freshSlots G A idx key) x j = 0 := by
  have hh (k : Fin 3) : (idx k).val ≠ j := fun he ↦ hj (he ▸ (idx k).property)
  simp [freshSlots,slotValues,List.map_ofFn,List.sum_ofFn,hh]

private theorem freshSlots_cross {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) (x : ℕ → R) (j : cut G A) :
    refValue G A j (slotValues (freshSlots G A idx key) x j) = x (key (idx.symm j)) := by
  obtain ⟨k,rfl⟩ := idx.surjective j
  have hinj : Function.Injective (fun k ↦ (idx k).val) := Subtype.val_injective.comp idx.injective
  simp only [freshSlots,slotValues,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Option.some.injEq,
    hinj.eq_iff,Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single k]
  · simp [ref_signed]
  · intro a _ ha
    simp [show (idx a).val ≠ (idx k).val from hinj.ne ha,ha]
  · simp

private structure BundleSlot where
  key : ℕ
  lane : Fin 3
  neg : Bool

private def bundleBag (id : ℕ) (xs : List BundleSlot) : Bag :=
  ⟨id,xs.length,.graphic 3 (bundleGraph (fun i ↦ xs[i].lane)),fun i ↦ xs[i].key,fun i ↦ xs[i].neg⟩

private def bundleValues {R : Type} [CommRing R] (xs : List BundleSlot) (x : ℕ → R) (j : Fin 3) :=
  (xs.map fun s ↦ if s.lane = j then signed s.neg (x s.key) else 0).sum

private theorem bundleBag_model {R : Type} [CommRing R] (id : ℕ) (xs : List BundleSlot) (x : ℕ → R) :
    (bundleBag id xs).allows x ↔ ∃ h : R, ∀ j, bundleValues xs x j = h := by
  change circulation (bundleGraph (fun i : Fin xs.length ↦ xs[i].lane)) (fun i ↦ signed xs[i].neg (x xs[i].key)) ↔ _
  rw [bundle_circulation]
  have hh (j) : bucket (fun i : Fin xs.length ↦ xs[i].lane) (fun i ↦ signed xs[i].neg (x xs[i].key)) j =
      bundleValues xs x j := by
    rw [bundleValues,← Fin.sum_univ_fun_getElem]
    unfold bucket
    apply Finset.sum_congr rfl
    simp
  simp only [hh]

private def bundleFresh (key : Fin 3 → ℕ) : List BundleSlot := List.ofFn fun k ↦ ⟨key k,k,true⟩

private theorem bundleFresh_value {R : Type} [CommRing R] (key : Fin 3 → ℕ) (x : ℕ → R) (j) :
    bundleValues (bundleFresh key) x j = -x (key j) := by
  fin_cases j <;> simp [bundleValues,bundleFresh,List.map_ofFn,List.sum_ofFn,signed]

private theorem bundle_append {R : Type} [CommRing R] (ls ks : List BundleSlot) (x : ℕ → R) (j) :
    bundleValues (ls ++ ks) x j = bundleValues ls x j + bundleValues ks x j := by simp [bundleValues]

open scoped Classical in
private noncomputable def bundleOld (G : Graph v e) (A : Set (Fin v)) (idx : Fin 3 ≃ cut G A)
    (a : Slot e) : BundleSlot :=
  if h : ∃ j : cut G A, a.cls = some j.val then
    ⟨a.key,idx.symm h.choose,refFlip G A h.choose ^^ a.neg⟩ else ⟨a.key,0,a.neg⟩

private theorem bundleOld_with {G : Graph v e} {A : Set (Fin v)} (idx : Fin 3 ≃ cut G A)
    (a : Slot e) (j : cut G A) (hj : a.cls = some j.val) :
    bundleOld G A idx a = ⟨a.key,idx.symm j,refFlip G A j ^^ a.neg⟩ := by
  have h : ∃ k : cut G A, a.cls = some k.val := ⟨j,hj⟩
  rw [bundleOld,dite_eq_left h]
  have he : h.choose = j := Subtype.ext (Option.some.inj (h.choose_spec.symm.trans hj))
  rw [he]

private theorem bundleOld_value {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    (idx : Fin 3 ≃ cut G A) (xs : List (Slot e))
    (hin : ∀ a ∈ xs, ∃ j : cut G A, a.cls = some j.val) (x : ℕ → R) (k : Fin 3) :
    bundleValues (xs.map (bundleOld G A idx)) x k = refValue G A (idx k) (slotValues xs x (idx k)) := by
  classical
  induction xs with
  | nil => simp [bundleValues,slotValues,refValue]
  | cons a xs ih =>
    obtain ⟨j,hj⟩ := hin a List.mem_cons_self
    have he := ih (fun t ht ↦ hin t (List.mem_cons_of_mem _ ht))
    simp only [bundleValues,slotValues,List.map_cons,List.sum_cons] at *
    rw [he,ref_add,bundleOld_with idx a j hj]
    by_cases hh : j = idx k
    · subst j
      simp only [hj,Equiv.symm_apply_apply,ite_true]
      cases h : a.neg <;> by_cases ht : G.tail (idx k).val ∈ A <;>
        simp [refFlip,refValue,signed,ht,h]
    · have h₁ : idx.symm j ≠ k := fun he ↦ hh (idx.symm_apply_eq.mp he)
      have h₂ : j.val ≠ (idx k).val := fun he ↦ hh (Subtype.ext he)
      simp [hj,h₁,h₂,refValue]

private def leftFit {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (z : Fin e → R) (s : cut G A → R) : Prop :=
  ∃ (p : Fin v → R) (a : R), internalFits G A z p ∧
    ∀ j : cut G A, refValue G A j (z j) + s j = a - p (shoreEnd G A j)

private def rightFit {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (z : Fin e → R) (s : cut G A → R) : Prop :=
  ∃ (p : Fin v → R) (a : R), internalFits G Aᶜ z p ∧
    ∀ j : cut G A, refValue G A j (z j) + s j = p (shoreEnd G Aᶜ j) - a

private def bundleFit {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v)) (z : Fin e → R)
    (s t : cut G A → R) : Prop :=
  ∃ h, ∀ j : cut G A, refValue G A j (z j) - s j - t j = h

private theorem attached_left {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) (xs : List (Slot e)) (x : ℕ → R) :
    capFit G A (slotValues (xs ++ freshSlots G A idx key) x) ↔
      leftFit G A (slotValues xs x) (fun j ↦ x (key (idx.symm j))) := by
  rw [capFit_left,leftFit]
  refine exists_congr fun p ↦ exists_congr fun a ↦ and_congr ?_ ?_
  · unfold internalFits
    apply forall_congr' fun i ↦ imp_congr_right fun ht ↦ imp_congr_right fun hh ↦ ?_
    have hn : i ∉ cut G A := fun h ↦ h (iff_of_true ht hh)
    simp only [slotValues_append,freshSlots_inside idx key x hn,add_zero]
  · simp only [slotValues_append,ref_add,freshSlots_cross]

private theorem attached_right {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) (xs : List (Slot e)) (x : ℕ → R) :
    capFit G Aᶜ (slotValues (xs ++ freshSlots G A idx key) x) ↔
      rightFit G A (slotValues xs x) (fun j ↦ x (key (idx.symm j))) := by
  rw [capFit_right,rightFit]
  refine exists_congr fun p ↦ exists_congr fun a ↦ and_congr ?_ ?_
  · unfold internalFits
    apply forall_congr' fun i ↦ imp_congr_right fun ht ↦ imp_congr_right fun hh ↦ ?_
    have hn : i ∉ cut G A := fun h ↦ h (iff_of_false ht hh)
    simp only [slotValues_append,freshSlots_inside idx key x hn,add_zero]
  · simp only [slotValues_append,ref_add,freshSlots_cross]

private theorem middle_two_fit {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (idx : Fin 3 ≃ cut G A) (s t : Fin 3 → ℕ) (xs : List (Slot e)) (id : ℕ) (x : ℕ → R)
    (hm : ∀ a ∈ xs, ∃ j : cut G A, a.cls = some j.val) :
    (bundleBag id (xs.map (bundleOld G A idx) ++ bundleFresh s ++ bundleFresh t)).allows x ↔
      bundleFit G A (slotValues xs x) (fun j ↦ x (s (idx.symm j))) (fun j ↦ x (t (idx.symm j))) := by
  rw [bundleBag_model,bundleFit]
  simp only [bundle_append,bundleFresh_value,bundleOld_value idx xs hm,← sub_eq_add_neg]
  refine exists_congr fun h ↦ ⟨fun H j ↦ ?_,fun H k ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using H (idx.symm j)
  · simpa only [Equiv.symm_apply_apply] using H (idx k)

private theorem middle_one_fit {R : Type} [CommRing R] (G : Graph v e) (A : Set (Fin v))
    (idx : Fin 3 ≃ cut G A) (t : Fin 3 → ℕ) (xs : List (Slot e)) (id : ℕ) (x : ℕ → R)
    (hm : ∀ a ∈ xs, ∃ j : cut G A, a.cls = some j.val) :
    (bundleBag id (xs.map (bundleOld G A idx) ++ bundleFresh t)).allows x ↔
      bundleFit G A (slotValues xs x) 0 (fun j ↦ x (t (idx.symm j))) := by
  rw [bundleBag_model,bundleFit]
  simp only [bundle_append,bundleFresh_value,bundleOld_value idx xs hm,← sub_eq_add_neg, Pi.zero_apply,sub_zero]
  refine exists_congr fun h ↦ ⟨fun H j ↦ ?_,fun H k ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using H (idx.symm j)
  · simpa only [Equiv.symm_apply_apply] using H (idx k)

private structure Routing {v e : ℕ} (G : Graph v e) (A : Set (Fin v)) (old : List (Slot e)) where
  left : List (Slot e)
  middle : List (Slot e)
  right : List (Slot e)
  all : old.Perm (left ++ middle ++ right)
  keepLeft : ∀ a ∈ left, ∀ j, a.cls = some j → j ∈ CapEdges G A
  keepRight : ∀ a ∈ right, ∀ j, a.cls = some j → j ∈ CapEdges G Aᶜ
  inMiddle : ∀ a ∈ middle, ∃ j : cut G A, a.cls = some j.val

private theorem missing_sum {R : Type} [CommRing R] (xs : List (Slot e)) (x : ℕ → R) (j)
    (hn : ∀ a ∈ xs, a.cls ≠ some j) : slotValues xs x j = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hh := ih (fun t ht ↦ hn t (List.mem_cons_of_mem _ ht))
    simpa [slotValues,hn a List.mem_cons_self] using hh

private theorem Routing.internal_values {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    {old : List (Slot e)} (P : Routing G A old) (x : ℕ → R) :
    (∀ j, G.tail j ∈ A → G.head j ∈ A → slotValues old x j = slotValues P.left x j) ∧
    (∀ j, G.tail j ∉ A → G.head j ∉ A → slotValues old x j = slotValues P.right x j) := by
  have hm (j) (hn : j ∉ cut G A) : slotValues P.middle x j = 0 := by
    apply missing_sum
    intro a ha he
    obtain ⟨k,hk⟩ := P.inMiddle a ha
    exact hn ((Option.some.inj (hk.symm.trans he)) ▸ k.property)
  have hv := slotValues_perm P.all x
  constructor
  · intro j ht hh
    have hn : j ∉ cut G A := fun h ↦ h (iff_of_true ht hh)
    have hr : slotValues P.right x j = 0 := missing_sum _ _ _ (fun a ha hj ↦
      (P.keepRight a ha j hj).elim (fun h ↦ h ht) (fun h ↦ h hh))
    simp only [hv,slotValues_append,hm j hn,hr,add_zero]
  · intro j ht hh
    have hn : j ∉ cut G A := fun h ↦ h (iff_of_false ht hh)
    have hl : slotValues P.left x j = 0 := missing_sum _ _ _ (fun a ha hj ↦ (P.keepLeft a ha j hj).elim ht hh)
    simp only [hv,slotValues_append,hm j hn,hl,zero_add]

private theorem Routing.local_two {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    {old : List (Slot e)} (P : Routing G A old) (x : ℕ → R) :
    fitsSlots G old x ↔ ∃ s t, leftFit G A (slotValues P.left x) s ∧
      rightFit G A (slotValues P.right x) t ∧ bundleFit G A (slotValues P.middle x) s t := by
  let ref (xs : List (Slot e)) (j : cut G A) := refValue G A j (slotValues xs x j)
  have hcross (j : cut G A) : refValue G A j (slotValues old x j) =
      ref P.left j + ref P.middle j + ref P.right j := by
    simp only [slotValues_perm P.all x,slotValues_append,ref_add,ref]
  rw [fitsSlots,two_arm_equations G A _ _ _ _ hcross]
  obtain ⟨hl,hr⟩ := P.internal_values x
  have leq (p) : internalFits G A (slotValues old x) p ↔ internalFits G A (slotValues P.left x) p := by
    unfold internalFits
    exact forall_congr' fun i ↦ imp_congr_right fun ht ↦ imp_congr_right fun hh ↦ by rw [hl i ht hh]
  have req (q) : internalFits G Aᶜ (slotValues old x) q ↔ internalFits G Aᶜ (slotValues P.right x) q := by
    unfold internalFits
    exact forall_congr' fun i ↦ imp_congr_right fun ht ↦ imp_congr_right fun hh ↦ by rw [hr i ht hh]
  constructor
  · rintro ⟨p,q,a,b,h,s,t,hp,hq,hs,ht,hm⟩
    exact ⟨s,t,⟨p,a,(leq p).mp hp,hs⟩,⟨q,b,(req q).mp hq,ht⟩,h,hm⟩
  · rintro ⟨s,t,⟨p,a,hp,hs⟩,⟨q,b,hq,ht⟩,h,hm⟩
    exact ⟨p,q,a,b,h,s,t,(leq p).mpr hp,(req q).mpr hq,hs,ht,hm⟩

private theorem Routing.local_one {R : Type} [CommRing R] {G : Graph v e} (hl : Loopless G)
    {u : Fin v} {old : List (Slot e)} (P : Routing G {u} old) (he : P.left = []) (x : ℕ → R) :
    fitsSlots G old x ↔ ∃ t, rightFit G {u} (slotValues P.right x) t ∧
      bundleFit G {u} (slotValues P.middle x) 0 t := by
  classical
  rw [P.local_two x,he]
  have hz (j) : refValue G {u} j (slotValues [] x j) = 0 := by simp [refValue,slotValues]
  have hend (j : cut G {u}) : shoreEnd G {u} j = u := shoreEnd_mem j.property
  constructor
  · rintro ⟨s,t,⟨p,a,_,hs⟩,hr,h,hm⟩
    have heq (j : cut G {u}) : s j = a - p u := by simpa only [hz,zero_add,hend] using hs j
    refine ⟨t,hr,h + (a - p u),fun j ↦ ?_⟩
    simp only [Pi.zero_apply,sub_zero]
    rw [← heq j]
    linear_combination hm j
  · rintro ⟨t,hr,hm⟩
    refine ⟨0,t,⟨fun _ ↦ 0,0,?_,fun j ↦ by simp [hz]⟩,hr,hm⟩
    intro i ht hh
    exact (hl i (ht.trans hh.symm)).elim

private theorem slotValues_congr {R : Type} [CommRing R] (xs : List (Slot e)) {x y : ℕ → R}
    (he : ∀ a ∈ xs, x a.key = y a.key) : slotValues xs x = slotValues xs y := by
  funext j
  unfold slotValues
  congr 1
  exact List.map_congr_left (fun a ha ↦ by rw [he a ha])

private theorem one_trace_all {R : Type} [CommRing R] (b : Bag) (x : ℕ → R) :
    patchTrace [b] b.labels x ↔ b.allows x := by
  constructor
  · rintro ⟨y,he,hy⟩
    exact (b.allows_congr he).mp (hy b List.mem_cons_self)
  · intro h
    exact ⟨x,fun _ _ ↦ rfl,fun c hc ↦ List.mem_singleton.mp hc ▸ h⟩

private theorem Routing.congr {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    {old : List (Slot e)} (P : Routing G A old) {x y : ℕ → R} (he : ∀ a ∈ old, x a.key = y a.key) :
    slotValues P.left x = slotValues P.left y ∧ slotValues P.middle x = slotValues P.middle y ∧
    slotValues P.right x = slotValues P.right y := by
  refine ⟨slotValues_congr _ (fun a ha ↦ he _ (P.all.mem_iff.mpr ?_)),
    slotValues_congr _ (fun a ha ↦ he _ (P.all.mem_iff.mpr ?_)),
    slotValues_congr _ (fun a ha ↦ he _ (P.all.mem_iff.mpr ?_))⟩ <;> simp [*]

private theorem fill_fresh {I R : Type} (names : I → ℕ) (hi : Function.Injective names)
    {D : Set ℕ} (hd : ∀ i, names i ∉ D) (s : I → R) (x : ℕ → R) :
    ∃ y : ℕ → R, EqOn y x D ∧ ∀ i, y (names i) = s i := by
  classical
  refine ⟨Function.extend names s x,fun a ha ↦ ?_, hi.extend_apply s x⟩
  apply Function.extend_apply'
  rintro ⟨i,rfl⟩
  exact hd i ha

private theorem Routing.two_trace {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    {old : List (Slot e)} (P : Routing G A old) {b L M N : Bag}
    (hkeys : ∀ a ∈ old, a.key ∈ b.labels)
    (s t : cut G A → ℕ) (hinj : Function.Injective (Sum.elim s t))
    (hnew : ∀ i, (Sum.elim s t) i ∉ b.labels)
    (hb : ∀ x : ℕ → R, b.allows x ↔ fitsSlots G old x)
    (hL : ∀ x : ℕ → R, L.allows x ↔ leftFit G A (slotValues P.left x) (x ∘ s))
    (hN : ∀ x : ℕ → R, N.allows x ↔ rightFit G A (slotValues P.right x) (x ∘ t))
    (hM : ∀ x : ℕ → R, M.allows x ↔ bundleFit G A (slotValues P.middle x) (x ∘ s) (x ∘ t))
    (x : ℕ → R) : patchTrace [b] b.labels x ↔ patchTrace [M,L,N] b.labels x := by
  rw [one_trace_all,hb,P.local_two]
  constructor
  · rintro ⟨p,q,hp,hq,hm⟩
    obtain ⟨y,he,hy⟩ := fill_fresh (Sum.elim s t) hinj hnew (Sum.elim p q) x
    have hs : y ∘ s = p := funext fun j ↦ hy (.inl j)
    have ht : y ∘ t = q := funext fun j ↦ hy (.inr j)
    obtain ⟨h₁,h₂,h₃⟩ := P.congr (fun a ha ↦ he (hkeys a ha))
    refine ⟨y,he,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      hM,hL,hN,h₁,h₂,h₃,hs,ht]
    exact ⟨hm,hp,hq⟩
  · rintro ⟨y,he,hy⟩
    obtain ⟨h₁,h₂,h₃⟩ := P.congr (fun a ha ↦ he (hkeys a ha))
    refine ⟨y ∘ s,y ∘ t,?_,?_,?_⟩
    · exact h₁ ▸ (hL y).mp (hy L (by simp))
    · exact h₃ ▸ (hN y).mp (hy N (by simp))
    · exact h₂ ▸ (hM y).mp (hy M (by simp))

private theorem Routing.one_trace {R : Type} [CommRing R] {G : Graph v e} (hl : Loopless G)
    {u : Fin v} {old : List (Slot e)} (P : Routing G {u} old) (he : P.left = []) {b M N : Bag}
    (hkeys : ∀ a ∈ old, a.key ∈ b.labels)
    (t : cut G {u} → ℕ) (hinj : Function.Injective t) (hnew : ∀ i, t i ∉ b.labels)
    (hb : ∀ x : ℕ → R, b.allows x ↔ fitsSlots G old x)
    (hN : ∀ x : ℕ → R, N.allows x ↔ rightFit G {u} (slotValues P.right x) (x ∘ t))
    (hM : ∀ x : ℕ → R, M.allows x ↔ bundleFit G {u} (slotValues P.middle x) 0 (x ∘ t))
    (x : ℕ → R) : patchTrace [b] b.labels x ↔ patchTrace [M,N] b.labels x := by
  rw [one_trace_all,hb,P.local_one hl he]
  constructor
  · rintro ⟨q,hq,hm⟩
    obtain ⟨y,he,hy⟩ := fill_fresh t hinj hnew q x
    have ht : y ∘ t = q := funext hy
    obtain ⟨_,h₂,h₃⟩ := P.congr (fun a ha ↦ he (hkeys a ha))
    refine ⟨y,he,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,hM,hN,h₂,h₃,ht]
    exact ⟨hm,hq⟩
  · rintro ⟨y,hy,hm⟩
    obtain ⟨_,h₂,h₃⟩ := P.congr (fun a ha ↦ hy (hkeys a ha))
    exact ⟨y ∘ t,h₃ ▸ (hN y).mp (hm N (by simp)),h₂ ▸ (hM y).mp (hm M (by simp))⟩

private abbrev TriAt (T : SumTree) (b : Bag) :=
  {l : Link // l ∈ T.links ∧ l.incident b.id ∧ l.keys.length = 3}

private def CutInterfaces {T : SumTree} {b : Bag} (K : Core b) : Prop :=
  ∀ l : TriAt T b, ∃ B, K.projection l.val.labels = cut K.graph B ∧ (cut K.graph B).ncard = 3

private theorem input_cutInterfaces {T : SumTree} {n : ℕ} (hp : T.proper n) (hT : T.inputPromise)
    {b : Bag} (hb : b ∈ T.bags) {K : Core b} (hk : K.models) : CutInterfaces (T := T) K :=
  fun l ↦ triangle_projects_to_cut hp hT hb hk.1 l.property.1 l.property.2.1 l.property.2.2 hk

private theorem slotsOf_mem {b : Bag} {K : Core b} {a : Slot K.edges} :
    a ∈ slotsOf K ↔ ∃ i : Fin b.edges, a = ⟨b.label i,K.cls i,K.neg i⟩ := by
  rw [slotsOf,List.mem_ofFn]
  constructor <;> rintro ⟨i,rfl⟩ <;> exact ⟨i,rfl⟩

private theorem slotsOf_labels {b : Bag} (K : Core b) (a) (ha : a ∈ slotsOf K) : a.key ∈ b.labels := by
  obtain ⟨i,rfl⟩ := slotsOf_mem.mp ha
  exact ⟨i,rfl⟩

private theorem slotsOf_projection {b : Bag} (K : Core b) (D : Set ℕ) :
    slotProjection (slotsOf K) D = K.projection D := by
  ext j
  constructor
  · rintro ⟨a,ha,hk,hc⟩
    obtain ⟨i,rfl⟩ := slotsOf_mem.mp ha
    exact ⟨i,hk,hc⟩
  · rintro ⟨i,hi,hc⟩
    exact ⟨_,slotsOf_mem.mpr ⟨i,rfl⟩,hi,hc⟩

private theorem triangle_classes {T : SumTree} {n : ℕ} (hl : T.labelling n) {b : Bag} (hb : b ∈ T.bags)
    {K : Core b} (hcut : CutInterfaces (T := T) K) (l : TriAt T b) :
    ∃ f : K.projection l.val.labels ≃ (b.label ⁻¹' l.val.labels),
      ∀ j, K.cls (f j).val = some j.val := by
  have hsize := label_preimage_size hl hb l.property.1 l.property.2.1
  obtain ⟨B,hB,hc⟩ := hcut l
  apply projection_bijection (c := K.cls) (S := b.label ⁻¹' l.val.labels)
  change (b.label ⁻¹' l.val.labels).ncard = (K.projection l.val.labels).ncard
  rw [hsize,l.property.2.2,hB,hc]

private theorem tri_nonzero {T : SumTree} {n : ℕ} (hl : T.labelling n) {b : Bag} (hb : b ∈ T.bags)
    {K : Core b} (hcut : CutInterfaces (T := T) K) (l : TriAt T b) {a : Slot K.edges}
    (ha : a ∈ slotsOf K) (hk : a.key ∈ l.val.labels) : ∃ j, a.cls = some j := by
  obtain ⟨i,rfl⟩ := slotsOf_mem.mp ha
  obtain ⟨f,hf⟩ := triangle_classes hl hb hcut l
  obtain ⟨j,hj⟩ := f.surjective ⟨i,hk⟩
  exact ⟨j.val,(congrArg (K.cls ∘ Subtype.val) hj).symm.trans (hf j)⟩

private inductive Part where | left | middle | right deriving DecidableEq

private def Part.spec {G : Graph v e} (A : Set (Fin v)) (P : Set (Fin e)) : Part → Prop
  | .left => ∃ C ⊂ A, cut G C = P
  | .right => ∃ C ⊂ Aᶜ, cut G C = P
  | .middle => P = cut G A

private theorem part_exists {G : Graph v e}
    (hcon : ∀ C : Set (Fin v), C.Nonempty → Cᶜ.Nonempty → 3 ≤ (cut G C).ncard)
    {A B : Set (Fin v)} (ha : (cut G A).ncard = 3) (hb : (cut G B).ncard = 3) :
    ∃ p : Part, Part.spec (G := G) A (cut G B) p ∧ (p = .middle ↔ cut G B = cut G A) := by
  by_cases h : cut G B = cut G A
  · exact ⟨.middle,h,iff_of_true rfl h⟩
  · obtain ⟨C,he,hC | hC⟩ := nested_shore hcon ha hb h
    · exact ⟨.left,⟨C,hC,he⟩,iff_of_false (by decide) h⟩
    · exact ⟨.right,⟨C,hC,he⟩,iff_of_false (by decide) h⟩

private theorem cut_within {G : Graph v e} {C A : Set (Fin v)} (hs : C ⊆ A)
    {j : Fin e} (hj : j ∈ cut G C) : j ∈ CapEdges G A := by
  change ¬ (_ ↔ _) at hj
  by_cases ht : G.tail j ∈ C
  · exact Or.inl (hs ht)
  · exact Or.inr (hs (by tauto))

private structure Rerouting {T : SumTree} {b : Bag} (K : Core b) (A : Set (Fin K.verts)) where
  route : Routing K.graph A (slotsOf K)
  assign : Slot K.edges → Part
  tag : TriAt T b → Part
  spec : ∀ l, Part.spec (G := K.graph) A (K.projection l.val.labels) (tag l)
  middle_iff : ∀ l, tag l = .middle ↔ K.projection l.val.labels = cut K.graph A
  whole : ∀ l : TriAt T b, ∀ a, a.key ∈ l.val.labels → assign a = tag l
  left_mem : ∀ a, a ∈ route.left ↔ a ∈ slotsOf K ∧ assign a = .left
  mid_mem : ∀ a, a ∈ route.middle ↔ a ∈ slotsOf K ∧ assign a = .middle
  right_mem : ∀ a, a ∈ route.right ↔ a ∈ slotsOf K ∧ assign a = .right
  middle_key : ∀ a ∈ route.middle, ∃ l : TriAt T b, a.key ∈ l.val.labels ∧ tag l = .middle
  singleton : ∀ u, A = {u} → route.left = []

private noncomputable def routeCut {T : SumTree} {n : ℕ} (hl : T.labelling n) {b : Bag} (hb : b ∈ T.bags)
    {K : Core b} (hk : K.models) (hcut : CutInterfaces (T := T) K)
    (A : Set (Fin K.verts)) (ha : (cut K.graph A).ncard = 3) : Rerouting (T := T) K A := by
  classical
  have hcon C := @Core.cut_lower _ K hk C
  have tagEx (l : TriAt T b) : ∃ p : Part, Part.spec (G := K.graph) A (K.projection l.val.labels) p ∧
      (p = .middle ↔ K.projection l.val.labels = cut K.graph A) := by
    obtain ⟨B,hB,hn⟩ := hcut l
    rw [hB]
    exact part_exists hcon ha hn
  let tag (l : TriAt T b) := (tagEx l).choose
  have tagSpec (l : TriAt T b) : Part.spec (G := K.graph) A (K.projection l.val.labels) (tag l) := (tagEx l).choose_spec.1
  let marked (a : Slot K.edges) := ∃ l : TriAt T b, a.key ∈ l.val.labels
  let inside (a : Slot K.edges) := ∃ j, a.cls = some j ∧ K.graph.tail j ∈ A ∧ K.graph.head j ∈ A
  let part (a : Slot K.edges) : Part := if h : marked a then tag h.choose else if inside a then .left else .right
  have whole (l : TriAt T b) (a : Slot K.edges) (ha : a.key ∈ l.val.labels) : part a = tag l := by
    have h : marked a := ⟨l,ha⟩
    have he : h.choose = l := Subtype.ext (key_owner hl.2.2.1 h.choose.property.1 l.property.1 h.choose_spec ha)
    simp [part,h,he]
  let old := slotsOf K
  let left := old.filter (fun a ↦ decide (part a = .left))
  let mid := old.filter (fun a ↦ decide (part a = .middle))
  let right := old.filter (fun a ↦ decide (part a = .right))
  have ml (a) : a ∈ left ↔ a ∈ old ∧ part a = .left := by simp [left]
  have mm (a) : a ∈ mid ↔ a ∈ old ∧ part a = .middle := by simp [mid]
  have mr (a) : a ∈ right ↔ a ∈ old ∧ part a = .right := by simp [right]
  have perm (xs : List (Slot K.edges)) :
      xs.Perm (xs.filter (fun a ↦ decide (part a = .left)) ++ xs.filter (fun a ↦ decide (part a = .middle)) ++
        xs.filter (fun a ↦ decide (part a = .right))) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases hp : part a <;> simp only [List.filter_cons,hp,reduceCtorEq,decide_false,decide_true,
        Bool.false_eq_true,ite_false,ite_true,List.cons_append]
      · exact ih.cons _
      · exact (ih.cons a).trans (by simp only [List.append_assoc,List.cons_append]; exact List.perm_middle.symm)
      · exact (ih.cons a).trans (List.perm_middle.symm)
  have midKey (a) (ha : a ∈ mid) : ∃ l : TriAt T b, a.key ∈ l.val.labels ∧ tag l = .middle := by
    have h := (mm a).mp ha |>.2
    by_cases hm : marked a
    · exact ⟨hm.choose,hm.choose_spec,(whole hm.choose a hm.choose_spec).symm.trans h⟩
    · by_cases hI : inside a <;> simp [part,hm,hI] at h
  have oldClass (a) (ha : a ∈ old) (l : TriAt T b) (h : a.key ∈ l.val.labels) (j) (hj : a.cls = some j) :
      j ∈ K.projection l.val.labels := slotsOf_projection K _ ▸ (show j ∈ slotProjection old l.val.labels from ⟨a,ha,h,hj⟩)
  refine ⟨⟨left,mid,right,perm old,?_,?_,?_⟩,part,tag,fun l ↦ (tagEx l).choose_spec.1,
    fun l ↦ (tagEx l).choose_spec.2,whole,ml,mm,mr,midKey,?_⟩
  · intro a ha j hj
    obtain ⟨ha,hp⟩ := (ml a).mp ha
    by_cases hm : marked a
    · let l := hm.choose
      have he := (whole l a hm.choose_spec).symm.trans hp
      obtain ⟨C,hC,hc⟩ := he ▸ tagSpec l
      exact cut_within hC.subset (hc.symm ▸ oldClass a ha l hm.choose_spec j hj)
    · have hi : inside a := by by_contra h; simp [part,hm,h] at hp
      obtain ⟨k,hk,h₁,_⟩ := hi
      exact Or.inl ((Option.some.inj (hk.symm.trans hj)) ▸ h₁)
  · intro a ha j hj
    obtain ⟨ha,hp⟩ := (mr a).mp ha
    by_cases hm : marked a
    · let l := hm.choose
      have he := (whole l a hm.choose_spec).symm.trans hp
      obtain ⟨C,hC,hc⟩ := he ▸ tagSpec l
      exact cut_within hC.subset (hc.symm ▸ oldClass a ha l hm.choose_spec j hj)
    · have hn : ¬ inside a := fun h ↦ by simp [part,hm,h] at hp
      change _ ∉ A ∨ _ ∉ A
      by_contra! h
      exact hn ⟨j,hj,h⟩
  · intro a ha
    obtain ⟨l,hm,hmid⟩ := midKey a ha
    have h₀ := (mm a).mp ha |>.1
    obtain ⟨j,hj⟩ := tri_nonzero hl hb hcut l h₀ hm
    exact ⟨⟨j,(tagEx l).choose_spec.2.mp hmid ▸ oldClass a h₀ l hm j hj⟩,hj⟩
  · rintro u rfl
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a h
    obtain ⟨h₀,hp⟩ := (ml a).mp h
    by_cases hm : marked a
    · let l := hm.choose
      have he := (whole l a hm.choose_spec).symm.trans hp
      obtain ⟨C,hC,hpC⟩ := he ▸ tagSpec l
      have heC : C = ∅ := by
        by_contra! hn
        obtain ⟨z,hz⟩ := hn
        have hez : z = u := hC.subset hz
        exact hC.not_ge (singleton_subset_iff.mpr (hez ▸ hz))
      obtain ⟨B,hB,hb⟩ := hcut l
      have hzero : cut K.graph (∅ : Set (Fin K.verts)) = ∅ := by ext; simp [cut]
      rw [heC,hzero,hB] at hpC
      simp [← hpC] at hb
    · have hi : inside a := by by_contra h; simp [part,hm,h] at hp
      obtain ⟨j,_,h₁,h₂⟩ := hi
      exact hk.2.2.1.1 j (h₁.trans h₂.symm)

private theorem slotsOf_all {b : Bag} {K : Core b} (hk : K.models) : HasClasses (slotsOf K) := by
  intro j
  obtain ⟨i,hi⟩ := hk.2.2.2.2.1 j
  exact ⟨_,slotsOf_mem.mpr ⟨i,rfl⟩,hi⟩

private theorem slotsOf_nodup {b : Bag} (K : Core b) (hb : Function.Injective b.label) :
    ((slotsOf K).map Slot.key).Nodup := by
  simpa only [slotsOf,List.map_ofFn,Function.comp_def,List.nodup_ofFn] using hb

private theorem freshSlots_mem {G : Graph v e} {A : Set (Fin v)} (idx : Fin 3 ≃ cut G A)
    (key : Fin 3 → ℕ) (a) :
    a ∈ freshSlots G A idx key ↔ ∃ k, a = ⟨key k,some (idx k).val,refFlip G A (idx k)⟩ := by
  rw [freshSlots,List.mem_ofFn]
  constructor <;> rintro ⟨k,rfl⟩ <;> exact ⟨k,rfl⟩

private theorem freshKeys {G : Graph v e} {A : Set (Fin v)} (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) :
    (freshSlots G A idx key).map Slot.key = List.ofFn key := by simp [freshSlots,List.map_ofFn,Function.comp_def]

private theorem fresh_inside_both {G : Graph v e} {A : Set (Fin v)} (j : cut G A) :
    j.val ∈ CapEdges G A ∧ j.val ∈ CapEdges G Aᶜ := by
  have hh := j.property
  change ¬ (_ ↔ _) at hh
  change (_ ∨ _) ∧ (_ ∉ A ∨ _ ∉ A)
  tauto

private theorem Routing.internal_covers {G : Graph v e} {A : Set (Fin v)} {old : List (Slot e)}
    (P : Routing G A old) (hcls : HasClasses old) (j : Fin e) :
    (G.tail j ∈ A → G.head j ∈ A → ∃ a ∈ P.left, a.cls = some j) ∧
    (G.tail j ∉ A → G.head j ∉ A → ∃ a ∈ P.right, a.cls = some j) := by
  obtain ⟨a,ha,hc⟩ := hcls j
  have hparts := P.all.mem_iff.mp ha
  simp only [List.mem_append] at hparts
  have hm (ha : a ∈ P.middle) : j ∈ cut G A := by
    obtain ⟨k,hk⟩ := P.inMiddle a ha
    exact Option.some.inj (hk.symm.trans hc) ▸ k.property
  constructor
  · intro ht hh
    rcases hparts with (h | h) | h
    · exact ⟨a,h,hc⟩
    · exact (hm h (iff_of_true ht hh)).elim
    · exact ((P.keepRight a h j hc).elim (fun H ↦ H ht) (fun H ↦ H hh)).elim
  · intro ht hh
    rcases hparts with (h | h) | h
    · exact ((P.keepLeft a h j hc).elim ht hh).elim
    · exact (hm h (iff_of_false ht hh)).elim
    · exact ⟨a,h,hc⟩

private theorem hasCapClasses {G : Graph v e} {A S : Set (Fin v)} (idx : Fin 3 ≃ cut G A)
    (key : Fin 3 → ℕ) (xs : List (Slot e))
    (hcover : ∀ j ∈ CapEdges G S, j ∉ cut G A → ∃ a ∈ xs, a.cls = some j) :
    HasClasses ((xs ++ freshSlots G A idx key).map (lowerSlot (CapEdges G S))) := by
  intro j
  let l := keptEdge (CapEdges G S) j
  have hl : l ∈ CapEdges G S := ((sortedIndex (CapEdges G S)).symm j).property
  have go {a : Slot e} (ha : a ∈ xs ++ freshSlots G A idx key) (he : a.cls = some l) :
      ∃ y ∈ (xs ++ freshSlots G A idx key).map (lowerSlot (CapEdges G S)), y.cls = some j :=
    Exists.intro (lowerSlot (CapEdges G S) a) (And.intro (List.mem_map_of_mem ha) (lowerSlot_some.mpr he))
  by_cases h : l ∈ cut G A
  · let k := idx.symm ⟨l,h⟩
    have hk : (idx k).val = l := congrArg Subtype.val (idx.apply_symm_apply ⟨l,h⟩)
    exact go (List.mem_append_right _ ((freshSlots_mem idx key _).mpr ⟨k,rfl⟩)) (congrArg some hk)
  · obtain ⟨a,ha,he⟩ := hcover l hl h
    exact go (List.mem_append_left _ ha) he

private theorem Routing.has_left {G : Graph v e} {A : Set (Fin v)} {old : List (Slot e)}
    (P : Routing G A old) (hcls : HasClasses old) (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) :
    HasClasses ((P.left ++ freshSlots G A idx key).map (lowerSlot (CapEdges G A))) := by
  apply hasCapClasses
  intro j hj hn
  have he : G.tail j ∈ A ↔ G.head j ∈ A := Classical.not_not.mp hn
  have ht := hj.elim id he.mpr
  exact (P.internal_covers hcls j).1 ht (he.mp ht)

private theorem Routing.has_right {G : Graph v e} {A : Set (Fin v)} {old : List (Slot e)}
    (P : Routing G A old) (hcls : HasClasses old) (idx : Fin 3 ≃ cut G A) (key : Fin 3 → ℕ) :
    HasClasses ((P.right ++ freshSlots G A idx key).map (lowerSlot (CapEdges G Aᶜ))) := by
  apply hasCapClasses
  intro j hj hn
  have he : G.tail j ∈ A ↔ G.head j ∈ A := Classical.not_not.mp hn
  have ht : G.tail j ∉ A := hj.elim id (fun h hh ↦ h (he.mp hh))
  exact (P.internal_covers hcls j).2 ht (mt he.mpr ht)

private theorem fresh_projection {G : Graph v e} {A : Set (Fin v)} (idx : Fin 3 ≃ cut G A)
    (key : Fin 3 → ℕ) (xs : List (Slot e)) (hn : ∀ a ∈ xs, a.key ∉ range key) :
    slotProjection (xs ++ freshSlots G A idx key) (range key) = cut G A := by
  ext i
  constructor
  · rintro ⟨a,ha,hkey,hcls⟩
    rcases List.mem_append.mp ha with h | h
    · exact (hn a h hkey).elim
    · obtain ⟨k,rfl⟩ := (freshSlots_mem idx key a).mp h
      exact Option.some.inj hcls ▸ (idx k).property
  · intro hi
    obtain ⟨k,hk⟩ := idx.surjective ⟨i,hi⟩
    exact ⟨_,List.mem_append_right _ ((freshSlots_mem idx key _).mpr ⟨k,rfl⟩),
      mem_range_self k,congrArg (some ∘ Subtype.val) hk⟩

private theorem cap_key_match {b : Bag} {K : Core b} (hinj : Function.Injective b.label)
    {xs : List (Slot K.edges)} (hxs : ∀ a ∈ xs, a ∈ slotsOf K) {A : Set (Fin K.verts)}
    (idx : Fin 3 ≃ cut K.graph A) (key : Fin 3 → ℕ) (hn : ∀ k, key k ∉ b.labels)
    (i : Fin b.edges) (a) (ha : a ∈ xs ++ freshSlots K.graph A idx key) (he : b.label i = a.key) :
    a.cls = K.cls i := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨j,rfl⟩ := slotsOf_mem.mp (hxs a h)
    obtain rfl := hinj he
    rfl
  · obtain ⟨k,rfl⟩ := (freshSlots_mem idx key a).mp h
    exact (hn k ⟨i,he⟩).elim

private theorem fresh_frames {b : Bag} {K : Core b} {T : SumTree} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (key : Fin 3 → ℕ)
    (hn : ∀ k, key k ∉ b.labels) (hinj : Function.Injective b.label) (l : Link) (hl : l.labels = range key)
    (side : Bool) (U : Set (Fin K.verts)) (xs : List (Slot K.edges))
    (hside : (side = true ∧ U = A ∧ xs = F.route.left) ∨ (side = false ∧ U = Aᶜ ∧ xs = F.route.right))
    (hU : Uᶜ.Nonempty) {id : ℕ}
    (cap : Realizes (capGraph K.graph U) ((xs ++ freshSlots K.graph A idx key).map (lowerSlot (CapEdges K.graph U))) id) :
    Capped K U cap.core l := by
  have hsub (a) (ha : a ∈ xs) : a ∈ slotsOf K := by
    rcases hside with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ((F.left_mem a).mp ha).1
    · exact ((F.right_mem a).mp ha).1
  refine realizes_capped K hU _ cap ?_ (cap_key_match hinj hsub idx key hn) ?_
  · intro a ha j he
    rcases List.mem_append.mp ha with h | h
    · rcases hside with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
      · exact F.route.keepLeft _ h _ he
      · exact F.route.keepRight _ h _ he
    · obtain ⟨k,rfl⟩ := (freshSlots_mem idx key a).mp h
      have hboth := fresh_inside_both (idx k)
      rcases hside with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
      · exact Option.some.inj he ▸ hboth.1
      · exact Option.some.inj he ▸ hboth.2
  · rw [hl,fresh_projection idx key xs (fun a ha ⟨k,hk⟩ ↦ hn k (hk.symm ▸ slotsOf_labels K _ (hsub _ ha)))]
    rcases hside with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    · rfl
    · exact (cut_compl ..).symm

private structure Layer where
  link : Link
  key : Fin 3 → ℕ
  keys : link.keys = List.ofFn key

private theorem Layer.labels (l : Layer) : l.link.labels = range l.key := by
  ext k
  change k ∈ l.link.keys ↔ _
  rw [l.keys,List.mem_ofFn]
  rfl

private theorem Layer.arity (l : Layer) : l.link.keys.length = 3 := by simp [l.keys]

private theorem bundleOld_key {G : Graph v e} {A : Set (Fin v)} (idx : Fin 3 ≃ cut G A) (a) :
    (bundleOld G A idx a).key = a.key := by unfold bundleOld; split <;> rfl

private noncomputable def bundleRec {G : Graph v e} {A : Set (Fin v)} (old : List (Slot e)) (idx : Fin 3 ≃ cut G A)
    (ls : List Layer) : List BundleSlot :=
  old.map (bundleOld G A idx) ++ ls.flatMap (fun z ↦ bundleFresh z.key)

private theorem bundleRec_keys {G : Graph v e} {A : Set (Fin v)} (old : List (Slot e))
    (idx : Fin 3 ≃ cut G A) (ls : List Layer) :
    (bundleRec old idx ls).map BundleSlot.key = old.map Slot.key ++ (ls.map Layer.link).flatMap Link.keys := by
  have h (l : Layer) : (bundleFresh l.key).map BundleSlot.key = l.link.keys := by
    simp only [l.keys,bundleFresh,List.map_ofFn,Function.comp_def]
  simp only [bundleRec,List.map_append,List.map_map,List.map_flatMap,List.flatMap_map]
  congr 1
  · exact List.map_congr_left (fun a _ ↦ bundleOld_key idx a)
  · induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.flatMap_cons,h,Function.comp_apply,ih]

private theorem bundle_labels (id : ℕ) (ls : List BundleSlot) :
    (bundleBag id ls).labels = {k | k ∈ ls.map BundleSlot.key} := by
  ext k
  change (∃ i : Fin ls.length, ls[i].key = k) ↔ k ∈ ls.map BundleSlot.key
  constructor
  · rintro ⟨i,rfl⟩
    exact List.mem_map_of_mem (List.getElem_mem ..)
  · intro h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hs
    exact ⟨⟨i,hi⟩,congrArg BundleSlot.key he⟩

private theorem bundle_injective (id : ℕ) (ls : List BundleSlot) (hn : (ls.map BundleSlot.key).Nodup) :
    Function.Injective (bundleBag id ls).label := by
  intro i j he
  let f (k : Fin ls.length) : Fin (ls.map BundleSlot.key).length := ⟨k.val,by simpa using k.isLt⟩
  change ls[i.val].key = ls[j.val].key at he
  have hh : (ls.map BundleSlot.key)[(f i).val] = (ls.map BundleSlot.key)[(f j).val] := by
    simpa only [List.getElem_map,f] using he
  have hnat := (List.nodup_iff_injective_getElem.mp hn) (a₁ := f i) (a₂ := f j) hh
  exact Fin.ext (congrArg (fun k : Fin (ls.map BundleSlot.key).length ↦ k.val) hnat)

private theorem bundle_layer (id : ℕ) (xs : List BundleSlot) (l : Link)
    (hinj : Function.Injective (bundleBag id xs).label) (ha : l.keys.length = 3)
    (hslot : ∀ k : Fin 3, ∃ a ∈ xs, a.key ∈ l.labels ∧ a.lane = k) :
    DirectedTriangle (bundleGraph (fun i : Fin xs.length ↦ xs[i].lane))
      ((bundleBag id xs).label ⁻¹' l.labels) := by
  classical
  let b := bundleBag id xs
  let S := b.label ⁻¹' l.labels
  have hh (k : Fin 3) : ∃ i : Fin xs.length, i ∈ S ∧ xs[i].lane = k := by
    obtain ⟨a,hm,hk,hc⟩ := hslot k
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i,hi⟩,hk,hc⟩
  choose f hf hkey using hh
  have hfi : Function.Injective f := fun j k he ↦ ((hkey j).symm.trans (congrArg (fun i ↦ xs[i].lane) he)).trans (hkey k)
  have h₁ := Set.ncard_le_ncard (range_subset_iff.mpr hf)
  rw [Set.ncard_range_of_injective hfi,Nat.card_fin] at h₁
  have hlab : l.labels = (l.keys.toFinset : Set ℕ) := by ext; simp [Link.labels]
  have h₂ : S.ncard ≤ l.labels.ncard := Set.ncard_le_ncard_of_injOn b.label (fun _ h ↦ h) hinj.injOn (hlab ▸ l.keys.toFinset.finite_toSet)
  have h₃ : l.labels.ncard ≤ 3 := by
    rw [hlab]
    rw [Set.ncard_coe_finset, ← ha]
    exact List.toFinset_card_le l.keys
  exact ⟨Nat.le_antisymm (h₂.trans h₃) h₁,Function.Embedding.refl _,fun k ↦
    ⟨f k,hf k,hkey k,congrArg (fun j : Fin 3 ↦ j+1) (hkey k)⟩⟩

private def chosenLinks {T : SumTree} {b : Bag} (K : Core b) (A : Set (Fin K.verts)) : Set Link :=
  {l | l ∈ T.links ∧ l.incident b.id ∧ l.keys.length = 3 ∧ K.projection l.labels = cut K.graph A}

private theorem Rerouting.middle {n : ℕ} {T : SumTree} (hlab : T.labelling n) {b : Bag} (hb : b ∈ T.bags)
    {K : Core b} {A : Set (Fin K.verts)} (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (ls : List Layer) (id : ℕ)
    (hn : ((bundleRec F.route.middle idx ls).map BundleSlot.key).Nodup) :
    Middle (bundleBag id (bundleRec F.route.middle idx ls))
      (chosenLinks (T := T) K A ∪ {l | l ∈ ls.map Layer.link}) := by
  classical
  let xs := bundleRec F.route.middle idx ls
  let mid := bundleBag id xs
  have selected (l : Link) (hm : l ∈ chosenLinks (T := T) K A) (k : Fin 3) :
      ∃ a ∈ xs, a.key ∈ l.labels ∧ a.lane = k := by
    let t : TriAt T b := ⟨l,hm.1,hm.2.1,hm.2.2.1⟩
    have hj : (idx k).val ∈ K.projection l.labels := hm.2.2.2.symm ▸ (idx k).property
    obtain ⟨i,hi,hc⟩ := hj
    let a : Slot K.edges := ⟨b.label i,K.cls i,K.neg i⟩
    have ha : a ∈ F.route.middle := (F.mid_mem a).mpr ⟨slotsOf_mem.mpr ⟨i,rfl⟩,
      (F.whole t a hi).trans ((F.middle_iff t).mpr hm.2.2.2)⟩
    refine ⟨bundleOld K.graph A idx a,List.mem_append_left _ (List.mem_map_of_mem ha),?_,?_⟩
    · exact bundleOld_key idx a ▸ hi
    · rw [bundleOld_with idx a (idx k) hc]
      exact idx.symm_apply_apply k
  have added (l : Layer) (hl : l ∈ ls) (k : Fin 3) : ∃ a ∈ xs, a.key ∈ l.link.labels ∧ a.lane = k := by
    let t : BundleSlot := ⟨l.key k,k,true⟩
    have ht : t ∈ bundleFresh l.key := List.mem_ofFn.mpr ⟨k,rfl⟩
    exact ⟨t,List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,ht⟩),l.labels.symm ▸ mem_range_self k,rfl⟩
  refine ⟨3,bundleGraph (fun i : Fin xs.length ↦ xs[i].lane),rfl,Equiv.refl _,fun i ↦ ⟨xs[i].lane,rfl,rfl⟩,?_,?_⟩
  · intro l hl
    rcases hl with h | h
    · exact bundle_layer id xs l (bundle_injective id xs hn) h.2.2.1 (selected l h)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact bundle_layer id xs a.link (bundle_injective id xs hn) a.arity (added a ha)
  · ext z
    change z ∈ mid.labels ↔ ∃ l ∈ chosenLinks (T := T) K A ∪ {l | l ∈ ls.map Layer.link}, z ∈ l.labels
    rw [show mid.labels = {k | k ∈ F.route.middle.map Slot.key ++ (ls.map Layer.link).flatMap Link.keys} by
      simpa only [mid,xs,bundleRec_keys] using bundle_labels id xs]
    change z ∈ F.route.middle.map Slot.key ++ (ls.map Layer.link).flatMap Link.keys ↔ _
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        obtain ⟨l,hk,hm⟩ := F.middle_key a ha
        exact ⟨l.val,Or.inl ⟨l.property.1,l.property.2.1,l.property.2.2,(F.middle_iff l).mp hm⟩,hk⟩
      · obtain ⟨l,hl,hk⟩ := List.mem_flatMap.mp h
        exact ⟨l,Or.inr hl,hk⟩
    · rintro ⟨l,hl,hk⟩
      rcases hl with h | h
      · let t : TriAt T b := ⟨l,h.1,h.2.1,h.2.2.1⟩
        have hz : z ∈ b.labels := (hlab.2.2.2.2 b hb z (hlab.2.2.2.1 l h.1 z hk)).mpr
          ⟨l,h.1,h.2.1,hk⟩
        obtain ⟨i,rfl⟩ := hz
        let a : Slot K.edges := ⟨b.label i,K.cls i,K.neg i⟩
        exact Or.inl (List.mem_map.mpr ⟨a,(F.mid_mem a).mpr ⟨slotsOf_mem.mpr ⟨i,rfl⟩,
          (F.whole t a hk).trans ((F.middle_iff t).mpr h.2.2.2)⟩,rfl⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨l,h,hk⟩)

/-! ### Substitution at a single tree vertex -/

private def moveEnd (old new a : ℕ) := if a = old then new else a
private def moveLink (old new : ℕ) (l : Link) : Link :=
  ⟨l.id,moveEnd old new l.left,moveEnd old new l.right,l.keys⟩

private noncomputable def substitute (T : SumTree) (b : Bag) (ps : List Bag) (ds : List Link) (dest : Link → ℕ) :
    SumTree := by
  classical
  exact ⟨ps ++ T.bags.erase b, ds ++ T.links.map (fun l ↦ moveLink b.id (dest l) l)⟩

private theorem moveLink_out {old dest d : ℕ} {l : Link} (hd : d ≠ old)
    (hf : l.incident old → d ≠ dest) : (moveLink old dest l).incident d ↔ l.incident d := by
  unfold Link.incident moveLink moveEnd at *
  split_ifs <;> grind

private theorem moveLink_in {old dest d : ℕ} {l : Link}
    (hl : l.left ≠ old → d ≠ l.left) (hr : l.right ≠ old → d ≠ l.right) :
    (moveLink old dest l).incident d ↔ l.incident old ∧ d = dest := by
  unfold Link.incident moveLink moveEnd at *
  split_ifs <;> grind

private structure Placement (n : ℕ) (T : SumTree) (b : Bag) where
  pieces : List Bag
  added : List Link
  attach : Link → ℕ
  owner : ℕ → ℕ
  bagIds : (pieces.map Bag.id).Nodup
  separate : ∀ i ∈ pieces.map Bag.id, i ∈ T.bags.map Bag.id → i = b.id
  newIds : (added.map Link.id).Nodup
  freshIds : ∀ i ∈ added.map Link.id, i ∉ T.links.map Link.id
  internal : InternalEnds pieces added
  newKeys : (added.flatMap Link.keys).Nodup
  freshKeys : ∀ z ∈ added.flatMap Link.keys, n ≤ z ∧ ∀ c ∈ T.bags, z ∉ c.labels
  localLabels : ∀ p ∈ pieces, Function.Injective p.label ∧ ∀ i, p.label i < n → p.neg i = false
  exposed : ∀ p ∈ pieces, ∀ z, z ∈ p.labels ↔ (z ∈ b.labels ∧ owner z = p.id) ∨
    ∃ l ∈ added, l.incident p.id ∧ z ∈ l.labels
  cover : ∀ a ∈ b.labels, owner a ∈ pieces.map Bag.id
  attach_in : ∀ l ∈ T.links, l.incident b.id → attach l ∈ pieces.map Bag.id
  attach_key : ∀ l ∈ T.links, l.incident b.id → ∀ a ∈ l.keys, attach l = owner a

private noncomputable abbrev Placement.tree {n T b} (P : Placement n T b) :=
  substitute T b P.pieces P.added P.attach

private theorem Placement.survivor {n T b} (P : Placement n T b) (ht : T.topology)
    {c : Bag} (hc : c ∈ T.bags) (hne : c ≠ b) (hb : b ∈ T.bags) :
    c.id ∉ P.pieces.map Bag.id := fun hin ↦ hne (List.inj_on_of_nodup_map ht.2.1 hc hb
      (P.separate _ hin (List.mem_map_of_mem hc)))

private noncomputable def Placement.layout {n T b} (P : Placement n T b) (hb : b ∈ T.bags) :
    Layout T P.tree [b] P.pieces [] P.added := by
  classical
  refine ⟨T.bags.erase b,T.links,T.links.map (fun l ↦ moveLink b.id (P.attach l) l),
    List.perm_cons_erase hb,List.Perm.refl _,List.Perm.refl _,List.Perm.refl _,?_⟩
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro l hl
  refine ⟨rfl,rfl,?_,?_⟩
  · by_cases h : l.left = b.id
    · simpa [h,moveLink,moveEnd] using P.attach_in l hl (Or.inl h.symm)
    · simp [moveLink,moveEnd,h]
  · by_cases h : l.right = b.id
    · simpa [h,moveLink,moveEnd] using P.attach_in l hl (Or.inr h.symm)
    · simp [moveLink,moveEnd,h]

private theorem Placement.topology {n T b} (P : Placement n T b) (hb : b ∈ T.bags) (ht : T.topology)
    (hub : ℕ) (hin : hub ∈ P.pieces.map Bag.id) (hjoin : ∀ d ∈ P.pieces.map Bag.id, joined P.added hub d)
    (hcount : P.added.length + 1 = P.pieces.length) : P.tree.topology := by
  classical
  refine (P.layout hb).topology ht ⟨b.id,by simp⟩ ⟨hub,hin⟩ hub hjoin (internal_nil _) P.internal ?_ ?_ (by simpa using hcount)
  · change ((P.pieces ++ T.bags.erase b).map Bag.id).Nodup
    rw [List.map_append,List.nodup_append']
    have hn := ((List.perm_cons_erase hb).map Bag.id).nodup_iff.mp ht.2.1
    have hnb := List.nodup_cons.mp hn
    refine ⟨P.bagIds,hnb.2,?_⟩
    intro i hi hkeep
    have hold : i ∈ T.bags.map Bag.id := ((List.perm_cons_erase hb).map Bag.id).mem_iff.mpr
      (List.mem_cons_of_mem _ hkeep)
    exact hnb.1 (P.separate _ hi hold ▸ hkeep)
  · change ((P.added ++ T.links.map (fun l ↦ moveLink b.id (P.attach l) l)).map Link.id).Nodup
    rw [List.map_append,List.map_map,List.nodup_append']
    exact ⟨P.newIds,ht.2.2.1,fun {_} hi ↦ P.freshIds _ hi⟩

private theorem keys_have_owner {n T} (ht : SumTree.topology T) (hl : T.labelling n)
    {l : Link} (hm : l ∈ T.links) {a : ℕ} (ha : a ∈ l.keys) : ∃ b ∈ T.bags, a ∈ b.labels := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp (ht.2.2.2.1 l hm).1
  exact ⟨b,hb,(hl.2.2.2.2 b hb a (hl.2.2.2.1 l hm a ha)).mpr ⟨l,hm,Or.inl he,ha⟩⟩

private theorem Placement.boundary {n T b} (P : Placement n T b) (hb : b ∈ T.bags) :
    patchLabels [b] \ linkLabels [] = patchLabels P.pieces \ linkLabels P.added := by
  have he : patchLabels [b] \ linkLabels [] = b.labels := by ext; simp [patchLabels,linkLabels]
  rw [he]
  ext a
  constructor
  · intro ha
    obtain ⟨c,hc,he⟩ := List.mem_map.mp (P.cover a ha)
    refine ⟨⟨c,hc,(P.exposed c hc a).mpr (Or.inl ⟨ha,he.symm⟩)⟩,?_⟩
    rintro ⟨l,hl,hh⟩
    exact (P.freshKeys a (List.mem_flatMap.mpr ⟨l,hl,hh⟩)).2 b hb ha
  · rintro ⟨⟨c,hc,ha⟩,hn⟩
    rcases (P.exposed c hc a).mp ha with h | ⟨l,hl,_,hk⟩
    · exact h.1
    · exact (hn ⟨l,hl,hk⟩).elim

private theorem Placement.labelling {n T b} (P : Placement n T b) (hb : b ∈ T.bags) (ht : T.topology)
    (hl : T.labelling n) : P.tree.labelling n := by
  classical
  let move (l : Link) := moveLink b.id (P.attach l) l
  have bags (c) : c ∈ P.tree.bags ↔ c ∈ P.pieces ∨ c ∈ T.bags ∧ c ≠ b := by
    change c ∈ P.pieces ++ T.bags.erase b ↔ _
    rw [List.mem_append]
    by_cases he : c = b
    · simp [he,List.Nodup.not_mem_erase (List.Nodup.of_map Bag.id ht.2.1)]
    · simp [List.mem_erase_of_ne he,he]
  have links (l) : l ∈ P.tree.links ↔ l ∈ P.added ∨ ∃ k ∈ T.links, move k = l := by
    change l ∈ P.added ++ T.links.map move ↔ _
    simp only [List.mem_append,List.mem_map]
  have ph (i : Fin n) (c) (hc : c ∈ P.pieces) :
      i.val ∈ c.labels ↔ i.val ∈ b.labels ∧ P.owner i.val = c.id := by
    rw [P.exposed _ hc]
    apply or_iff_left
    rintro ⟨l,hl,_,hk⟩
    exact i.isLt.not_ge (P.freshKeys _ (List.mem_flatMap.mpr ⟨l,hl,hk⟩)).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc
    rcases (bags c).mp hc with h | ⟨h,_⟩
    · exact P.localLabels _ h
    · exact hl.1 _ h
  · intro i
    obtain ⟨c,⟨hc,hi⟩,huniq⟩ := hl.2.1 i
    by_cases hcb : c = b
    · subst c
      obtain ⟨p,hp,he⟩ := List.mem_map.mp (P.cover i.val hi)
      refine ⟨p,⟨(bags p).mpr (.inl hp),(ph i p hp).mpr ⟨hi,he.symm⟩⟩,?_⟩
      rintro q ⟨hq,hkey⟩
      rcases (bags q).mp hq with hm | ⟨hm,hne⟩
      · exact List.inj_on_of_nodup_map P.bagIds hm hp (((ph i q hm).mp hkey).2.symm.trans he.symm)
      · exact (hne (huniq q ⟨hm,hkey⟩)).elim
    · refine ⟨c,⟨(bags c).mpr (.inr ⟨hc,hcb⟩),hi⟩,?_⟩
      rintro q ⟨hq,hkey⟩
      rcases (bags q).mp hq with hm | ⟨hm,_⟩
      · exact (hcb (huniq b ⟨hb,((ph i q hm).mp hkey).1⟩).symm).elim
      · exact huniq q ⟨hm,hkey⟩
  · change ((P.added ++ T.links.map move).flatMap Link.keys).Nodup
    have he : (T.links.map move).flatMap Link.keys = T.links.flatMap Link.keys := by
      rw [List.flatMap_map]; rfl
    rw [List.flatMap_append,he,List.nodup_append']
    refine ⟨P.newKeys,hl.2.2.1,?_⟩
    intro a ha hz
    obtain ⟨l,hl',hk⟩ := List.mem_flatMap.mp hz
    obtain ⟨c,hc,hk'⟩ := keys_have_owner ht hl hl' hk
    exact (P.freshKeys a ha).2 c hc hk'
  · intro l h a ha
    rcases (links l).mp h with hm | ⟨k,hk,rfl⟩
    · exact (P.freshKeys a (List.mem_flatMap.mpr ⟨l,hm,ha⟩)).1
    · exact hl.2.2.2.1 k hk a ha
  · intro c hc a ha
    have hout {l} (hm : l ∈ T.links) (hd : c ∈ P.pieces) :
        (move l).incident c.id ↔ l.incident b.id ∧ c.id = P.attach l := by
      apply moveLink_in
      · intro h he
        exact h (he ▸ P.separate _ (List.mem_map_of_mem hd) (he.symm ▸ (ht.2.2.2.1 l hm).1))
      · intro h he
        exact h (he ▸ P.separate _ (List.mem_map_of_mem hd) (he.symm ▸ (ht.2.2.2.1 l hm).2.1))
    rcases (bags c).mp hc with hp | ⟨hkeep,hne⟩
    · rw [P.exposed c hp a]
      constructor
      · rintro (⟨hkey,ho⟩ | ⟨l,hm,hend,hk⟩)
        · obtain ⟨l,hm,hend,hk⟩ := (hl.2.2.2.2 b hb a ha).mp hkey
          exact ⟨move l,(links _).mpr (.inr ⟨l,hm,rfl⟩),(hout hm hp).mpr ⟨hend,
            ho.symm.trans (P.attach_key l hm hend a hk).symm⟩,hk⟩
        · exact ⟨l,(links _).mpr (.inl hm),hend,hk⟩
      · rintro ⟨k,hk,hi,hkey⟩
        rcases (links _).mp hk with hm | ⟨l,hm,rfl⟩
        · exact Or.inr ⟨k,hm,hi,hkey⟩
        · obtain ⟨hend,hc⟩ := (hout hm hp).mp hi
          exact Or.inl ⟨(hl.2.2.2.2 b hb a ha).mpr ⟨l,hm,hend,hkey⟩,
            (P.attach_key l hm hend a hkey).symm.trans hc.symm⟩
    · have hout := P.survivor ht hkeep hne hb
      have hid : c.id ≠ b.id := fun he ↦ hne (List.inj_on_of_nodup_map ht.2.1 hkeep hb he)
      have same {l} (hm : l ∈ T.links) : (move l).incident c.id ↔ l.incident c.id :=
        moveLink_out hid (fun hi he ↦ hout (he.symm ▸ P.attach_in l hm hi))
      rw [hl.2.2.2.2 c hkeep a ha]
      constructor
      · rintro ⟨l,hm,hend,hk⟩
        exact ⟨move l,(links _).mpr (.inr ⟨l,hm,rfl⟩),(same hm).mpr hend,hk⟩
      · rintro ⟨k,hk,hend,hkey⟩
        rcases (links _).mp hk with hm | ⟨l,hm,rfl⟩
        · obtain ⟨h₁,h₂⟩ := P.internal k hm
          exact (hout (hend.elim (fun he ↦ he.symm ▸ h₁) (fun he ↦ he.symm ▸ h₂))).elim
        · exact ⟨l,hm,(same hm).mp hend,hkey⟩

private def Routing.list {G : Graph v e} {A : Set (Fin v)} {old : List (Slot e)}
    (P : Routing G A old) : Part → List (Slot e)
  | .left => P.left | .middle => P.middle | .right => P.right

private theorem Rerouting.mem_list {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (p) (a) : a ∈ F.route.list p ↔ a ∈ slotsOf K ∧ F.assign a = p := by
  cases p <;> first | exact F.left_mem a | exact F.mid_mem a | exact F.right_mem a

open scoped Classical in
private noncomputable def Rerouting.keyPart {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (a : ℕ) : Part :=
  if ha : a ∈ b.labels then F.assign ⟨a,K.cls ha.choose,K.neg ha.choose⟩ else .middle

private theorem Rerouting.keyPart_slot {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (hinj : Function.Injective b.label)
    (a : Slot K.edges) (ha : a ∈ slotsOf K) : F.keyPart a.key = F.assign a := by
  obtain ⟨j,rfl⟩ := slotsOf_mem.mp ha
  have hj : b.label j ∈ b.labels := ⟨j,rfl⟩
  have hh : hj.choose = j := hinj hj.choose_spec
  simp only [keyPart,dite_eq_left hj,hh]

private theorem Rerouting.key_mem {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (hinj : Function.Injective b.label) (z : ℕ) (p : Part) :
    z ∈ (F.route.list p).map Slot.key ↔ z ∈ b.labels ∧ F.keyPart z = p := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁,h₂⟩ := (F.mem_list p t).mp ht
    exact ⟨slotsOf_labels K _ h₁,(F.keyPart_slot hinj _ h₁).trans h₂⟩
  · rintro ⟨⟨j,rfl⟩,he⟩
    let t : Slot K.edges := ⟨b.label j,K.cls j,K.neg j⟩
    have ht : t ∈ slotsOf K := slotsOf_mem.mpr ⟨j,rfl⟩
    exact List.mem_map.mpr ⟨t,(F.mem_list p t).mpr ⟨ht,(F.keyPart_slot hinj t ht).symm.trans he⟩,rfl⟩

private def Arity (T : SumTree) : Prop :=
  ∀ l ∈ T.links, l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3

private theorem arity_of_proper {T : SumTree} {n : ℕ} (hp : T.proper n) : Arity T := by
  intro l hl
  obtain ⟨b,hb,he⟩ := List.mem_map.mp (hp.1.2.2.2.1 l hl).1
  obtain ⟨M,_,hM⟩ := hp.2.2.1 b hb
  have hh := hM l hl (Or.inl he)
  unfold ProperEnd at hh
  split at hh <;> simp_all

private noncomputable def Rerouting.attachPart {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (l : Link) : Part :=
  match l.keys with | [] => .middle | a :: _ => F.keyPart a

private theorem Rerouting.same_part {n T b} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (hb : b ∈ T.bags) (hl : T.labelling n) (hA : Arity T)
    (l : Link) (hm : l ∈ T.links) (hend : l.incident b.id) (a : ℕ) (ha : a ∈ l.keys) :
    F.attachPart l = F.keyPart a := by
  have hk (z) (hz : z ∈ l.keys) : z ∈ b.labels := (hl.2.2.2.2 b hb z (hl.2.2.2.1 l hm z hz)).mpr
    ⟨l,hm,hend,hz⟩
  cases he : l.keys with
  | nil => simp [he] at ha
  | cons f rest =>
    have hmem : f ∈ l.keys := he ▸ List.mem_cons_self
    simp only [attachPart,he]
    rcases hA l hm with h | h | h
    · simp [he] at h
    · have hn : rest = [] := by simpa [he] using h
      simpa [he,hn] using congrArg F.keyPart (by simpa [he,hn,eq_comm] using ha : f = a)
    · let t : TriAt T b := ⟨l,hm,hend,h⟩
      have same (z) (hz : z ∈ l.keys) : F.keyPart z = F.tag t := by
        obtain ⟨i,hi⟩ := hk z hz
        let d : Slot K.edges := ⟨b.label i,K.cls i,K.neg i⟩
        have hh := F.keyPart_slot (hl.1 b hb).1 d (slotsOf_mem.mpr ⟨i,rfl⟩)
        exact hi ▸ (hh.trans (F.whole t d (show b.label i ∈ l.keys from hi.symm ▸ hz)))
      exact (same _ hmem).trans (same _ ha).symm

private def sideList (two : Bool) : List Part := if two then [.left,.right] else [.right]

private theorem active_part {T b} {K : Core b} {A : Set (Fin K.verts)} (F : Rerouting (T := T) K A)
    (two : Bool) (hone : two = false → F.route.left = []) (hinj : Function.Injective b.label)
    {z : ℕ} (hz : z ∈ b.labels) : F.keyPart z ∈ Part.middle :: sideList two := by
  have h := (F.key_mem hinj z (F.keyPart z)).mpr ⟨hz,rfl⟩
  cases he : two <;> cases hp : F.keyPart z <;> simp_all [sideList,Routing.list]

private def Vacant (xs : List ℕ) (base i : ℕ) : Prop :=
  ∀ a ∈ xs, a < base+6*i ∨ base+6*i+6 ≤ a

private theorem vacant_exists (xs : List ℕ) (base : ℕ) : ∃ i ≤ xs.length, Vacant xs base i := by
  classical
  let used := xs.map (fun a ↦ (a-base)/6)
  have missing : ∃ i ≤ xs.length, i ∉ used := by
    by_contra! cover
    have sub : Finset.range (xs.length+1) ⊆ used.toFinset := fun i hi ↦
      List.mem_toFinset.mpr (cover i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    have le := Finset.card_le_card sub
    have sz := List.toFinset_card_le used
    simp only [Finset.card_range] at le
    have len : used.length = xs.length := by simp [used]
    omega
  obtain ⟨i,hi,absent⟩ := missing
  refine ⟨i,hi,fun a ha ↦ ?_⟩
  by_contra! inside
  have eq : (a-base)/6 = i := by omega
  exact absent (eq ▸ List.mem_map_of_mem (f := fun a ↦ (a-base)/6) ha)

open scoped Classical in
private noncomputable def blockIndex (xs : List ℕ) (base : ℕ) := Nat.find ((vacant_exists xs base).imp (fun _ ↦ And.right))

private theorem block_clear (xs : List ℕ) (base : ℕ) : Vacant xs base (blockIndex xs base) := by
  classical exact Nat.find_spec _
private theorem block_first {xs base i} (h : Vacant xs base i) : blockIndex xs base ≤ i := by
  classical exact Nat.find_min' _ h
private theorem block_bound (xs : List ℕ) (base : ℕ) : blockIndex xs base ≤ xs.length := by
  obtain ⟨i,hi,v⟩ := vacant_exists xs base; exact (block_first v).trans hi

private noncomputable def nextBlock (xs : List ℕ) (base : ℕ) := base + 6*blockIndex xs base
private theorem block_fresh (xs : List ℕ) (base : ℕ) {i : ℕ} (hi : i < 6) : nextBlock xs base+i ∉ xs := by
  intro mem; have h := block_clear xs base _ mem; unfold nextBlock at h; omega

private noncomputable def nextBag (T : SumTree) := nextBlock (T.bags.map Bag.id) 0
private noncomputable def nextLink (T : SumTree) := nextBlock (T.links.map Link.id) 0
private noncomputable def nextKey (T : SumTree) (n : ℕ) := nextBlock (T.bags.flatMap bagRecord) n

private noncomputable def newBagId (T : SumTree) (b : Bag) : Part → ℕ
  | .left => nextBag T | .middle => b.id | .right => nextBag T + 1

private theorem newBagId_injective (T : SumTree) (b : Bag) (hb : b ∈ T.bags) :
    Function.Injective (newBagId T b) := by
  have old := List.mem_map_of_mem (f := Bag.id) hb
  have f₀ : nextBag T ≠ b.id := fun eq ↦ block_fresh (T.bags.map Bag.id) 0 (i := 0) (by decide) (show nextBag T ∈ _ from eq ▸ old)
  have f₁ : nextBag T+1 ≠ b.id := fun eq ↦ block_fresh (T.bags.map Bag.id) 0 (i := 1) (by decide) (eq ▸ old)
  rintro (a | a | a) (d | d | d) <;> simp_all [newBagId] <;> omega

private def sideNum : Part → ℕ
  | .right => 1 | _ => 0

private noncomputable def makeLayer (T : SumTree) (n : ℕ) (b : Bag) (p : Part) : Layer :=
  let key (k : Fin 3) := nextKey T n + 3*sideNum p + k.val
  ⟨⟨nextLink T + sideNum p,newBagId T b p,b.id,List.ofFn key⟩,key,rfl⟩

private theorem makeLayer_fresh {T : SumTree} {n : ℕ} (b : Bag) (p : Part) (k : Fin 3) :
    n ≤ (makeLayer T n b p).key k ∧ ∀ c ∈ T.bags, (makeLayer T n b p).key k ∉ c.labels := by
  refine ⟨by dsimp [makeLayer,nextKey,nextBlock]; omega,?_⟩
  rintro c hc ⟨i,hi⟩
  have hm : c.label i ∈ T.bags.flatMap bagRecord :=
    List.mem_flatMap.mpr ⟨c,hc,List.mem_ofFn.mpr ⟨i,rfl⟩⟩
  have small : 3*sideNum p+k.val < 6 := by cases p <;> dsimp [sideNum] <;> omega
  apply block_fresh (T.bags.flatMap bagRecord) n small
  simpa only [makeLayer,nextKey,Nat.add_assoc] using (hi ▸ hm : (makeLayer T n b p).key k ∈ T.bags.flatMap bagRecord)

private theorem layer_names_inj {T : SumTree} {n : ℕ} {b : Bag} {p q : Part} {i j : Fin 3}
    (hp : p ≠ .middle) (hq : q ≠ .middle)
    (he : (makeLayer T n b p).key i = (makeLayer T n b q).key j) : p = q ∧ i = j := by
  have h₁ := i.isLt
  have h₂ := j.isLt
  cases p <;> cases q <;> simp_all [makeLayer,sideNum,Fin.ext_iff] <;> omega

private abbrev active (two : Bool) := Part.middle :: sideList two

private noncomputable def sideLayers (T : SumTree) (n : ℕ) (b : Bag) (two : Bool) :=
  (sideList two).map (makeLayer T n b)

private noncomputable abbrev addedLayers (T : SumTree) (n : ℕ) (b : Bag) (two : Bool) :=
  (sideLayers T n b two).map Layer.link

private theorem active_ids {T b} (two : Bool) (bags : Part → Bag)
    (hid : ∀ p ∈ active two, (bags p).id = newBagId T b p) :
    ((active two).map bags).map Bag.id = (active two).map (newBagId T b) := by
  rw [List.map_map]
  exact List.map_congr_left (fun p hp ↦ hid p hp)

private theorem side_ne_mid {two : Bool} {p : Part} (hp : p ∈ sideList two) : p ≠ .middle := by
  cases two <;> simp [sideList] at hp <;> grind

private theorem added_mem {T n b two} {l : Link} :
    l ∈ addedLayers T n b two ↔ ∃ p ∈ sideList two, (makeLayer T n b p).link = l := by
  simp only [addedLayers,sideLayers,List.map_map,List.mem_map,Function.comp_apply]

private theorem added_nodup (T : SumTree) (n : ℕ) (b : Bag) (two : Bool) :
    ((addedLayers T n b two).map Link.id).Nodup ∧ ((addedLayers T n b two).flatMap Link.keys).Nodup := by
  cases two <;> simp [addedLayers,sideLayers,sideList,makeLayer,sideNum,List.ofFn_succ,Fin.val_succ] <;> omega

private theorem rawKey_disjoint {T n b} (two : Bool) {z : ℕ} (hz : z ∈ (addedLayers T n b two).flatMap Link.keys) :
    n ≤ z ∧ ∀ c ∈ T.bags, z ∉ c.labels := by
  obtain ⟨l,hm,hh⟩ := List.mem_flatMap.mp hz
  obtain ⟨p,_,rfl⟩ := added_mem.mp hm
  change z ∈ (makeLayer T n b p).link.labels at hh
  obtain ⟨k,rfl⟩ := (makeLayer T n b p).labels ▸ hh
  exact makeLayer_fresh b p k

private theorem attach_active {n T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (two : Bool) (hone : two = false → F.route.left = [])
    (hl : T.labelling n) (hb : b ∈ T.bags) (l : Link) (hm : l ∈ T.links) (hend : l.incident b.id) :
    F.attachPart l ∈ active two := by
  cases he : l.keys with
  | nil => simp [Rerouting.attachPart,he,active]
  | cons f rest =>
    have hf : f ∈ l.keys := he ▸ List.mem_cons_self
    have hk := (hl.2.2.2.2 b hb f (hl.2.2.2.1 l hm f hf)).mpr ⟨l,hm,hend,hf⟩
    exact (show F.attachPart l = F.keyPart f by simp [Rerouting.attachPart,he]).symm ▸
      active_part F two hone (hl.1 b hb).1 hk

private structure Drawn {n : ℕ} {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (two : Bool) where
  bag : Part → Bag
  ids : ∀ p ∈ active two, (bag p).id = newBagId T b p
  localLabels : ∀ p ∈ active two, Function.Injective (bag p).label ∧
    ∀ i, (bag p).label i < n → (bag p).neg i = false
  keys : ∀ p ∈ active two, ∀ z, z ∈ (bag p).labels ↔
    (z ∈ b.labels ∧ F.keyPart z = p) ∨
    ∃ q ∈ sideList two, (p = q ∨ p = .middle) ∧ z ∈ (makeLayer T n b q).link.labels

private noncomputable def Drawn.place {n T b} {K : Core b} {A} {two}
    {F : Rerouting (T := T) K A} (D : Drawn (n := n) F two) (hl : T.labelling n) (hb : b ∈ T.bags)
    (har : Arity T) (hone : two = false → F.route.left = []) : Placement n T b := by
  classical
  let ids := newBagId T b
  have hinj := newBagId_injective T b hb
  have idsp := active_ids two D.bag D.ids
  have memId (p) (hp : p ∈ active two) : ids p ∈ ((active two).map D.bag).map Bag.id :=
    idsp ▸ List.mem_map_of_mem hp
  refine ⟨(active two).map D.bag,addedLayers T n b two,fun l ↦ ids (F.attachPart l),
    fun z ↦ ids (F.keyPart z),?_,?_,(added_nodup ..).1,?_,?_,(added_nodup ..).2,(fun _ hz ↦ rawKey_disjoint two hz),
    ?_,?_,?_,?_,?_⟩
  · rw [idsp]
    apply List.Nodup.map hinj
    cases two <;> simp [active,sideList]
  · intro i hi hold
    rw [idsp] at hi
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
    cases p with
    | middle => rfl
    | left => exact (block_fresh (T.bags.map Bag.id) 0 (i := 0) (by decide) hold).elim
    | right => exact (block_fresh (T.bags.map Bag.id) 0 (i := 1) (by decide) hold).elim
  · intro i hi hold
    obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p,_,rfl⟩ := added_mem.mp hm
    exact block_fresh (T.links.map Link.id) 0 (i := sideNum p) (by cases p <;> decide) hold
  · intro l hm
    obtain ⟨p,hp,rfl⟩ := added_mem.mp hm
    exact ⟨memId p (List.mem_cons_of_mem _ hp),memId .middle List.mem_cons_self⟩
  · intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact D.localLabels p hp
  · intro c hc z
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    rw [D.keys p hp,D.ids p hp]
    constructor
    · rintro (⟨hz,he⟩ | ⟨q,hq,h,hkey⟩)
      · exact Or.inl ⟨hz,congrArg ids he⟩
      · exact Or.inr ⟨_,added_mem.mpr ⟨q,hq,rfl⟩,h.imp (congrArg ids) (congrArg ids),hkey⟩
    · rintro (⟨hz,he⟩ | ⟨l,hl,hh,hkey⟩)
      · exact Or.inl ⟨hz,hinj he⟩
      · obtain ⟨q,hq,rfl⟩ := added_mem.mp hl
        exact Or.inr ⟨q,hq,hh.imp (@hinj p q) (@hinj p .middle),hkey⟩
  · exact fun z hz ↦ memId _ (active_part F two hone (hl.1 b hb).1 hz)
  · exact fun l hm hend ↦ memId _ (attach_active F two hone hl hb l hm hend)
  · exact fun l hm hend a ha ↦ congrArg ids (F.same_part hb hl har l hm hend a ha)

private theorem Drawn.treeTopology {n T b} {K : Core b} {A} {two}
    {F : Rerouting (T := T) K A} (D : Drawn (n := n) F two) (ht : T.topology) (hl : T.labelling n)
    (hb : b ∈ T.bags) (har : Arity T) (hone : two = false → F.route.left = []) :
    (D.place hl hb har hone).tree.topology := by
  apply Placement.topology _ hb ht b.id
  · change b.id ∈ ((active two).map D.bag).map Bag.id
    rw [active_ids two D.bag D.ids]
    exact List.mem_map.mpr ⟨.middle,List.mem_cons_self,rfl⟩
  · intro d hd
    change d ∈ ((active two).map D.bag).map Bag.id at hd
    rw [active_ids two D.bag D.ids] at hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    rcases List.mem_cons.mp hp with rfl | hm
    · exact .refl _
    · exact joined_rev (joined_link (added_mem.mpr ⟨p,hm,rfl⟩))
  · change (addedLayers T n b two).length + 1 = ((active two).map D.bag).length
    simp [addedLayers,sideLayers,active]

private def retained (A : Set (Fin v)) : Part → Set (Fin v)
  | .right => Aᶜ | _ => A

private noncomputable def armSlots {T : SumTree} {b : Bag} {K : Core b} {A : Set (Fin K.verts)}
    (n : ℕ) (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (p : Part) :=
  (F.route.list p ++ freshSlots K.graph A idx (makeLayer T n b p).key).map (lowerSlot (CapEdges K.graph (retained A p)))

private abbrev CapData {T b} {K : Core b} {A : Set (Fin K.verts)}
    (n : ℕ) (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (p : Part) :=
  Realizes (capGraph K.graph (retained A p)) (armSlots n F idx p) (newBagId T b p)

private noncomputable def makeCap {n T b} {K : Core b} {A : Set (Fin K.verts)} (hk : K.models)
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (ha : (cut K.graph A).ncard = 3)
    (p : Part) (hp : p ≠ .middle) (h₁ : 2 ≤ (retained A p).ncard) (h₂ : (retained A p)ᶜ.Nonempty) :
    CapData n F idx p := by
  have hcut : (cut K.graph (retained A p)).ncard = 3 := by cases p <;> simp [retained,cut_compl,ha]
  have hh := cap_geometry hk.2.1 hk.2.2.1 hk.2.2.2.1 hcut h₁ h₂
  apply realize hh.1 hh.2.1 hh.2.2
  cases p with
  | left => exact F.route.has_left (slotsOf_all hk) idx _
  | right => exact F.route.has_right (slotsOf_all hk) idx _
  | middle => contradiction

private theorem CapData.caps {n T b} {K : Core b} {A : Set (Fin K.verts)}
    {F : Rerouting (T := T) K A} {idx : Fin 3 ≃ cut K.graph A} {p : Part} (C : CapData n F idx p)
    (hp : p ≠ .middle) (hb : b ∈ T.bags) (hinj : Function.Injective b.label) (h₂ : (retained A p)ᶜ.Nonempty)
    {m : Bag} (hm : m.id = b.id) :
    Arm.caps ⟨C.bag,(makeLayer T n b p).link⟩ K (retained A p) m := by
  refine ⟨(makeLayer T n b p).arity,Or.inl ⟨C.id_eq.symm,hm.symm⟩,C.core,?_⟩
  apply fresh_frames F idx (makeLayer T n b p).key (fun i ↦ (makeLayer_fresh b p i).2 _ hb)
    hinj _ (makeLayer T n b p).labels (decide (p = .left)) (retained A p) (F.route.list p) _ h₂ C
  cases p <;> simp_all [retained,Routing.list]

private theorem armKeys {n T b} {K : Core b} {A : Set (Fin K.verts)}
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (p : Part) :
    (armSlots n F idx p).map Slot.key = (F.route.list p).map Slot.key ++ (makeLayer T n b p).link.keys := by
  rw [armSlots,List.map_map]
  change (F.route.list p ++ freshSlots K.graph A idx _).map Slot.key = _
  rw [List.map_append,freshKeys,(makeLayer T n b p).keys]

private theorem Routing.nodup {G : Graph v e} {A : Set (Fin v)} {old : List (Slot e)} (P : Routing G A old)
    (hn : (old.map Slot.key).Nodup) (p : Part) : ((P.list p).map Slot.key).Nodup := by
  have hh := (P.all.map Slot.key).nodup_iff.mp hn
  simp only [List.map_append,List.nodup_append'] at hh
  cases p with
  | left => exact hh.1.1
  | middle => exact hh.1.2.1
  | right => exact hh.2.1

private theorem Realizes.labels_injective {G : Graph v e} {xs : List (Slot e)} {id : ℕ}
    (F : Realizes G xs id) (hn : (xs.map Slot.key).Nodup) : Function.Injective F.bag.label := by
  intro i j he
  rw [F.labels,F.labels] at he
  change xs[(F.ordering i).val].key = xs[(F.ordering j).val].key at he
  let f (k : Fin xs.length) : Fin (xs.map Slot.key).length := ⟨k.val,by simpa using k.isLt⟩
  have hh : (xs.map Slot.key)[(f (F.ordering i)).val] = (xs.map Slot.key)[(f (F.ordering j)).val] := by
    simpa only [List.getElem_map,f] using he
  have hnat := (List.nodup_iff_injective_getElem.mp hn) hh
  exact F.ordering.injective (Fin.ext (congrArg (fun k : Fin (xs.map Slot.key).length ↦ k.val) hnat))

private noncomputable def rawMid {T b} {K : Core b} {A : Set (Fin K.verts)} (n : ℕ) (two : Bool)
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) : Bag :=
  bundleBag b.id (bundleRec F.route.middle idx (sideLayers T n b two))

private theorem rawMiddleNodup {n T b} {K : Core b} {A : Set (Fin K.verts)} (two : Bool)
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (hb : b ∈ T.bags) (hi : Function.Injective b.label) :
    ((bundleRec F.route.middle idx (sideLayers T n b two)).map BundleSlot.key).Nodup := by
  rw [bundleRec_keys,List.nodup_append']
  exact ⟨F.route.nodup (slotsOf_nodup K hi) .middle,(added_nodup ..).2,fun {z} hz hnew ↦
    (rawKey_disjoint two hnew).2 b hb ((F.key_mem hi z .middle).mp hz).1⟩

private theorem CapData.nodup {n T b} {K : Core b} {A : Set (Fin K.verts)}
    {F : Rerouting (T := T) K A} {idx : Fin 3 ≃ cut K.graph A} {p : Part} (C : CapData n F idx p)
    (hb : b ∈ T.bags) (hi : Function.Injective b.label) (hp : p ≠ .middle) : Function.Injective C.bag.label := by
  apply C.labels_injective
  rw [armKeys,List.nodup_append',(makeLayer T n b p).keys,List.nodup_ofFn]
  refine ⟨F.route.nodup (slotsOf_nodup K hi) p,fun i j h ↦ (layer_names_inj hp hp h).2,?_⟩
  intro z hz hnew
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hnew
  exact (makeLayer_fresh b p k).2 b hb ((F.key_mem hi _ p).mp hz).1

private theorem rawMid_virtual {n T b} {K : Core b} {A : Set (Fin K.verts)} (two : Bool)
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (hl : T.labelling n)
    {z : ℕ} (hz : z ∈ (rawMid n two F idx).labels) : n ≤ z := by
  unfold rawMid at hz
  rw [bundle_labels] at hz
  change z ∈ List.map BundleSlot.key _ at hz
  rw [bundleRec_keys] at hz
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,hh,_⟩ := F.middle_key a ha
    exact hl.2.2.2.1 l.val l.property.1 _ hh
  · exact (rawKey_disjoint two h).1

open scoped Classical in
private noncomputable def drawAll {n T b} {K : Core b} {A : Set (Fin K.verts)} {two : Bool}
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A)
    (C : ∀ p ∈ sideList two, CapData n F idx p) (hl : T.labelling n) (hb : b ∈ T.bags) :
    Drawn (n := n) F two := by
  classical
  let mid := rawMid n two F idx
  let bags (p : Part) := if h : p ∈ sideList two then (C p h).bag else mid
  have hmid : bags .middle = mid := dite_eq_right (fun h ↦ side_ne_mid h rfl)
  have hside (p) (hp : p ∈ sideList two) : bags p = (C p hp).bag := dite_eq_left hp
  have hi := (hl.1 b hb).1
  refine ⟨bags,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · rw [hmid]; rfl
    · rw [hside p h]; exact (C p h).id_eq
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · rw [hmid]
      exact ⟨bundle_injective _ _ (rawMiddleNodup two F idx hb hi),fun i hh ↦
        (hh.not_ge (rawMid_virtual two F idx hl (mem_range_self i))).elim⟩
    · rw [hside p h]
      exact ⟨CapData.nodup (C p h) hb hi (side_ne_mid h),fun i _ ↦ (C p h).localSigns i⟩
  · intro p hp z
    rcases List.mem_cons.mp hp with rfl | h
    · rw [hmid]
      change z ∈ (bundleBag b.id _).labels ↔ _
      rw [bundle_labels]
      change z ∈ List.map BundleSlot.key _ ↔ _
      rw [bundleRec_keys,List.mem_append]
      apply or_congr (F.key_mem hi z .middle)
      simp only [List.mem_flatMap,sideLayers,List.mem_map,List.map_map,Function.comp_apply,
        true_or,or_true,true_and]
      constructor
      · rintro ⟨l,⟨q,hq,rfl⟩,hk⟩
        exact ⟨q,hq,hk⟩
      · rintro ⟨q,hq,hk⟩
        exact ⟨_,⟨q,hq,rfl⟩,hk⟩
    · rw [hside p h,(C p h).labels_eq]
      change z ∈ (armSlots n F idx p).map Slot.key ↔ _
      rw [armKeys,List.mem_append,F.key_mem hi]
      apply or_congr Iff.rfl
      simp only [side_ne_mid h,or_false]
      exact ⟨fun hz ↦ ⟨p,h,rfl,hz⟩,fun ⟨_,_,he,hz⟩ ↦ he.symm ▸ hz⟩

private theorem drawAll_middle {n T b} {K : Core b} {A} {two : Bool} (F : Rerouting (T := T) K A)
    (idx : Fin 3 ≃ cut K.graph A) (C : ∀ p ∈ sideList two, CapData n F idx p) (hl : T.labelling n)
    (hb : b ∈ T.bags) : (drawAll F idx C hl hb).bag .middle = rawMid n two F idx := by
  classical
  unfold drawAll
  dsimp only
  exact dite_eq_right (fun h ↦ side_ne_mid h rfl)

private theorem drawAll_side {n T b} {K : Core b} {A} {two : Bool} (F : Rerouting (T := T) K A)
    (idx : Fin 3 ≃ cut K.graph A) (C : ∀ p ∈ sideList two, CapData n F idx p) (hl : T.labelling n)
    (hb : b ∈ T.bags) (p) (hp : p ∈ sideList two) : (drawAll F idx C hl hb).bag p = (C p hp).bag := by
  classical
  unfold drawAll
  dsimp only
  exact dite_eq_left hp

private noncomputable def freshName {T b} {K : Core b} {A} (n : ℕ) (idx : Fin 3 ≃ cut K.graph A) (p : Part)
    (j : cut K.graph A) := (makeLayer T n b p).key (idx.symm j)

private theorem CapData.left_model {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} (C : CapData n F idx .left) {R : Type} [CommRing R] (x : ℕ → R) :
    C.bag.allows x ↔ leftFit K.graph A (slotValues F.route.left x) (x ∘ freshName (T := T) n idx .left) := by
  exact (C.signedModel R x).trans ((lowerSlot_fits K.graph A _ x).trans (attached_left ..))

private theorem CapData.right_model {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} (C : CapData n F idx .right) {R : Type} [CommRing R] (x : ℕ → R) :
    C.bag.allows x ↔ rightFit K.graph A (slotValues F.route.right x) (x ∘ freshName (T := T) n idx .right) := by
  exact (C.signedModel R x).trans ((lowerSlot_fits K.graph Aᶜ _ x).trans (attached_right ..))

private theorem rawMid_two_model {n T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (idx : Fin 3 ≃ cut K.graph A) {R : Type} [CommRing R] (x : ℕ → R) :
    (rawMid n true F idx).allows x ↔ bundleFit K.graph A (slotValues F.route.middle x)
      (x ∘ freshName (T := T) n idx .left) (x ∘ freshName (T := T) n idx .right) := by
  simpa only [rawMid,bundleRec,sideLayers,sideList,ite_true,List.map_cons,List.map_nil,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc,freshName,Function.comp_def] using
    middle_two_fit K.graph A idx (makeLayer T n b .left).key (makeLayer T n b .right).key
      F.route.middle b.id x F.route.inMiddle

private theorem rawMid_one_model {n T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (idx : Fin 3 ≃ cut K.graph A) {R : Type} [CommRing R] (x : ℕ → R) :
    (rawMid n false F idx).allows x ↔ bundleFit K.graph A (slotValues F.route.middle x) 0
      (x ∘ freshName (T := T) n idx .right) := by
  simpa only [rawMid,bundleRec,sideLayers,sideList,Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,freshName,Function.comp_def] using
    middle_one_fit K.graph A idx (makeLayer T n b .right).key F.route.middle b.id x F.route.inMiddle

private theorem freshName_injective {n T b} {K : Core b} {A} (idx : Fin 3 ≃ cut K.graph A)
    (p : Part) (hp : p ≠ .middle) : Function.Injective (freshName (T := T) n idx p) := by
  intro i j he
  exact idx.symm.injective (layer_names_inj hp hp he).2

private theorem freshName_pair {n T b} {K : Core b} {A} (idx : Fin 3 ≃ cut K.graph A) :
    Function.Injective (Sum.elim (freshName (T := T) n idx .left) (freshName (T := T) n idx .right)) := by
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (freshName_injective idx .left (by decide) he)
  · exact False.elim ((show Part.left ≠ Part.right by decide) (layer_names_inj (by decide : Part.left ≠ .middle)
      (by decide : Part.right ≠ .middle) he).1)
  · exact False.elim ((show Part.right ≠ Part.left by decide) (layer_names_inj (by decide : Part.right ≠ .middle)
      (by decide : Part.left ≠ .middle) he).1)
  · exact congrArg Sum.inr (freshName_injective idx .right (by decide) he)

private theorem actual_two_trace {n T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (idx : Fin 3 ≃ cut K.graph A) (L : CapData n F idx .left) (N : CapData n F idx .right)
    (hb : b ∈ T.bags) {R : Type} [CommRing R] (hfit : ∀ x : ℕ → R, b.allows x ↔ fitsSlots K.graph (slotsOf K) x)
    (x : ℕ → R) : patchTrace [b] b.labels x ↔ patchTrace [rawMid n true F idx,L.bag,N.bag] b.labels x := by
  apply F.route.two_trace (slotsOf_labels K) _ _ (freshName_pair idx) _ hfit
    (CapData.left_model L) (CapData.right_model N) (rawMid_two_model F idx)
  rintro (i | i)
  · exact (makeLayer_fresh b .left (idx.symm i)).2 b hb
  · exact (makeLayer_fresh b .right (idx.symm i)).2 b hb

private theorem actual_one_trace {n T b} {K : Core b} {u} (hk : K.models) (F : Rerouting (T := T) K {u})
    (idx : Fin 3 ≃ cut K.graph {u}) (N : CapData n F idx .right)
    (hb : b ∈ T.bags) {R : Type} [CommRing R] (hfit : ∀ x : ℕ → R, b.allows x ↔ fitsSlots K.graph (slotsOf K) x)
    (x : ℕ → R) : patchTrace [b] b.labels x ↔ patchTrace [rawMid n false F idx,N.bag] b.labels x := by
  exact F.route.one_trace hk.2.2.1.1 (F.singleton _ rfl) (slotsOf_labels K)
    _ (freshName_injective idx .right (by decide)) (fun i ↦ (makeLayer_fresh b .right (idx.symm i)).2 b hb)
    hfit (CapData.right_model N) (rawMid_one_model F idx) x

private noncomputable def builtArm {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A} {idx}
    {p} (C : CapData n F idx p) : Arm := ⟨C.bag,(makeLayer T n b p).link⟩

private theorem build_two_split {n T b} {K : Core b} (hk : K.models) {A}
    (F : Rerouting (T := T) K A) (idx : Fin 3 ≃ cut K.graph A) (hcut : (cut K.graph A).ncard = 3)
    (hsel : (chosenLinks (T := T) K A).Nonempty) (hA : 2 ≤ A.ncard) (hB : 2 ≤ Aᶜ.ncard)
    (C : ∀ p ∈ sideList true, CapData n F idx p) (hb : b ∈ T.bags)
    (ht : T.topology) (hl : T.labelling n) (har : Arity T) :
    let D := drawAll F idx C hl hb
    Split n T (D.place hl hb har (by simp)).tree := by
  classical
  let D := drawAll F idx C hl hb
  let P := D.place hl hb har (by simp)
  let L := C .left (by simp [sideList])
  let N := C .right (by simp [sideList])
  let m := rawMid n true F idx
  have hmid : m.id = b.id := rfl
  have hA' : A.Nonempty := (Set.ncard_pos A.toFinite).mp (by omega)
  have hB' : Aᶜ.Nonempty := (Set.ncard_pos Aᶜ.toFinite).mp (by omega)
  let arms := [builtArm L,builtArm N]
  have leftCaps : (builtArm L).caps K A m := CapData.caps L (by decide) hb (hl.1 b hb).1 hB' hmid
  have rightCaps : (builtArm N).caps K Aᶜ m := CapData.caps N (by decide) hb (hl.1 b hb).1 (by simpa [retained] using hA') hmid
  have pieces : P.pieces = [m,L.bag,N.bag] := by
    change [(drawAll F idx C hl hb).bag .middle,_,_] = _
    rw [drawAll_middle,drawAll_side F idx C hl hb .left (by simp [sideList]),drawAll_side F idx C hl hb .right (by simp [sideList])]
  have hnew : P.added = arms.map Arm.link := rfl
  have htrace {R : Type} [CommRing R] (hfit : ∀ x : ℕ → R, b.allows x ↔ fitsSlots K.graph (slotsOf K) x)
      (x : ℕ → R) : patchTrace [b] (patchLabels [b] \ linkLabels []) x ↔
        patchTrace P.pieces (patchLabels [b] \ linkLabels []) x := by
    rw [pieces,show patchLabels [b] \ linkLabels [] = b.labels by ext; simp [patchLabels,linkLabels]]
    exact actual_two_trace F idx L N hb hfit x
  have hpatch := (P.layout hb).patch (D.treeTopology ht hl hb har (by simp)) (P.labelling hb ht hl) (P.boundary hb)
    (htrace (Core.slots_int hk)) (htrace (Core.slots_binary hk (hl.1 b hb).1))
  rw [pieces,hnew] at hpatch
  refine ⟨b,m,arms,K,A,hk,hcut,hsel,Or.inl ⟨hA,hB,_,_,rfl,leftCaps,rightCaps⟩,?_,hpatch⟩
  exact F.middle hl hb idx (sideLayers T n b true) b.id (rawMiddleNodup true F idx hb (hl.1 b hb).1)

private theorem build_one_split {n T b} {K : Core b} (hk : K.models) (u : Fin K.verts)
    (F : Rerouting (T := T) K {u}) (idx : Fin 3 ≃ cut K.graph {u}) (hcut : (cut K.graph {u}).ncard = 3)
    (hdup : ∃ l ∈ chosenLinks (T := T) K {u}, ∃ k ∈ chosenLinks (T := T) K {u}, l.id ≠ k.id)
    (C : ∀ p ∈ sideList false, CapData n F idx p) (hb : b ∈ T.bags)
    (ht : T.topology) (hl : T.labelling n) (har : Arity T) :
    let D := drawAll F idx C hl hb
    Split n T (D.place hl hb har (fun _ ↦ F.singleton u rfl)).tree := by
  classical
  let D := drawAll F idx C hl hb
  let P := D.place hl hb har (fun _ ↦ F.singleton u rfl)
  let N := C .right (by simp [sideList])
  let m := rawMid n false F idx
  have hmid : m.id = b.id := rfl
  let arms := [builtArm N]
  have rightCaps : (builtArm N).caps K {u}ᶜ m := CapData.caps N (by decide) hb (hl.1 b hb).1 (by simp [retained]) hmid
  have pieces : P.pieces = [m,N.bag] := by
    change [(drawAll F idx C hl hb).bag .middle,_] = _
    rw [drawAll_middle,drawAll_side F idx C hl hb .right (by simp [sideList])]
  have hnew : P.added = arms.map Arm.link := rfl
  have htrace {R : Type} [CommRing R] (hfit : ∀ x : ℕ → R, b.allows x ↔ fitsSlots K.graph (slotsOf K) x)
      (x : ℕ → R) : patchTrace [b] (patchLabels [b] \ linkLabels []) x ↔
        patchTrace P.pieces (patchLabels [b] \ linkLabels []) x := by
    rw [pieces,show patchLabels [b] \ linkLabels [] = b.labels by ext; simp [patchLabels,linkLabels]]
    exact actual_one_trace hk F idx N hb hfit x
  have hpatch := (P.layout hb).patch (D.treeTopology ht hl hb har (fun _ ↦ F.singleton u rfl))
    (P.labelling hb ht hl) (P.boundary hb) (htrace (Core.slots_int hk)) (htrace (Core.slots_binary hk (hl.1 b hb).1))
  rw [pieces,hnew] at hpatch
  refine ⟨b,m,arms,K,{u},hk,hcut,⟨hdup.choose,hdup.choose_spec.1⟩,
    Or.inr ⟨Set.ncard_singleton _,hdup,_,rfl,rightCaps⟩,?_,hpatch⟩
  exact F.middle hl hb idx (sideLayers T n b false) b.id (rawMiddleNodup false F idx hb (hl.1 b hb).1)

private noncomputable def cutOrder {G : Graph v e} {A : Set (Fin v)} (h : (cut G A).ncard = 3) :
    Fin 3 ≃ cut G A := (finCongr h.symm).trans (sortedIndex (cut G A)).symm

/-! ### The six-edge K4 and its triangle-to-spokes exchange -/

private theorem complete_four {G : Graph v e} (hv : v = 4) (he : e = 6) (hs : SimpleGraphDisplay G)
    (a b : Fin v) (hne : a ≠ b) : ∃ i, sameEnds (G.tail i) (G.head i) a b := by
  classical
  subst v e
  let P := {z : Fin 4 × Fin 4 // z.1 < z.2}
  let pair (a b : Fin 4) (h : a ≠ b) : P :=
    if hab : a < b then ⟨(a,b),hab⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm h)⟩
  have hpair (u w : Fin 4) (h : u ≠ w) : sameEnds u w (pair u w h).val.1 (pair u w h).val.2 := by
    by_cases hw : u < w <;> simp [pair,hw,sameEnds]
  let f (i : Fin 6) := pair (G.tail i) (G.head i) (hs.1 i)
  have hinj : Function.Injective f := by
    intro i j h
    have hj := hpair (G.tail j) (G.head j) (hs.1 j)
    change sameEnds _ _ (f j).val.1 (f j).val.2 at hj
    rw [← h] at hj
    exact hs.2 i j (unordered_trans (hpair (G.tail i) (G.head i) (hs.1 i)) (unordered_symm hj))
  have hsize : Fintype.card (Fin 6) = Fintype.card P := by decide
  have honto := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hsize⟩
  obtain ⟨i,hi⟩ := honto.surjective (pair a b hne)
  have hh := hpair (G.tail i) (G.head i) (hs.1 i)
  change sameEnds _ _ (f i).val.1 (f i).val.2 at hh
  rw [hi] at hh
  exact ⟨i,unordered_trans hh (unordered_symm (hpair a b hne))⟩

private def vertexSide {G : Graph v e} (center : Fin v) (i : Fin e) : Fin v :=
  if G.tail i = center then G.head i else G.tail i

private theorem star_neighbors {G : Graph v e} {S : Set (Fin e)} (h : CoherentStar G S) :
    ∃ (c : Fin v) (rev : Bool), (∀ i ∈ S, vertexSide (G := G) c i ≠ c) ∧
      InjOn (vertexSide (G := G) c) S ∧
      ∀ i ∈ S, if rev then G.head i = c ∧ G.tail i = vertexSide (G := G) c i else
        G.tail i = c ∧ G.head i = vertexSide (G := G) c i := by
  obtain ⟨_,c,_,⟨hh,hi⟩ | ⟨hh,hi⟩⟩ := h
  · have hn (i) (hm : i ∈ S) : vertexSide (G := G) c i = G.head i := if_pos (hh i hm).1
    exact ⟨c,false,fun i hm ↦ hn i hm ▸ (hh i hm).2,fun i hm k hk he ↦
      hi hm hk (((hn i hm).symm.trans he).trans (hn k hk)),fun i hm ↦ ⟨(hh i hm).1,(hn i hm).symm⟩⟩
  · have hn (i) (hm : i ∈ S) : vertexSide (G := G) c i = G.tail i := if_neg (hh i hm).2
    exact ⟨c,true,fun i hm ↦ hn i hm ▸ (hh i hm).2,fun i hm k hk he ↦
      hi hm hk (((hn i hm).symm.trans he).trans (hn k hk)),fun i hm ↦ ⟨(hh i hm).1,(hn i hm).symm⟩⟩

private structure Tetrahedron (G : Graph v e) where
  center : Fin v
  nodes : Fin 3 ↪ Fin v
  distinct : ∀ j, nodes j ≠ center
  allNodes : insert center (range nodes) = univ
  legs : Fin 3 ↪ Fin e
  rim : Fin 3 ↪ Fin e
  separates : ∀ i j, legs i ≠ rim j
  covers : ∀ i, i ∈ range legs ∨ i ∈ range rim
  reverse : Bool
  atLeg : ∀ j, if reverse then G.head (legs j) = center ∧ G.tail (legs j) = nodes j else
    G.tail (legs j) = center ∧ G.head (legs j) = nodes j
  atRim : ∀ j, sameEnds (G.tail (rim j)) (G.head (rim j)) (nodes j) (nodes (j-1))

private noncomputable def makeTetrahedron {G : Graph v e} (hv : v = 4) (he : e = 6)
    (hs : SimpleGraphDisplay G) (leg : Fin 3 ↪ Fin e) (hstar : CoherentStar G (range leg)) : Tetrahedron G := by
  classical
  let h := star_neighbors hstar
  let c := h.choose
  let rev := h.choose_spec.choose
  have hdis := h.choose_spec.choose_spec.1
  have hinj := h.choose_spec.choose_spec.2.1
  have hends := h.choose_spec.choose_spec.2.2
  let nodes : Fin 3 ↪ Fin v := ⟨fun j ↦ vertexSide (G := G) c (leg j),fun _ _ hj ↦
    leg.injective (hinj (mem_range_self _) (mem_range_self _) hj)⟩
  have hn (j) : nodes j ≠ c := hdis _ (mem_range_self j)
  have h₁ : c ∉ range nodes := fun ⟨j,hj⟩ ↦ hn j hj
  have nodeCover : insert c (range nodes) = univ := by
    apply eq_of_subset_of_ncard_le (subset_univ _)
    rw [ncard_univ,Nat.card_fin,ncard_insert_of_notMem h₁,ncard_range_of_injective nodes.injective,Nat.card_fin]; omega
  have hedges (j : Fin 3) := complete_four hv he hs (nodes j) (nodes (j-1))
      (nodes.injective.ne (by intro hj; fin_cases j <;> revert hj <;> decide))
  let r (j : Fin 3) := (hedges j).choose
  have hr (j) : sameEnds (G.tail (r j)) (G.head (r j)) (nodes j) (nodes (j-1)) := (hedges j).choose_spec
  have ri : Function.Injective r := by
    intro j k h
    have hh := hr j
    rw [h] at hh
    have hp := unordered_inj nodes.injective (unordered_trans (unordered_symm hh) (hr k))
    rcases hp with ⟨h,_⟩ | ⟨hh,hk⟩
    · exact h
    · fin_cases j <;> fin_cases k <;> revert hh hk <;> decide
  let rim : Fin 3 ↪ Fin e := ⟨r,ri⟩
  have sep (i j) : leg i ≠ rim j := by
    intro hij
    have he' := hends (leg i) (mem_range_self i)
    change (if rev then _ else _) at he'
    have hrl := hr j
    change sameEnds (G.tail (rim j)) (G.head (rim j)) _ _ at hrl
    rw [hij] at he'
    cases hvv : rev <;> simp only [hvv,Bool.false_eq_true,ite_false,ite_true] at he' <;>
      rcases hrl with ⟨ht,hh⟩ | ⟨ht,hh⟩ <;> grind
  have cover : range leg ∪ range rim = univ := by
    apply eq_of_subset_of_ncard_le (subset_univ _)
    rw [ncard_union_eq (Set.disjoint_left.mpr (by
      rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
      exact sep i j hj.symm)), ncard_range_of_injective leg.injective,ncard_range_of_injective rim.injective]
    simp [he]
  exact ⟨c,nodes,hn,nodeCover,leg,rim,sep,fun i ↦ (show i ∈ range leg ∪ range rim from cover.symm.subset (mem_univ i)),rev,
    fun j ↦ hends _ (mem_range_self _),hr⟩

private theorem solve_three_differences {R : Type} [CommRing R] (z : Fin 3 → R) :
    (∃ p : Fin 3 → R, ∀ j, z j = p (j-1) - p j) ↔ ∑ j, z j = 0 := by
  constructor
  · rintro ⟨p,hp⟩
    simp only [Fin.sum_univ_three,hp]
    change p 2 - p 0 + (p 0 - p 1) + (p 1 - p 2) = 0
    abel
  · intro hz
    simp only [Fin.sum_univ_three] at hz
    let p (j : Fin 3) : R := if j = 0 then 0 else if j = 1 then -z 1 else z 0
    refine ⟨p,fun j ↦ ?_⟩
    fin_cases j
    · change z 0 = p 2 - p 0
      simp [p]
    · change z 1 = p 0 - p 1
      simp [p]
    · change z 2 = p 1 - p 2
      simp only [p,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide,ite_false,ite_true]
      linear_combination hz

private theorem sign_comp {R : Type} [AddGroup R] (s t : Bool) (x : R) :
    signed s (signed t x) = signed (s ^^ t) x := by cases s <;> cases t <;> simp [signed]

private theorem sign_sub {R : Type} [AddCommGroup R] (s : Bool) (x y : R) :
    signed s (x-y) = signed s x - signed s y := by cases s <;> simp [signed,sub_eq_add_neg,add_comm]

private theorem sign_injective {R : Type} [AddGroup R] (s : Bool) : Function.Injective (signed (R := R) s) :=
  fun x y he ↦ by simpa only [signed_twice] using congrArg (signed s) he

private theorem unit_sign_injective : Function.Injective (fun s : Bool ↦ signed s (1 : ℤ)) := by
  rintro (a | a) (b | b) <;> decide

private def Tetrahedron.flip {G : Graph v e} (T : Tetrahedron G) (j) :=
  decide (G.tail (T.rim j) ≠ T.nodes j)

private theorem Tetrahedron.leg_value {R : Type} [CommRing R] {G : Graph v e} (T : Tetrahedron G)
    (p : Fin v → R) (j) : signed T.reverse (gradient G p (T.legs j)) = p (T.nodes j) - p T.center := by
  have hh := T.atLeg j
  cases h : T.reverse <;> simp [h] at hh <;> simp [gradient,signed,h,hh]

private theorem Tetrahedron.rim_value {R : Type} [CommRing R] {G : Graph v e} (T : Tetrahedron G)
    (p : Fin v → R) (j) : signed (T.flip j) (gradient G p (T.rim j)) = p (T.nodes (j-1)) - p (T.nodes j) := by
  have hn : T.nodes (j-1) ≠ T.nodes j := T.nodes.injective.ne (by fin_cases j <;> decide)
  rcases T.atRim j with ⟨ht,hh⟩ | ⟨ht,hh⟩ <;> simp [flip,signed,ht,hh,hn,gradient]

private theorem Tetrahedron.tension {R : Type} [CommRing R] {G : Graph v e} (T : Tetrahedron G)
    (y : Fin e → R) :
    (∃ p, y = gradient G p) ↔ ∀ j, signed (T.flip j) (y (T.rim j)) =
      signed T.reverse (y (T.legs (j-1))) - signed T.reverse (y (T.legs j)) := by
  classical
  constructor
  · rintro ⟨p,rfl⟩ j
    rw [T.rim_value,T.leg_value,T.leg_value]
    abel
  · intro h
    let z (j) := signed T.reverse (y (T.legs j))
    let p := Function.extend T.nodes z (fun _ ↦ 0)
    have hp (j) : p (T.nodes j) = z j := T.nodes.injective.extend_apply z _ j
    have h₀ : p T.center = 0 := Function.extend_apply' z _ _ (fun ⟨j,hj⟩ ↦ T.distinct j hj)
    refine ⟨p,funext fun i ↦ ?_⟩
    rcases T.covers i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · apply sign_injective T.reverse
      simp only [T.leg_value,hp,h₀,sub_zero,z]
    · apply sign_injective (T.flip j)
      rw [T.rim_value,hp,hp]
      exact h j

private structure Matching {v w : ℕ} (b m : Bag) (l : Link) (H : Graph w b.edges) (G : Graph v m.edges) where
  tetra : Tetrahedron H
  nodes : Fin 3 ↪ Fin v
  layer : Fin 3 ↪ Fin m.edges
  tail : ∀ j, G.tail (layer j) = nodes j
  head : ∀ j, G.head (layer j) = nodes (j+1)
  oldKeys : range layer = m.label ⁻¹' l.labels
  starKeys : range tetra.legs = b.label ⁻¹' l.labels
  matched : ∀ j, b.label (tetra.legs j) = m.label (layer j)

private noncomputable def makeMatch {w : ℕ} {b m : Bag} (l : Link) (H : Graph w b.edges) (G : Graph v m.edges)
    (hw : w = 4) (he : b.edges = 6) (hs : SimpleGraphDisplay H) (hst : CoherentStar H (b.label ⁻¹' l.labels))
    (ht : DirectedTriangle G (m.label ⁻¹' l.labels)) (hm : Function.Injective m.label)
    (hkeys : l.labels ⊆ b.labels) : Matching b m l H G := by
  classical
  let data := triangle_arcs ht
  let u := data.choose
  let a := data.choose_spec.choose
  obtain ⟨ha,htail,hhead⟩ := data.choose_spec.choose_spec
  have haa : range a = m.label ⁻¹' l.labels := ha
  have hmem (j) : m.label (a j) ∈ l.labels := haa.subset (mem_range_self j)
  have legs (j) : ∃ i, b.label i = m.label (a j) := hkeys (hmem j)
  let f (j) := (legs j).choose
  have hf (j) : b.label (f j) = m.label (a j) := (legs j).choose_spec
  let d : Fin 3 ↪ Fin b.edges := ⟨f,fun i j eq ↦ a.injective (hm (((hf i).symm.trans (congrArg b.label eq)).trans (hf j)))⟩
  have hd : range d = b.label ⁻¹' l.labels := by
    refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
    · rintro _ ⟨j,rfl⟩
      change b.label (f j) ∈ l.labels
      rw [hf]
      exact hmem j
    · rw [hst.1,ncard_range_of_injective d.injective,Nat.card_fin]
  let K := makeTetrahedron hw he hs d (hd.symm ▸ hst)
  exact ⟨K,u,a,htail,hhead,haa,hd,hf⟩

private def Matching.zSign {w b m l H G} (D : @Matching v w b m l H G) (j) :=
  D.tetra.reverse ^^ b.neg (D.tetra.legs j)

private def Matching.rSign {w b m l H G} (D : @Matching v w b m l H G) (j) :=
  D.tetra.flip j ^^ b.neg (D.tetra.rim j)

private theorem Matching.cap_equations {w b m l H G} (D : @Matching v w b m l H G)
    (hb : b.rep = .cographic w H) {R : Type} [CommRing R] (x : ℕ → R) :
    b.allows x ↔ ∀ j, signed (D.rSign j) (x (b.label (D.tetra.rim j))) =
      signed (D.zSign (j-1)) (x (m.label (D.layer (j-1)))) -
      signed (D.zSign j) (x (m.label (D.layer j))) := by
  rw [Bag.allows,hb]
  change (∃ p : Fin w → R, ∀ i, signed (b.neg i) (x (b.label i)) = gradient H p i) ↔ _
  simpa only [funext_iff,sign_comp,D.matched,zSign,rSign] using
    D.tetra.tension (fun i ↦ signed (b.neg i) (x (b.label i)))

private theorem Matching.rim_external {w b m l H G} (D : @Matching v w b m l H G) (j) :
    b.label (D.tetra.rim j) ∉ l.labels := by
  intro hi
  have hh : D.tetra.rim j ∈ b.label ⁻¹' l.labels := hi
  obtain ⟨k,hk⟩ := D.starKeys.symm ▸ hh
  exact D.tetra.separates k j hk

private theorem Matching.common_sign {w b m l H G} (D : @Matching v w b m l H G)
    (hb : b.rep = .cographic w H) (hm : m.rep = .graphic v G) (ht : DirectedTriangle G (m.label ⁻¹' l.labels))
    (hinj : Function.Injective m.label) (hline : SameLine b m l) :
    ∃ eps : Bool, ∀ j, (m.neg (D.layer j) ^^ D.zSign j) = eps := by
  classical
  let key (j) := m.label (D.layer j)
  have hkey : Function.Injective key := hinj.comp D.layer.injective
  let value (j) := signed (D.zSign j) (1 : ℤ)
  let x := Function.extend key value (fun _ ↦ 0)
  have hx (j) : x (m.label (D.layer j)) = value j := hkey.extend_apply value _ j
  have ho (a) (ha : a ∉ l.labels) : x a = 0 := by
    apply Function.extend_apply'
    rintro ⟨j,rfl⟩
    exact ha (D.oldKeys.subset (mem_range_self j))
  have hcap : b.allows x := (D.cap_equations hb x).mpr (by
    intro j
    rw [ho _ (D.rim_external j),hx,hx]
    simp only [value,signed_twice,sub_self,signed_zero_iff])
  have hmid := (hline x ho).mp hcap
  simp only [Bag.allows,hm] at hmid
  have hout (i) (hi : i ∉ m.label ⁻¹' l.labels) : signed (m.neg i) (x (m.label i)) = 0 :=
    (signed_zero_iff ..).mpr (ho _ hi)
  obtain ⟨r,hr⟩ := (triangle_flow ht _ hout).mp hmid
  let s (j) := m.neg (D.layer j) ^^ D.zSign j
  have hs (j) : signed (s j) (1 : ℤ) = r := by
    have hh := hr (D.layer j) (D.oldKeys.subset (mem_range_self j))
    simpa only [hx,value,sign_comp,s] using hh
  exact ⟨s 0,fun j ↦ unit_sign_injective ((hs j).trans (hs 0).symm)⟩

private noncomputable def applyLayer {m : ℕ} {X : Type} (a : Fin 3 ↪ Fin m)
    (layer : Fin 3 → X) (outside : Fin m → X) := Function.extend a layer outside

private theorem applyLayer_on {m : ℕ} {X : Type} (a : Fin 3 ↪ Fin m) (f : Fin 3 → X) (g : Fin m → X) (j) :
    applyLayer a f g (a j) = f j := a.injective.extend_apply _ _ j

private theorem applyLayer_off {m : ℕ} {X : Type} (a : Fin 3 ↪ Fin m) (f : Fin 3 → X) (g : Fin m → X)
    {i} (hi : i ∉ range a) : applyLayer a f g i = g i := Function.extend_apply' _ _ _ hi

private noncomputable def spokeGraph {m : ℕ} (G : Graph v m) (u : Fin 3 ↪ Fin v) (a : Fin 3 ↪ Fin m)
    (flip : Fin 3 → Bool) : Graph (v+1) m :=
  ⟨applyLayer a (fun j ↦ if flip j then (u j).castSucc else Fin.last v) (Fin.castSucc ∘ G.tail),
   applyLayer a (fun j ↦ if flip j then Fin.last v else (u j).castSucc) (Fin.castSucc ∘ G.head)⟩

private theorem spoke_loopless {m : ℕ} {G : Graph v m} (hl : Loopless G) (u : Fin 3 ↪ Fin v)
    (a : Fin 3 ↪ Fin m) (flip : Fin 3 → Bool) : Loopless (spokeGraph G u a flip) := by
  classical
  intro i
  by_cases h : i ∈ range a
  · obtain ⟨j,rfl⟩ := h
    cases hf : flip j <;> simp [spokeGraph,applyLayer_on,hf,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]
  · simp only [spokeGraph,applyLayer_off _ _ _ h,Function.comp_apply]
    exact (Fin.castSucc_injective _).ne (hl i)

private def edgeBalance {R : Type} [CommRing R] (G : Graph v e) (y : Fin e → R) (w : Fin v) (i : Fin e) :=
  (if G.head i = w then y i else 0) - (if G.tail i = w then y i else 0)

private def outsideBalance {R : Type} [CommRing R] (G : Graph v e) (a : Fin 3 ↪ Fin e)
    (y : Fin e → R) (w : Fin v) := open scoped Classical in
  ∑ i, if i ∈ range a then 0 else edgeBalance G y w i

private theorem split_row {R : Type} [CommRing R] (G : Graph v e) (a : Fin 3 ↪ Fin e)
    (y : Fin e → R) (w : Fin v) :
    (G.incidence.map (fun z ↦ (z : R)) *ᵥ y) w =
    outsideBalance G a y w + ∑ j, edgeBalance G y w (a j) := by
  classical
  rw [at_vertex,← Finset.sum_sub_distrib]
  change (∑ i, edgeBalance G y w i) = _
  let f (i) := if i ∈ range a then edgeBalance G y w i else 0
  have he (i) : edgeBalance G y w i = (if i ∈ range a then 0 else edgeBalance G y w i) + f i := by
    by_cases h : i ∈ range a <;> simp only [f,if_pos,if_neg,h,not_true_eq_false,ite_false,ite_true,zero_add,add_zero]
  calc
    _ = outsideBalance G a y w + ∑ i, f i := by
      rw [outsideBalance,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ he i)
    _ = _ := by rw [sum_via_range a f (fun i hi ↦ by simp only [f,if_neg hi])]; simp only [f,if_pos (mem_range_self _)]

private theorem old_layer_row {R : Type} [CommRing R] {G : Graph v e} (u : Fin 3 ↪ Fin v)
    (a : Fin 3 ↪ Fin e) (ht : ∀ j, G.tail (a j) = u j) (hh : ∀ j, G.head (a j) = u (j+1))
    (y : Fin e → R) (w : Fin v) :
    (G.incidence.map (fun z ↦ (z : R)) *ᵥ y) w =
      outsideBalance G a y w + ∑ j, if u j = w then y (a (j-1)) - y (a j) else 0 := by
  rw [split_row G a]
  congr 1
  by_cases hw : w ∈ range u
  · obtain ⟨k,rfl⟩ := hw
    simp only [edgeBalance,hh,ht,u.injective.eq_iff,← eq_sub_iff_add_eq,Finset.sum_sub_distrib]
    simp
  · have hn (j : Fin 3) : u j ≠ w := fun he ↦ hw ⟨j,he⟩
    simp [edgeBalance,hh,ht,hn]

private theorem spoke_row {R : Type} [CommRing R] (G : Graph v e) (u : Fin 3 ↪ Fin v) (a : Fin 3 ↪ Fin e)
    (flip : Fin 3 → Bool) (y z : Fin e → R) (hy : ∀ i ∉ range a, y i = z i) (w : Fin v) :
    ((spokeGraph G u a flip).incidence.map (fun k ↦ (k : R)) *ᵥ z) w.castSucc =
      outsideBalance G a y w + ∑ j, if u j = w then signed (flip j) (z (a j)) else 0 := by
  classical
  rw [split_row _ a]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ range a
    · simp only [if_pos hi]
    · simp only [if_neg hi,edgeBalance,spokeGraph,applyLayer_off _ _ _ hi,Function.comp_apply,
        Fin.castSucc_inj,hy i hi]
  · apply Finset.sum_congr rfl
    intro j _
    cases hf : flip j <;> by_cases hu : u j = w <;>
      simp [edgeBalance,spokeGraph,applyLayer_on,hf,hu,signed,Ne.symm (Fin.castSucc_ne_last w)]

private theorem spoke_center {R : Type} [CommRing R] (G : Graph v e) (u : Fin 3 ↪ Fin v) (a : Fin 3 ↪ Fin e)
    (flip : Fin 3 → Bool) (z : Fin e → R) :
    ((spokeGraph G u a flip).incidence.map (fun k ↦ (k : R)) *ᵥ z) (Fin.last v) =
      -(∑ j, signed (flip j) (z (a j))) := by
  classical
  rw [split_row _ a]
  have hzero : outsideBalance (spokeGraph G u a flip) a z (Fin.last v) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ range a
    · simp only [if_pos hi]
    · simp only [if_neg hi,edgeBalance,spokeGraph,applyLayer_off _ _ _ hi,Function.comp_apply,if_neg (Fin.castSucc_ne_last _),sub_self]
  rw [hzero,zero_add,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hf : flip j <;> simp [edgeBalance,spokeGraph,applyLayer_on,hf,signed,Fin.castSucc_ne_last]

private theorem spoke_law {R : Type} [CommRing R] {G : Graph v e} (u : Fin 3 ↪ Fin v) (a : Fin 3 ↪ Fin e)
    (ht : ∀ j, G.tail (a j) = u j) (hh : ∀ j, G.head (a j) = u (j+1))
    (f : Fin 3 → Bool) (y z : Fin e → R) (hy : ∀ i ∉ range a, y i = z i)
    (hs : ∀ j, signed (f j) (z (a j)) = y (a (j-1)) - y (a j)) :
    circulation G y ↔ circulation (spokeGraph G u a f) z := by
  have he (w : Fin v) : ((spokeGraph G u a f).incidence.map (fun k ↦ (k : R)) *ᵥ z) w.castSucc =
      (G.incidence.map (fun k ↦ (k : R)) *ᵥ y) w := by
    rw [spoke_row G u a f y z hy,old_layer_row u a ht hh]
    simp only [hs]
  constructor
  · intro hold
    apply funext
    intro w
    induction w using Fin.lastCases with
    | last =>
      rw [spoke_center,(solve_three_differences _).mp ⟨y ∘ a,hs⟩,neg_zero,Pi.zero_apply]
    | cast k => rw [he,hold,Pi.zero_apply,Pi.zero_apply]
  · intro hnew
    exact funext fun w ↦ (he w).symm.trans (congrFun hnew w.castSucc)

private def Matching.bits {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool) (j) :=
  eps ^^ D.rSign j

private noncomputable def Matching.out {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool) : Bag :=
  ⟨m.id,m.edges,.graphic (v+1) (spokeGraph G D.nodes D.layer (D.bits eps)),
    applyLayer D.layer (fun j ↦ b.label (D.tetra.rim j)) m.label,
    applyLayer D.layer (fun _ ↦ false) m.neg⟩

private theorem Matching.law {w b m l H G} (D : @Matching v w b m l H G) (hb : b.rep = .cographic w H)
    {eps : Bool} (he : ∀ j, (m.neg (D.layer j) ^^ D.zSign j) = eps)
    {R : Type} [CommRing R] (x : ℕ → R) :
    b.allows x ↔ ∀ j, signed (D.bits eps j) (x (b.label (D.tetra.rim j))) =
      signed (m.neg (D.layer (j-1))) (x (m.label (D.layer (j-1)))) -
      signed (m.neg (D.layer j)) (x (m.label (D.layer j))) := by
  have hh (j) : (eps ^^ D.zSign j) = m.neg (D.layer j) := by
    rw [← he j]
    cases m.neg (D.layer j) <;> cases D.zSign j <;> rfl
  rw [D.cap_equations hb x]
  apply forall_congr'
  intro j
  rw [← (sign_injective eps).eq_iff, sign_sub,sign_comp,sign_comp,sign_comp,hh,hh]
  rfl

private theorem Matching.off {w b m l H G} (D : @Matching v w b m l H G) {i} :
    i ∉ range D.layer ↔ m.label i ∉ l.labels := by rw [D.oldKeys]; rfl

private theorem Matching.boundary {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool) :
    (D.out eps).labels = (b.labels ∪ m.labels) \ l.labels := by
  classical
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i ∈ range D.layer
    · obtain ⟨j,rfl⟩ := hi
      simp only [out,applyLayer_on]
      exact ⟨Or.inl (mem_range_self _),D.rim_external j⟩
    · simp only [out,applyLayer_off _ _ _ hi]
      exact ⟨Or.inr (mem_range_self _),D.off.mp hi⟩
  · rintro ⟨(⟨i,rfl⟩ | ⟨i,rfl⟩),he⟩
    · rcases D.tetra.covers i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact (he (D.starKeys.subset (mem_range_self j))).elim
      · exact ⟨D.layer j,by simp only [out,applyLayer_on]⟩
    · exact ⟨i,by simp only [out,applyLayer_off _ _ _ (D.off.mpr he)]⟩

private theorem Matching.label_inj {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    (hb : Function.Injective b.label) (hm : Function.Injective m.label) (hs : b.labels ∩ m.labels ⊆ l.labels) :
    Function.Injective (D.out eps).label := by
  classical
  intro i k he
  by_cases hi : i ∈ range D.layer <;> by_cases hk : k ∈ range D.layer
  · obtain ⟨j,rfl⟩ := hi
    obtain ⟨t,rfl⟩ := hk
    simp only [out,applyLayer_on] at he
    exact congrArg D.layer (D.tetra.rim.injective (hb he))
  · obtain ⟨j,rfl⟩ := hi
    simp only [out,applyLayer_on,applyLayer_off _ _ _ hk] at he
    exact (D.rim_external j (hs ⟨mem_range_self _,⟨k,he.symm⟩⟩)).elim
  · obtain ⟨j,rfl⟩ := hk
    simp only [out,applyLayer_on,applyLayer_off _ _ _ hi] at he
    exact (D.rim_external j (hs ⟨mem_range_self _,⟨i,he⟩⟩)).elim
  · simp only [out,applyLayer_off _ _ _ hi,applyLayer_off _ _ _ hk] at he
    exact hm he

private theorem Matching.physical {n : ℕ} {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    (hm : ∀ i, m.label i < n → m.neg i = false) :
    ∀ i, (D.out eps).label i < n → (D.out eps).neg i = false := by
  classical
  intro i
  by_cases hi : i ∈ range D.layer
  · obtain ⟨j,rfl⟩ := hi
    simp only [out,applyLayer_on,imp_true_iff]
  · simpa only [out,applyLayer_off _ _ _ hi] using hm i

private def localVector {R : Type} [CommRing R] (b : Bag) (x : ℕ → R) (i : Fin b.edges) :=
  signed (b.neg i) (x (b.label i))

private theorem Matching.unchanged {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    {R : Type} [CommRing R] {x y : ℕ → R} (he : EqOn y x (D.out eps).labels) :
    ∀ i ∉ range D.layer, localVector m y i = localVector (D.out eps) x i := by
  intro i hi
  have hk : m.label i ∈ (D.out eps).labels := ⟨i,by simp only [out,applyLayer_off _ _ _ hi]⟩
  simp only [localVector,out,applyLayer_off _ _ _ hi,he hk]

private theorem Matching.onVector {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    {R : Type} [CommRing R] (x : ℕ → R) (j : Fin 3) :
    localVector (D.out eps) x (D.layer j) = x (b.label (D.tetra.rim j)) := by
  simp only [localVector,out,applyLayer_on,signed,Bool.false_eq_true,ite_false]

private theorem Matching.trace {w b m l H G} (D : @Matching v w b m l H G)
    (hb : b.rep = .cographic w H) (hm : m.rep = .graphic v G) (hi : Function.Injective m.label)
    {eps : Bool} (heps : ∀ j, (m.neg (D.layer j) ^^ D.zSign j) = eps)
    {R : Type} [CommRing R] (x : ℕ → R) :
    patchTrace [b,m] (D.out eps).labels x ↔ patchTrace [D.out eps] (D.out eps).labels x := by
  classical
  rw [one_trace_all]
  let flux : Fin m.edges → R := localVector (D.out eps) x
  have rim (j) : b.label (D.tetra.rim j) ∈ (D.out eps).labels := ⟨D.layer j,by simp only [out,applyLayer_on]⟩
  have out_iff : (D.out eps).allows x ↔ circulation (spokeGraph G D.nodes D.layer (D.bits eps)) flux := Iff.rfl
  have mid_iff (y : ℕ → R) : m.allows y ↔ circulation G (localVector m y) := by simp only [Bag.allows,hm]; rfl
  rw [out_iff]
  constructor
  · rintro ⟨y,he,h⟩
    have hcap := (D.law hb heps y).mp (h b (by simp))
    exact (spoke_law D.nodes D.layer D.tail D.head (D.bits eps) (localVector m y) flux (D.unchanged eps he)
      (fun j ↦ by rw [show flux (D.layer j) = _ from D.onVector eps x j,← he (rim j)]; exact hcap j)).mp
      ((mid_iff y).mp (h m (by simp)))
  · intro hnew
    have hz := congrFun hnew (Fin.last v)
    rw [spoke_center G D.nodes D.layer (D.bits eps) flux] at hz
    have hsum : ∑ j, signed (D.bits eps j) (flux (D.layer j)) = 0 := neg_eq_zero.mp hz
    obtain ⟨q,hq⟩ := (solve_three_differences _).mpr hsum
    obtain ⟨y,he,hy⟩ := fill_fresh (fun j ↦ m.label (D.layer j)) (hi.comp D.layer.injective)
      (D := (D.out eps).labels) (fun j hj ↦ (D.boundary eps ▸ hj).2 (D.oldKeys.subset (mem_range_self j)))
      (fun j ↦ signed (m.neg (D.layer j)) (q j)) x
    have hlocal (j) : localVector m y (D.layer j) = q j := by simp only [localVector,hy,signed_twice]
    have hdiff (j) : signed (D.bits eps j) (flux (D.layer j)) =
        localVector m y (D.layer (j-1)) - localVector m y (D.layer j) := by rw [hlocal,hlocal,hq]
    have hcap : b.allows y := (D.law hb heps y).mpr (fun j ↦ by
      rw [he (rim j),← D.onVector eps x j]; exact hdiff j)
    have hmid := (mid_iff y).mpr ((spoke_law D.nodes D.layer D.tail D.head (D.bits eps)
      (localVector m y) flux (D.unchanged eps he) hdiff).mpr hnew)
    exact ⟨y,he,fun c hc ↦ by rcases List.mem_cons.mp hc with rfl | hc; exact hcap; simpa using List.mem_singleton.mp hc ▸ hmid⟩

private theorem spoke_off {G : Graph v e} {u : Fin 3 ↪ Fin v} {a : Fin 3 ↪ Fin e} {flip : Fin 3 → Bool}
    {i} (hi : i ∉ range a) : (spokeGraph G u a flip).tail i = (G.tail i).castSucc ∧
      (spokeGraph G u a flip).head i = (G.head i).castSucc := by
  simp only [spokeGraph,applyLayer_off _ _ _ hi,Function.comp_apply,and_self]

private theorem spoke_on {G : Graph v e} {u : Fin 3 ↪ Fin v} {a : Fin 3 ↪ Fin e} {flip : Fin 3 → Bool} (j) :
    sameEnds ((spokeGraph G u a flip).tail (a j)) ((spokeGraph G u a flip).head (a j)) (Fin.last v) (u j).castSucc := by
  cases hf : flip j <;> simp [spokeGraph,applyLayer_on,hf,sameEnds]

private theorem Matching.spokes {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    (hm : m.rep = .graphic v G) (ht : DirectedTriangle G (m.label ⁻¹' l.labels)) :
    SpokeReplacement m b (D.out eps) l := by
  let f : Fin v ↪ Fin (v+1) := ⟨Fin.castSucc,Fin.castSucc_injective v⟩
  refine ⟨v,v+1,G,spokeGraph G D.nodes D.layer (D.bits eps),hm,rfl,ht,f,Fin.last v,
    fun ⟨i,hi⟩ ↦ Fin.castSucc_ne_last i hi,?_,?_,?_⟩
  · ext k
    induction k using Fin.lastCases with
    | last => simp
    | cast i => exact iff_of_true (Or.inr (mem_range_self i)) (mem_univ _)
  · intro i hi
    have hh := D.off.mpr hi
    exact ⟨i,by simp only [out,applyLayer_off _ _ _ hh],spoke_off (G := G) (u := D.nodes) (flip := D.bits eps) hh⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := D.oldKeys.symm.subset hi
    refine ⟨D.layer j,?_,?_⟩
    · simp only [out,applyLayer_on]; exact ⟨mem_range_self _,D.rim_external j⟩
    · rw [D.tail]
      exact spoke_on (G := G) (u := D.nodes) (a := D.layer) (flip := D.bits eps) j

private structure Adjacent (T : SumTree) (b m : Bag) (l : Link) : Prop where
  cap : b ∈ T.bags
  mid : m ∈ T.bags
  link : l ∈ T.links
  ends : sameEnds l.left l.right b.id m.id

private theorem Adjacent.distinct {T b m l} (J : Adjacent T b m l) (ht : T.topology) : b.id ≠ m.id := by
  intro h
  have he : l.left = l.right := by rcases J.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> grind
  exact (ht.2.2.2.1 l J.link).2.2 (he ▸ joined_self _ _)

private theorem Adjacent.incidents {T b m l} (J : Adjacent T b m l) :
    l.incident b.id ∧ l.incident m.id := by
  rcases J.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [Link.incident,h₁,h₂]

private theorem Adjacent.shared {n : ℕ} {T b m l} (J : Adjacent T b m l) (ht : T.topology) (hl : T.labelling n) :
    b.labels ∩ m.labels ⊆ l.labels := by
  intro a ha
  have hd := J.distinct ht
  have hn : n ≤ a := by
    by_contra! h
    obtain ⟨c,_,hu⟩ := hl.2.1 ⟨a,h⟩
    exact hd (congrArg Bag.id ((hu b ⟨J.cap,ha.1⟩).trans (hu m ⟨J.mid,ha.2⟩).symm))
  obtain ⟨k,hk,hb,hkey⟩ := (hl.2.2.2.2 b J.cap a hn).mp ha.1
  have hm := label_at_end hl J.mid hk hkey ha.2
  by_cases hid : k.id = l.id
  · exact (List.inj_on_of_nodup_map ht.2.2.1 hk J.link hid) ▸ hkey
  · have hpath := joined_link (ls := T.links.filter (fun k ↦ k.id != l.id)) (l := k) (by simp [hk,hid])
    apply False.elim ((ht.2.2.2.1 l J.link).2.2 ?_)
    rcases J.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;>
      rcases hb with h₃ | h₃ <;> rcases hm with h₄ | h₄ <;> first
      | exact (hd (h₃.trans h₄.symm)).elim
      | simpa only [h₃,h₄] using hpath
      | simpa only [h₃,h₄] using joined_rev hpath

private theorem Adjacent.keys {n : ℕ} {T b m l} (J : Adjacent T b m l) (hl : T.labelling n) :
    l.labels ⊆ b.labels ∧ l.labels ⊆ m.labels := by
  constructor
  · intro a ha
    exact (hl.2.2.2.2 b J.cap a (hl.2.2.2.1 l J.link a ha)).mpr ⟨l,J.link,J.incidents.1,ha⟩
  · intro a ha
    exact (hl.2.2.2.2 m J.mid a (hl.2.2.2.1 l J.link a ha)).mpr ⟨l,J.link,J.incidents.2,ha⟩

open scoped Classical in
private noncomputable def fuse (T : SumTree) (b m out : Bag) (l : Link) : SumTree :=
  ⟨out :: (T.bags.erase b).erase m,(T.links.erase l).map (moveLink b.id m.id)⟩

private noncomputable def Adjacent.layout {T b m l} (J : Adjacent T b m l) (ht : T.topology) (out : Bag)
    (ho : out.id = m.id) : Layout T (fuse T b m out l) [b,m] [out] [l] [] := by
  classical
  have hm : m ∈ T.bags.erase b := (List.mem_erase_of_ne (fun he ↦ J.distinct ht (congrArg Bag.id he.symm))).mpr J.mid
  refine ⟨(T.bags.erase b).erase m,T.links.erase l,(T.links.erase l).map (moveLink b.id m.id),
    (List.perm_cons_erase J.cap).trans ((List.perm_cons_erase hm).cons b),
    List.Perm.refl _,List.perm_cons_erase J.link,List.Perm.refl _,?_⟩
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro k _
  have hend (u) : if u ∈ [b,m].map Bag.id then moveEnd b.id m.id u ∈ [out].map Bag.id
      else moveEnd b.id m.id u = u := by
    by_cases hb : u = b.id <;> by_cases hm : u = m.id <;> simp_all [moveEnd]
  exact ⟨rfl,rfl,hend k.left,hend k.right⟩

private theorem Adjacent.topology {T b m l} (J : Adjacent T b m l) (ht : T.topology) (out : Bag)
    (ho : out.id = m.id) : (fuse T b m out l).topology := by
  classical
  let F := J.layout ht out ho
  apply F.topology ht ⟨b.id,by simp⟩ ⟨out.id,by simp⟩ out.id (by simpa using joined_self [] out.id) ?_ (internal_nil _) ?_ ?_ rfl
  · intro k hk
    obtain rfl := List.mem_singleton.mp hk
    rcases J.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂]
  · have h := (F.oldBags.map Bag.id).nodup_iff.mp ht.2.1
    change (b.id :: m.id :: F.kept.map Bag.id).Nodup at h
    change (out.id :: F.kept.map Bag.id).Nodup
    rw [ho]
    exact (List.nodup_cons.mp h).2
  · have h := (F.oldLinks.map Link.id).nodup_iff.mp ht.2.2.1
    change (l.id :: (T.links.erase l).map Link.id).Nodup at h
    change (((T.links.erase l).map (moveLink b.id m.id)).map Link.id).Nodup
    rw [List.map_map]
    exact (List.nodup_cons.mp h).2

private theorem moveLink_fused {b m : ℕ} (k : Link) :
    (moveLink b m k).incident m ↔ k.incident b ∨ k.incident m := by
  unfold Link.incident moveLink moveEnd
  split_ifs <;> grind

private theorem fuse_bags {T : SumTree} (ht : T.topology) (b m out : Bag) (l : Link) (c : Bag) :
    c ∈ (fuse T b m out l).bags ↔ c = out ∨ c ∈ T.bags ∧ c ≠ b ∧ c ≠ m := by
  classical
  change c ∈ out :: (T.bags.erase b).erase m ↔ _
  rw [List.mem_cons]
  apply or_congr_right
  constructor
  · intro h
    have hh := List.mem_of_mem_erase h
    have hN := List.Nodup.of_map Bag.id ht.2.1
    exact ⟨List.mem_of_mem_erase hh,fun he ↦ hN.not_mem_erase (he ▸ hh),
      fun he ↦ (hN.erase b).not_mem_erase (he ▸ h)⟩
  · rintro ⟨hc,hb,hm⟩
    exact (List.mem_erase_of_ne hm).mpr ((List.mem_erase_of_ne hb).mpr hc)

private theorem fuse_links {T : SumTree} (ht : T.topology) (b m out : Bag) (l k : Link) :
    k ∈ (fuse T b m out l).links ↔ ∃ t ∈ T.links, t ≠ l ∧ moveLink b.id m.id t = k := by
  classical
  let move := moveLink b.id m.id
  change k ∈ (T.links.erase l).map move ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨t,hh,rfl⟩
    exact ⟨t,List.mem_of_mem_erase hh,fun h ↦ (List.Nodup.not_mem_erase (List.Nodup.of_map Link.id ht.2.2.1)) (h ▸ hh),rfl⟩
  · rintro ⟨t,hh,hne,rfl⟩
    exact ⟨t,(List.mem_erase_of_ne hne).mpr hh,rfl⟩

private theorem Adjacent.labelling {n : ℕ} {T b m l} (J : Adjacent T b m l) (ht : T.topology) (hl : T.labelling n)
    (out : Bag) (ho : out.id = m.id) (hboundary : out.labels = (b.labels ∪ m.labels) \ l.labels)
    (hlocal : Function.Injective out.label ∧ ∀ i, out.label i < n → out.neg i = false) :
    (fuse T b m out l).labelling n := by
  classical
  let U := fuse T b m out l
  let move := moveLink b.id m.id
  let kept (c : Bag) := c ∈ T.bags ∧ c ≠ b ∧ c ≠ m
  have bag (c) : c ∈ U.bags ↔ c = out ∨ kept c := fuse_bags ht b m out l c
  have link (k) : k ∈ U.links ↔ ∃ t ∈ T.links, t ≠ l ∧ move t = k := fuse_links ht b m out l k
  have hid {c} (hc : kept c) : c.id ≠ b.id ∧ c.id ≠ m.id :=
    ⟨fun he ↦ hc.2.1 (List.inj_on_of_nodup_map ht.2.1 hc.1 J.cap he),
     fun he ↦ hc.2.2 (List.inj_on_of_nodup_map ht.2.1 hc.1 J.mid he)⟩
  have ph (a : Fin n) : a.val ∈ out.labels ↔ a.val ∈ b.labels ∨ a.val ∈ m.labels := by
    rw [hboundary]
    exact and_iff_left (fun h ↦ a.isLt.not_ge (hl.2.2.2.1 l J.link _ h))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc
    rcases (bag c).mp hc with rfl | hk
    · exact hlocal
    · exact hl.1 c hk.1
  · intro a
    obtain ⟨c,⟨hc,hkey⟩,hu⟩ := hl.2.1 a
    by_cases hf : c = b ∨ c = m
    · have hh : a.val ∈ out.labels := (ph a).mpr (by rcases hf with rfl | rfl; exact Or.inl hkey; exact Or.inr hkey)
      refine ⟨out,⟨(bag out).mpr (Or.inl rfl),hh⟩,?_⟩
      rintro d ⟨hd,ha⟩
      rcases (bag d).mp hd with he | hk
      · exact he
      · have he := hu d ⟨hk.1,ha⟩
        rcases hf with rfl | rfl
        · exact (hk.2.1 he).elim
        · exact (hk.2.2 he).elim
    · have hkb : kept c := ⟨hc,fun h ↦ hf (.inl h),fun h ↦ hf (.inr h)⟩
      refine ⟨c,⟨(bag c).mpr (.inr hkb),hkey⟩,?_⟩
      rintro d ⟨hd,ha⟩
      rcases (bag d).mp hd with rfl | hk
      · rcases (ph a).mp ha with h | h
        · exact (hf (.inl (hu b ⟨J.cap,h⟩).symm)).elim
        · exact (hf (.inr (hu m ⟨J.mid,h⟩).symm)).elim
      · exact hu d ⟨hk.1,ha⟩
  · change (((T.links.erase l).map move).flatMap Link.keys).Nodup
    rw [List.flatMap_map]
    have h := ((List.perm_cons_erase J.link).flatMap (fun k _ ↦ List.Perm.refl k.keys)).nodup_iff.mp hl.2.2.1
    exact (List.nodup_append'.mp h).2.1
  · intro k hk a ha
    obtain ⟨t,hh,_,rfl⟩ := (link k).mp hk
    exact hl.2.2.2.1 t hh a ha
  · intro c hc a hn
    rcases (bag c).mp hc with rfl | hk
    · rw [hboundary]
      constructor
      · rintro ⟨ha,hnot⟩
        have hinc : ∃ k ∈ T.links, (k.incident b.id ∨ k.incident m.id) ∧ a ∈ k.keys := by
          rcases ha with h | h
          · obtain ⟨k,hh,hi,hk'⟩ := (hl.2.2.2.2 b J.cap a hn).mp h
            exact ⟨k,hh,.inl hi,hk'⟩
          · obtain ⟨k,hh,hi,hk'⟩ := (hl.2.2.2.2 m J.mid a hn).mp h
            exact ⟨k,hh,.inr hi,hk'⟩
        obtain ⟨k,hk',hi,ha⟩ := hinc
        have hne : k ≠ l := fun he ↦ hnot (he ▸ ha)
        exact ⟨move k,(link _).mpr ⟨k,hk',hne,rfl⟩,ho.symm ▸ (moveLink_fused k).mpr hi,ha⟩
      · rintro ⟨k,hk',hi,ha⟩
        obtain ⟨t,hh,hne,rfl⟩ := (link k).mp hk'
        refine ⟨?_,fun h ↦ hne (key_owner hl.2.2.1 hh J.link ha h)⟩
        rw [ho] at hi
        rcases (moveLink_fused t).mp hi with h | h
        · exact Or.inl ((hl.2.2.2.2 b J.cap a hn).mpr ⟨t,hh,h,ha⟩)
        · exact Or.inr ((hl.2.2.2.2 m J.mid a hn).mpr ⟨t,hh,h,ha⟩)
    · rw [hl.2.2.2.2 c hk.1 a hn]
      have hsame (k) : (move k).incident c.id ↔ k.incident c.id := moveLink_out (hid hk).1 (fun _ ↦ (hid hk).2)
      constructor
      · rintro ⟨k,hh,hi,ha⟩
        have hne : k ≠ l := by
          rintro rfl
          rcases J.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hi with he | he <;> grind [hid hk]
        exact ⟨move k,(link _).mpr ⟨k,hh,hne,rfl⟩,(hsame k).mpr hi,ha⟩
      · rintro ⟨k,hh,hi,ha⟩
        obtain ⟨t,ht',_,rfl⟩ := (link k).mp hh
        exact ⟨t,ht',(hsame t).mp hi,ha⟩

private theorem Matching.patch {n : ℕ} {T : SumTree} {w b m l H G} (D : @Matching v w b m l H G)
    (J : Adjacent T b m l) (ht : T.topology) (hl : T.labelling n) (hH : b.rep = .cographic w H)
    (hg : m.rep = .graphic v G) {eps : Bool} (hcommon : ∀ j, (m.neg (D.layer j) ^^ D.zSign j) = eps) :
    Patch n T (fuse T b m (D.out eps) l) [b,m] [D.out eps] [l] [] := by
  let out := D.out eps
  have hlab := J.labelling ht hl out rfl (D.boundary eps)
    ⟨D.label_inj eps (hl.1 b J.cap).1 (hl.1 m J.mid).1 (J.shared ht hl),D.physical eps (hl.1 m J.mid).2⟩
  have hbd : patchLabels [b,m] \ linkLabels [l] = out.labels := by
    rw [show out.labels = _ from D.boundary eps]
    ext z
    simp [patchLabels,linkLabels]
  apply (J.layout ht out rfl).patch (J.topology ht out rfl) hlab
  · rw [hbd]; ext; simp [patchLabels,linkLabels]
  · intro x; rw [hbd]; exact D.trace hH hg (hl.1 m J.mid).1 hcommon x
  · intro x; rw [hbd]; exact D.trace hH hg (hl.1 m J.mid).1 hcommon x

/-! ### Transport of the remaining separator cuts to the children -/

private theorem eq_on_paths {X : Type} {G : Graph v e} {S : Set (Fin e)}
    (p : Fin v → X) (h : ∀ i ∈ S, p (G.tail i) = p (G.head i)) {u w} (hp : G.joined S u w) :
    p u = p w := by
  induction hp with
  | rel _ _ hh => obtain ⟨i,hi,rfl,rfl⟩ := hh; exact h i hi
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

private theorem equal_cut_shores {G : Graph v e} (hc : G.Connected) {B C : Set (Fin v)}
    (h : cut G B = cut G C) : B = C ∨ B = Cᶜ := by
  classical
  let p (w : Fin v) := decide (w ∈ B ↔ w ∈ C)
  have hh (u w : Fin v) : p u = p w := by
    apply eq_on_paths p _ (hc u w)
    intro i _
    have he : (i ∈ cut G B) ↔ (i ∈ cut G C) := h ▸ Iff.rfl
    simp only [cut,mem_setOf_eq] at he
    simp only [p,decide_eq_decide]
    tauto
  by_cases he : ∀ w, w ∈ B ↔ w ∈ C
  · exact Or.inl (Set.ext he)
  · push Not at he
    obtain ⟨u,hu⟩ := he
    right
    ext w
    have hf : p w = false := (hh w u).trans (decide_eq_false (by tauto))
    have hn : ¬ (w ∈ B ↔ w ∈ C) := of_decide_eq_false hf
    change w ∈ B ↔ w ∉ C
    tauto

private theorem singleton_survives {G : Graph v e} (hc : G.Connected) {B A : Set (Fin v)} {u}
    (he : cut G B = cut G {u}) (hb : B ⊂ A) (ha : Aᶜ.Nonempty) : B = {u} := by
  rcases equal_cut_shores hc he with h | h
  · exact h
  · obtain ⟨w,hw⟩ := ha
    obtain ⟨x,hx,hxb⟩ := Set.exists_of_ssubset hb
    have hx' : x = u := by simpa [h] using hxb
    have hw' : w = u := by simpa [h] using show w ∉ B from fun h' ↦ hw (hb.subset h')
    exact (hw (hw'.trans hx'.symm ▸ hx)).elim

private theorem core_connected {b : Bag} {K : Core b} (hk : K.models) : K.graph.Connected :=
  fun u w ↦ by simpa [surviving] using hk.2.2.2.1 ∅ (by simp) u (by simp) w (by simp)

private theorem Realizes.transport_cut {G : Graph v e} {xs id} (C : Realizes G xs id) (B : Set (Fin v)) :
    C.edge '' cut C.core.graph (C.vertex ⁻¹' B) = cut G B := by
  ext j
  obtain ⟨k,rfl⟩ := C.edge.surjective j
  simp only [C.edge.injective.mem_set_image,cut,mem_setOf_eq,mem_preimage,C.tails,C.heads]

private theorem TriAt.subset_labels {n : ℕ} {T b} (hl : T.labelling n) (hb : b ∈ T.bags) (l : TriAt T b) :
    l.val.labels ⊆ b.labels := fun a ha ↦ (hl.2.2.2.2 b hb a (hl.2.2.2.1 _ l.property.1 _ ha)).mpr
      ⟨_,l.property.1,l.property.2.1,ha⟩

private theorem Rerouting.tag_shore {T b} {K : Core b} {A} (F : Rerouting (T := T) K A) (l : TriAt T b)
    {p : Part} (hp : p ≠ .middle) (ht : F.tag l = p) :
    ∃ B ⊂ retained A p, cut K.graph B = K.projection l.val.labels := by
  have h := F.spec l
  rw [ht] at h
  cases p with
  | left | right => exact h
  | middle => contradiction

private theorem Rerouting.tag_projection {T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (l : TriAt T b) : slotProjection (F.route.list (F.tag l)) l.val.labels = K.projection l.val.labels := by
  rw [← slotsOf_projection K l.val.labels]
  ext j
  constructor
  · rintro ⟨a,ha,hk,hc⟩
    exact ⟨a,((F.mem_list _ _).mp ha).1,hk,hc⟩
  · rintro ⟨a,ha,hk,hc⟩
    exact ⟨a,(F.mem_list _ _).mpr ⟨ha,F.whole l a hk⟩,hk,hc⟩

private theorem CapData.projection_old {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b) (ht : F.tag l = p)
    (hl : T.labelling n) (hb : b ∈ T.bags) :
    C.edge '' C.core.projection l.val.labels = keptEdge (CapEdges K.graph (retained A p)) ⁻¹' K.projection l.val.labels := by
  rw [C.projection,armSlots,lowerSlot_projection,← F.tag_projection l,ht]
  apply congrArg (Set.preimage _)
  ext j
  constructor
  · rintro ⟨a,hm,hk,hc⟩
    rcases List.mem_append.mp hm with ha | ha
    · exact ⟨a,ha,hk,hc⟩
    · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
      exact ((makeLayer_fresh b p k).2 b hb (l.subset_labels hl hb hk)).elim
  · rintro ⟨a,ha,hk,hc⟩
    exact ⟨a,List.mem_append_left _ ha,hk,hc⟩

private theorem CapData.projection_lift {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b) (hp : p ≠ .middle)
    (ht : F.tag l = p) (hl : T.labelling n) (hb : b ∈ T.bags) :
    (keptEdge (CapEdges K.graph (retained A p)) ∘ C.edge) '' C.core.projection l.val.labels = K.projection l.val.labels := by
  rw [image_comp,C.projection_old l ht hl hb,image_preimage_eq_inter_range,range_keptEdge]
  obtain ⟨B,hB,he⟩ := F.tag_shore l hp ht
  rw [← he]
  exact inter_eq_self_of_subset_left (fun _ hi ↦ cut_within hB.subset hi)

private theorem CapData.old_cut {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b) (hp : p ≠ .middle)
    (ht : F.tag l = p) (hl : T.labelling n) (hb : b ∈ T.bags) {B} (hB : B ⊆ retained A p)
    (he : cut K.graph B = K.projection l.val.labels) :
    C.core.projection l.val.labels = cut C.core.graph (C.vertex ⁻¹' (capVertex (retained A p) '' B)) := by
  apply ((keptEdge (CapEdges K.graph (retained A p))).injective.comp C.edge.injective).image_injective
  rw [C.projection_lift l hp ht hl hb,image_comp,C.transport_cut,cap_cut_lifts _ hB,he]

private theorem CapData.old_cut_size {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b) (hp : p ≠ .middle)
    (ht : F.tag l = p) (hl : T.labelling n) (hb : b ∈ T.bags) :
    (C.core.projection l.val.labels).ncard = (K.projection l.val.labels).ncard := by
  rw [← C.projection_lift l hp ht hl hb,ncard_image_of_injective _ ((keptEdge _).injective.comp C.edge.injective)]

private theorem CapData.old_star {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b) (hp : p ≠ .middle)
    (ht : F.tag l = p) (hl : T.labelling n) (hb : b ∈ T.bags) (hk : K.models)
    (hne : (retained A p)ᶜ.Nonempty) {u} (hu : K.projection l.val.labels = cut K.graph {u}) :
    ∃ a, C.core.projection l.val.labels = cut C.core.graph {a} := by
  obtain ⟨B,hB,he⟩ := F.tag_shore l hp ht
  have h := singleton_survives (core_connected hk) (he.trans hu) hB hne
  refine ⟨C.vertex.symm (capVertex (retained A p) u),?_⟩
  rw [C.old_cut l hp ht hl hb hB.subset he,h,image_singleton]
  congr 1
  ext w
  simp [Equiv.apply_eq_iff_eq_symm_apply]

private theorem CapData.fresh_lift {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (hb : b ∈ T.bags) :
    (keptEdge (CapEdges K.graph (retained A p)) ∘ C.edge) '' C.core.projection (makeLayer T n b p).link.labels =
      cut K.graph A := by
  rw [image_comp,C.projection,armSlots,lowerSlot_projection,(makeLayer T n b p).labels,
    fresh_projection idx _ _ (by
      rintro a ha ⟨k,hk⟩
      exact (makeLayer_fresh b p k).2 b hb (hk.symm ▸ slotsOf_labels K a ((F.mem_list p a).mp ha).1)),
    image_preimage_eq_inter_range,range_keptEdge]
  apply inter_eq_self_of_subset_left
  intro i hi
  cases p with
  | left | middle => exact (fresh_inside_both (A := A) ⟨i,hi⟩).1
  | right => exact (fresh_inside_both (A := A) ⟨i,hi⟩).2

private theorem CapData.fresh_star {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (hb : b ∈ T.bags) :
    C.core.projection (makeLayer T n b p).link.labels = cut C.core.graph {C.vertex.symm (capPoint (retained A p))} := by
  have h (w : Fin _) : C.vertex ⁻¹' {w} = {C.vertex.symm w} := by ext; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [← h]
  apply ((keptEdge (CapEdges K.graph (retained A p))).injective.comp C.edge.injective).image_injective
  rw [C.fresh_lift hb,image_comp,C.transport_cut,cap_fresh_star]
  cases p <;> simp [retained,cut_compl]

private theorem CapData.fresh_distinct {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b)
    (hp : p ≠ .middle) (ht : F.tag l = p) (hl : T.labelling n) (hb : b ∈ T.bags) :
    C.core.projection l.val.labels ≠ C.core.projection (makeLayer T n b p).link.labels := by
  intro hh
  have he := congrArg (Set.image (keptEdge (CapEdges K.graph (retained A p)) ∘ C.edge)) hh
  rw [C.projection_lift l hp ht hl hb,C.fresh_lift hb] at he
  exact hp (ht.symm.trans ((F.middle_iff l).mpr he))

private theorem cut_shore_constant {R : Type} [CommRing R] {G : Graph v e}
    (hc : VertexConnected G) {A : Set (Fin v)} (ha : (cut G A).ncard = 3) {p : Fin v → R}
    (h : ∀ i, G.tail i ∈ A → G.head i ∈ A → gradient G p i = 0) {u w} (hu : u ∈ A) (hw : w ∈ A) :
    p u = p w := by
  have hj : G.joined (inside G A) u w := by
    simpa only [Set.sdiff_empty] using shore_after_one hc ha ∅ (by simp) (u := u) (w := w)
      (by simpa using hu) (by simpa using hw)
  exact eq_on_paths (S := inside G A) p (fun i hi ↦ (sub_eq_zero.mp (h i hi.1 hi.2)).symm) hj

private theorem cap_supported {R : Type} [CommRing R] {G : Graph v e} (hc : VertexConnected G)
    {A : Set (Fin v)} (ha : (cut G A).ncard = 3) (hne : Aᶜ.Nonempty) (z : Fin e → R)
    (hz : ∀ i ∉ CapEdges G A, z i = 0) :
    (∃ p, z = gradient G p) ↔ capFit G A z := by
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨p,p hne.choose,fun u hu ↦ ?_,fun _ _ ↦ rfl⟩
    exact cut_shore_constant hc ((congrArg Set.ncard (cut_compl G A)).trans ha)
      (fun i ht hh ↦ hz i (not_or.mpr ⟨ht,hh⟩)) hu hne.choose_spec
  · rintro ⟨p,a,hp,hz'⟩
    refine ⟨p,funext fun i ↦ ?_⟩
    by_cases hi : i ∈ CapEdges G A
    · exact hz' i hi
    · have hh : G.tail i ∉ A ∧ G.head i ∉ A := not_or.mp hi
      simp only [hz i hi,gradient,hp _ hh.1,hp _ hh.2,sub_self]

private theorem cut_supported {R : Type} [CommRing R] {G : Graph v e} (hc : VertexConnected G)
    {A : Set (Fin v)} (ha : (cut G A).ncard = 3) (j₀ : cut G A) (z : Fin e → R)
    (hz : ∀ i ∉ cut G A, z i = 0) :
    (∃ p, z = gradient G p) ↔ ∃ h, ∀ j : cut G A, refValue G A j (z j) = h := by
  classical
  constructor
  · rintro ⟨p,rfl⟩
    have hleft (j : cut G A) : p (shoreEnd G A j) = p (shoreEnd G A j₀) :=
      cut_shore_constant hc ha (fun i ht hh ↦ hz i (fun h ↦ h (iff_of_true ht hh)))
        (shoreEnd_mem j.property) (shoreEnd_mem j₀.property)
    have hright (j : cut G A) : p (shoreEnd G Aᶜ j) = p (shoreEnd G Aᶜ j₀) :=
      cut_shore_constant hc ((congrArg Set.ncard (cut_compl G A)).trans ha)
        (fun i ht hh ↦ hz i (fun h ↦ h (iff_of_false ht hh))) (shoreEnd_other j) (shoreEnd_other j₀)
    exact ⟨_,fun j ↦ by rw [ref_gradient,hright,hleft]⟩
  · rintro ⟨h,hh⟩
    let p (u : Fin v) := if u ∈ A then 0 else h
    refine ⟨p,funext fun i ↦ ?_⟩
    by_cases hi : i ∈ cut G A
    · let j : cut G A := ⟨i,hi⟩
      apply ref_injective G A i
      change refValue G A j (z j) = refValue G A j (gradient G p j)
      rw [ref_gradient,hh]
      simp only [p,if_pos (shoreEnd_mem j.property),if_neg (shoreEnd_other j),sub_zero]
    · have he : G.tail i ∈ A ↔ G.head i ∈ A := Classical.not_not.mp hi
      simp only [hz i hi,gradient,p,he,sub_self]

private theorem slotValues_zero_on {R : Type} [CommRing R] (xs : List (Slot e)) (x : ℕ → R)
    (h : ∀ a ∈ xs, x a.key = 0) : slotValues xs x = 0 := by
  funext j
  induction xs with
  | nil => simp [slotValues]
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    simp only [slotValues,List.map_cons,List.sum_cons] at hh ⊢
    rw [ha,hh]
    simp [signed]

private theorem Rerouting.unsupported {R : Type} [CommRing R] {T b} {K : Core b} {A}
    (F : Rerouting (T := T) K A) (l : TriAt T b) (x : ℕ → R)
    (hx : ∀ a ∉ l.val.labels, x a = 0) {p} (hp : p ≠ F.tag l) : slotValues (F.route.list p) x = 0 :=
  slotValues_zero_on _ x (fun a ha ↦ hx _ (fun hk ↦ hp (((F.mem_list p a).mp ha).2.symm.trans (F.whole l a hk))))

private theorem Rerouting.supported_values {R : Type} [CommRing R] {T b} {K : Core b} {A}
    (F : Rerouting (T := T) K A) (l : TriAt T b) (x : ℕ → R) (hx : ∀ a ∉ l.val.labels, x a = 0) :
    slotValues (slotsOf K) x = slotValues (F.route.list (F.tag l)) x := by
  rw [slotValues_perm F.route.all x]
  funext j
  simp only [slotValues_append]
  cases h : F.tag l with
  | left =>
    have hm := F.unsupported l x hx (p := .middle) (by simp [h])
    have hr := F.unsupported l x hx (p := .right) (by simp [h])
    simp only [Routing.list] at hm hr ⊢
    simp [hm,hr]
  | middle =>
    have hl := F.unsupported l x hx (p := .left) (by simp [h])
    have hr := F.unsupported l x hx (p := .right) (by simp [h])
    simp only [Routing.list] at hl hr ⊢
    simp [hl,hr]
  | right =>
    have hl := F.unsupported l x hx (p := .left) (by simp [h])
    have hm := F.unsupported l x hx (p := .middle) (by simp [h])
    simp only [Routing.list] at hl hm ⊢
    simp [hl,hm]

private theorem CapData.old_line {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (l : TriAt T b)
    (hp : p ≠ .middle) (ht : F.tag l = p) (hl : T.labelling n) (hb : b ∈ T.bags)
    (hk : K.models) (hcut : (cut K.graph A).ncard = 3) (hne : (retained A p)ᶜ.Nonempty) :
    SameLine b C.bag l.val := by
  intro x hx
  have hz : slotValues (freshSlots K.graph A idx (makeLayer T n b p).key) x = 0 := by
    apply slotValues_zero_on
    intro a ha
    obtain ⟨j,rfl⟩ := (freshSlots_mem ..).mp ha
    exact hx _ (fun h ↦ (makeLayer_fresh b p j).2 b hb (l.subset_labels hl hb h))
  have hz' (i) (hi : i ∉ CapEdges K.graph (retained A p)) : slotValues (F.route.list p) x i = 0 := by
    apply missing_sum
    intro a ha hcls
    apply hi
    cases p with
    | left => exact F.route.keepLeft a ha i hcls
    | right => exact F.route.keepRight a ha i hcls
    | middle => contradiction
  have hret : (cut K.graph (retained A p)).ncard = 3 := by cases p <;> simp [retained,cut_compl,hcut]
  rw [Core.slots_int hk,C.signedModel ℤ,armSlots,lowerSlot_fits]
  change (∃ g, slotValues (slotsOf K) x = gradient K.graph g) ↔
    capFit K.graph (retained A p) (slotValues (_ ++ _) x)
  rw [F.supported_values l x hx,ht,show slotValues (F.route.list p ++ freshSlots K.graph A idx (makeLayer T n b p).key) x =
      slotValues (F.route.list p) x by funext j; rw [slotValues_append,hz,Pi.zero_apply,add_zero]]
  exact cap_supported hk.2.2.2.1 hret hne _ hz'

private theorem freshName_old_zero {n T b} {K : Core b} {A} (idx : Fin 3 ≃ cut K.graph A) (p : Part)
    (l : TriAt T b) (hb : b ∈ T.bags) (hl : T.labelling n) {R : Type} [CommRing R]
    (x : ℕ → R) (hx : ∀ a ∉ l.val.labels, x a = 0) : x ∘ freshName (T := T) n idx p = 0 :=
  funext fun j ↦ hx _ (fun h ↦ (makeLayer_fresh b p (idx.symm j)).2 b hb (l.subset_labels hl hb h))

private theorem rawMid_old_line {n T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (idx : Fin 3 ≃ cut K.graph A) (two : Bool) (l : TriAt T b) (ht : F.tag l = .middle)
    (hl : T.labelling n) (hb : b ∈ T.bags) (hk : K.models) (hcut : (cut K.graph A).ncard = 3) :
    SameLine b (rawMid n two F idx) l.val := by
  intro x hx
  have hz (i) (hi : i ∉ cut K.graph A) : slotValues F.route.middle x i = 0 := missing_sum _ _ _
    (fun a ha hc ↦ by obtain ⟨j,hj⟩ := F.route.inMiddle a ha; exact hi (Option.some.inj (hj.symm.trans hc) ▸ j.property))
  have h₁ := freshName_old_zero idx .left l hb hl x hx
  have h₂ := freshName_old_zero idx .right l hb hl x hx
  rw [Core.slots_int hk,fitsSlots,F.supported_values l x hx,ht]
  have hh := cut_supported hk.2.2.2.1 hcut (idx 0) (slotValues F.route.middle x) hz
  cases two <;> first
    | simpa only [rawMid_two_model,h₁,h₂,bundleFit,Pi.zero_apply,sub_zero,Routing.list] using hh
    | simpa only [rawMid_one_model,h₁,h₂,bundleFit,Pi.zero_apply,sub_zero,Routing.list] using hh

private def Constant {X R : Type} (s : X → R) : Prop := ∃ h, ∀ j, s j = h

private theorem left_zero {R : Type} [CommRing R] {G : Graph v e} (hc : VertexConnected G)
    {A : Set (Fin v)} (ha : (cut G A).ncard = 3) (j₀ : cut G A) (s : cut G A → R) :
    leftFit G A 0 s ↔ Constant s := by
  constructor
  · rintro ⟨p,a,hp,hz⟩
    have hh (j : cut G A) : p (shoreEnd G A j) = p (shoreEnd G A j₀) :=
      cut_shore_constant hc ha (fun i ht hh ↦ (hp i ht hh).symm) (shoreEnd_mem j.property) (shoreEnd_mem j₀.property)
    exact ⟨_,fun j ↦ by simpa [refValue,hh j] using hz j⟩
  · rintro ⟨a,ha⟩
    exact ⟨0,a,fun _ _ _ ↦ by simp [gradient],fun j ↦ by simp [refValue,ha]⟩

private theorem right_zero {R : Type} [CommRing R] {G : Graph v e} (hc : VertexConnected G)
    {A : Set (Fin v)} (ha : (cut G A).ncard = 3) (j₀ : cut G A) (s : cut G A → R) :
    rightFit G A 0 s ↔ Constant s := by
  constructor
  · rintro ⟨p,a,hp,hz⟩
    have hh (j : cut G A) : p (shoreEnd G Aᶜ j) = p (shoreEnd G Aᶜ j₀) :=
      cut_shore_constant hc ((congrArg Set.ncard (cut_compl G A)).trans ha)
        (fun i ht hh ↦ (hp i ht hh).symm) (shoreEnd_other j) (shoreEnd_other j₀)
    exact ⟨_,fun j ↦ by simpa [refValue,hh j] using hz j⟩
  · rintro ⟨a,ha⟩
    exact ⟨0,-a,fun _ _ _ ↦ by simp [gradient],fun j ↦ by simp [refValue,ha]⟩

private theorem bundle_zero {R : Type} [CommRing R] {G : Graph v e} {A : Set (Fin v)}
    (s : cut G A → R) : (bundleFit G A 0 0 s ↔ Constant s) ∧ (bundleFit G A 0 s 0 ↔ Constant s) := by
  have hh : (∃ h, ∀ j, -s j = h) ↔ Constant s := by
    constructor <;> rintro ⟨h,hh⟩ <;> refine ⟨-h,fun j ↦ ?_⟩
    · rw [← hh j,neg_neg]
    · rw [hh j]
  constructor <;> simpa [bundleFit,refValue] using hh

private theorem Rerouting.fresh_values {n : ℕ} {T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (p q : Part) (hb : b ∈ T.bags) {R : Type} [CommRing R] (x : ℕ → R)
    (hx : ∀ a ∉ (makeLayer T n b p).link.labels, x a = 0) : slotValues (F.route.list q) x = 0 := by
  refine slotValues_zero_on _ x (fun a ha ↦ hx _ ?_)
  rintro hk
  obtain ⟨j,hj⟩ := (makeLayer T n b p).labels ▸ hk
  exact (makeLayer_fresh b p j).2 b hb (hj.symm ▸ slotsOf_labels K a ((F.mem_list q a).mp ha).1)

private theorem other_fresh_zero {n T b} {K : Core b} {A} (idx : Fin 3 ≃ cut K.graph A)
    {p q : Part} (hp : p ≠ .middle) (hq : q ≠ .middle) (hne : q ≠ p) {R : Type} [CommRing R] (x : ℕ → R)
    (hx : ∀ a ∉ (makeLayer T n b p).link.labels, x a = 0) : x ∘ freshName (T := T) n idx q = 0 := by
  apply funext
  intro j
  apply hx
  intro hk
  obtain ⟨k,hk⟩ := (makeLayer T n b p).labels ▸ hk
  exact hne (layer_names_inj hp hq hk).1.symm

private theorem CapData.fresh_line {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {two : Bool} {p : Part} (C : CapData n F idx p)
    (hp : p ∈ sideList two) (hb : b ∈ T.bags) (hk : K.models) (ha : (cut K.graph A).ncard = 3) :
    SameLine C.bag (rawMid n two F idx) (makeLayer T n b p).link := by
  intro x hx
  have hm : slotValues F.route.middle x = 0 := F.fresh_values p .middle hb x hx
  cases two <;> cases p <;> simp [sideList] at hp
  · rw [C.right_model,rawMid_one_model,show slotValues F.route.right x = 0 from F.fresh_values .right .right hb x hx,hm,
      right_zero hk.2.2.2.1 ha (idx 0),(bundle_zero _).1]
  · rw [C.left_model,rawMid_two_model,show slotValues F.route.left x = 0 from F.fresh_values .left .left hb x hx,hm,
      other_fresh_zero idx (by decide : Part.left ≠ .middle) (by decide : Part.right ≠ .middle) (by decide) x hx,
      left_zero hk.2.2.2.1 ha (idx 0),(bundle_zero _).2]
  · rw [C.right_model,rawMid_two_model,show slotValues F.route.right x = 0 from F.fresh_values .right .right hb x hx,hm,
      other_fresh_zero idx (by decide : Part.right ≠ .middle) (by decide : Part.left ≠ .middle) (by decide) x hx,
      right_zero hk.2.2.2.1 ha (idx 0),(bundle_zero _).1]

/-! ### Active cographic bags and their stopping criterion -/

private def IsOld (O : SumTree) (l : Link) : Prop := l.id ∈ O.links.map Link.id

private def Protected {T : SumTree} {b : Bag} (O : SumTree) (K : Core b) : Prop :=
  ∀ l : TriAt T b, ¬ IsOld O l.val →
    (∃ u, K.projection l.val.labels = cut K.graph {u}) ∧
    ∀ k : TriAt T b, K.projection k.val.labels = K.projection l.val.labels → k = l

private def SingletonClasses {T : SumTree} {b : Bag} (K : Core b) : Prop :=
  ∀ l ∈ T.links, l.incident b.id → l.keys.length = 1 → ∀ i, b.label i ∈ l.labels → K.cls i ≠ none

private structure Frame (O T : SumTree) (b : Bag) where
  core : Core b
  models : core.models
  graph : ∃ (v : ℕ) (G : Graph v b.edges), b.rep = .cographic v G ∧ G.Connected
  cuts : CutInterfaces (T := T) core
  reserved : Protected (T := T) O core
  singles : SingletonClasses (T := T) core

private def Ready {T : SumTree} {b : Bag} (K : Core b) : Prop :=
  ∃ f : TriAt T b → Fin K.verts, Function.Injective f ∧ ∀ l, K.projection l.val.labels = cut K.graph {f l}

private theorem initial_frame_exact {n : ℕ} {T : SumTree} (hp : T.proper n) (ht : T.inputPromise)
    {b : Bag} (hb : b ∈ T.bags) (hm : T.marked b) {K : Core b} (hk : K.models) : ∃ F : Frame T T b, F.core = K := by
  obtain ⟨v,G,hG,hc,_,_⟩ := ht b hb hm
  refine ⟨⟨K,hk,⟨v,G,hG,hc⟩,input_cutInterfaces hp ht hb hk,fun l hn ↦
    (hn (List.mem_map_of_mem l.property.1)).elim,?_⟩,rfl⟩
  intro l hl hend ha i hi
  obtain ⟨M,hr,hends⟩ := hp.2.2.1 b hb
  obtain ⟨N,hN,hloop,_⟩ := hk.2.2.2.2.2.1
  obtain rfl := cographic_unique hG hr hN
  have hh := hends l hl hend
  simp only [ProperEnd,ha] at hh
  exact mt (hloop i).mp (hh.2 i hi).1

private theorem initial_frame {n : ℕ} {T : SumTree} (hp : T.proper n) (ht : T.inputPromise)
    {b : Bag} (hb : b ∈ T.bags) (hm : T.marked b) : Nonempty (Frame T T b) :=
  by
    obtain ⟨K,hk⟩ := marked_core ht hb hm
    obtain ⟨F,_⟩ := initial_frame_exact hp ht hb hm hk
    exact ⟨F⟩

private theorem graph_nonloop {G : Graph v e} (hl : Loopless G) {M : Matroid (Fin e)}
    (hg : M.E = univ) (hr : BinaryMatroids.Represents (ratInc G) M) (i : Fin e) : ¬ M.IsLoop i := by
  have ho : M.Indep {i} := (hr _ (by simp [hg])).mpr ((linearIndepOn_singleton_iff ℚ).mpr (by
    intro h
    have he := congrFun h (G.head i)
    simpa [ratInc,Matrix.col,Polyhedra.Digraph.incidence,hl i,Ne.symm (hl i)] using he))
  exact fun h ↦ h.notMem_of_indep ho (mem_singleton i)

private theorem triangle_disjoint {n : ℕ} {T b} (hl : T.labelling n) {l k : TriAt T b} (hne : l ≠ k) :
    Disjoint (b.label ⁻¹' l.val.labels) (b.label ⁻¹' k.val.labels) := by
  apply Set.disjoint_left.mpr
  exact fun _ h₁ h₂ ↦ hne (Subtype.ext (key_owner hl.2.2.1 l.property.1 k.property.1 h₁ h₂))

private def EndWitness (T : SumTree) (b : Bag) : Prop :=
  ∃ M, b.represents M ∧ ∀ l ∈ T.links, l.incident b.id → ProperEnd b M l

private structure FinalDisplay {T : SumTree} (b : Bag) where
  verts : ℕ
  graph : Graph verts b.edges
  sign : Fin b.edges → Bool
  connected : graph.Connected
  simple : SimpleGraphDisplay graph
  small : b.edges ≤ 6 → verts = 4 ∧ b.edges = 6
  stars : ∀ l : TriAt T b, CoherentStar graph (b.label ⁻¹' l.val.labels)
  ends : 7 ≤ b.edges → EndWitness T (redraw b graph sign)
  physical : ∀ i, (∀ l : TriAt T b, b.label i ∉ l.val.labels) → sign i = false
  integer : ∀ y : ℕ → ℤ, b.allows y ↔ (redraw b graph sign).allows y
  binary : ∀ y : ℕ → F₂, b.allows y ↔ (redraw b graph sign).allows y

private theorem final_display_at {n : ℕ} {O T b} (B : Frame O T b) (f : TriAt T b → Fin B.core.verts)
    (hi : Function.Injective f) (hf : ∀ l, B.core.projection l.val.labels = cut B.core.graph {f l})
    (E : Expansion B.core.verts B.core.edges b.edges) (ec : E.cls = B.core.cls)
    (flip : ∀ i, (∀ l : TriAt T b, b.label i ∉ l.val.labels) → E.flip i = B.core.neg i)
    (stars : ∀ l : TriAt T b, CoherentStar (E.graph B.core.graph) (b.label ⁻¹' l.val.labels))
    (hl : T.labelling n) (hb : b ∈ T.bags) (ha : Arity T) : ∃ D : FinalDisplay (T := T) b,
      redraw b D.graph D.sign = redraw b (E.graph B.core.graph) (fun i ↦ E.flip i ^^ B.core.neg i) := by
  obtain ⟨v,G,hG,hcon⟩ := B.graph
  let S (l : TriAt T b) := b.label ⁻¹' l.val.labels
  have hcard (l : TriAt T b) : (S l).ncard = 3 :=
    (label_preimage_size hl hb l.property.1 l.property.2.1).trans l.property.2.2
  have hcut (l : TriAt T b) : (cut B.core.graph {f l}).ncard = 3 := by
    obtain ⟨A,hA,ha⟩ := B.cuts l
    rw [← hf,hA,ha]
  obtain ⟨hc,hs,hsix,hsg,hstar,hrep,hz,h₂⟩ := Core.redraw_fixed hG hcon B.models
    (hl.1 b hb).1 f hi S hcard (fun _ _ hn ↦ triangle_disjoint hl hn) hf hcut E ec flip stars
  refine ⟨⟨_,_,_,hc,hs,hsix,hstar,?_,hsg,hz,h₂⟩,rfl⟩
  intro hsize
  obtain ⟨M,hM,hn,_⟩ := B.models.2.2.2.2.2.1
  obtain ⟨hout,htri⟩ := hrep M hM
  refine ⟨M,hout,fun l hL hend ↦ ?_⟩
  rcases ha l hL with he | he | he
  · simp only [ProperEnd,he,redraw]; omega
  · simp only [ProperEnd,he,redraw]
    refine ⟨by change 3 ≤ b.edges; omega,fun i hi ↦ ⟨mt (hn i).mpr (B.singles l hL hend he i hi),?_⟩⟩
    exact graph_nonloop hs.1 (M := M.dual) hout.1 hout.2 i
  · simp only [ProperEnd,he,redraw]
    exact ⟨hsize,htri ⟨l,hL,hend,he⟩⟩

private structure Site (n : ℕ) (O T : SumTree) (b : Bag) where
  member : b ∈ T.bags
  topology : T.topology
  labels : T.labelling n
  arity : Arity T
  frame : Frame O T b
  shore : Set (Fin frame.core.verts)
  cutSize : (cut frame.core.graph shore).ncard = 3
  two : Bool
  route : Rerouting (T := T) frame.core shore
  index : Fin 3 ≃ cut frame.core.graph shore
  caps : ∀ p ∈ sideList two, CapData n route index p
  charged : ∃ l ∈ chosenLinks (T := T) frame.core shore, IsOld O l
  mode : (two = true ∧ 2 ≤ shore.ncard ∧ 2 ≤ shoreᶜ.ncard) ∨
    (two = false ∧ ∃ u, shore = {u} ∧ ∃ l ∈ chosenLinks (T := T) frame.core shore,
      ∃ k ∈ chosenLinks (T := T) frame.core shore, l.id ≠ k.id)

private theorem Site.shores {n O T b} (S : Site n O T b) :
    S.shore.Nonempty ∧ S.shoreᶜ.Nonempty :=
  ⟨⟨_,shoreEnd_mem (S.index 0).property⟩,⟨_,shoreEnd_other (S.index 0)⟩⟩

private theorem Site.other {n O T b} (S : Site n O T b) (p : Part) : (retained S.shore p)ᶜ.Nonempty := by
  cases p with
  | left | middle => exact S.shores.2
  | right => simpa [retained] using S.shores.1

private theorem Site.one {n O T b} (S : Site n O T b) (h : S.two = false) : S.route.route.left = [] := by
  rcases S.mode with ⟨h₂,_⟩ | ⟨_,u,he,_⟩
  · simp [h] at h₂
  · exact S.route.singleton u he

private noncomputable abbrev Site.drawing {n O T b} (S : Site n O T b) :=
  drawAll S.route S.index S.caps S.labels S.member

private noncomputable abbrev Site.placement {n O T b} (S : Site n O T b) := S.drawing.place S.labels S.member S.arity S.one
private noncomputable abbrev Site.tree {n O T b} (S : Site n O T b) := S.placement.tree

private noncomputable abbrev Site.piece {n O T b} (S : Site n O T b) (p : Part) := S.drawing.bag p
private noncomputable abbrev Site.shift {n O T b} (S : Site n O T b) (l : Link) :=
  moveLink b.id (newBagId T b (S.route.attachPart l)) l

private theorem Site.split {n O T b} (S : Site n O T b) : Split n T S.tree := by
  rcases S with ⟨hb,ht,hl,har,B,A,hcut,two,F,idx,C,hch,hmode⟩
  rcases hmode with ⟨rfl,h₁,h₂⟩ | ⟨rfl,u,rfl,hdup⟩
  · exact build_two_split B.models F idx hcut ⟨hch.choose,hch.choose_spec.1⟩ h₁ h₂ C hb ht hl har
  · exact build_one_split B.models u F idx hcut hdup C hb ht hl har

private theorem Site.ht {n O T b} (S : Site n O T b) : S.tree.topology :=
  S.drawing.treeTopology S.topology S.labels S.member S.arity S.one

private theorem Site.hl {n O T b} (S : Site n O T b) : S.tree.labelling n :=
  S.placement.labelling S.member S.topology S.labels

private theorem Site.bags {n O T b} (S : Site n O T b) (c) :
    c ∈ S.tree.bags ↔ (∃ p ∈ active S.two, S.piece p = c) ∨ c ∈ T.bags ∧ c ≠ b := by
  classical
  change c ∈ (active S.two).map S.drawing.bag ++ T.bags.erase b ↔ _
  rw [List.mem_append,List.mem_map]
  apply or_congr_right
  by_cases h : c = b
  · simp [h,List.Nodup.not_mem_erase (List.Nodup.of_map Bag.id S.topology.2.1)]
  · simp [List.mem_erase_of_ne h,h]

private theorem Site.links {n O T b} (S : Site n O T b) (k) :
    k ∈ S.tree.links ↔ (∃ p ∈ sideList S.two, (makeLayer T n b p).link = k) ∨ ∃ l ∈ T.links, S.shift l = k := by
  change k ∈ addedLayers T n b S.two ++ T.links.map S.shift ↔ _
  rw [List.mem_append,added_mem,List.mem_map]

private theorem Site.new_arity {n O T b} (S : Site n O T b) : Arity S.tree := by
  intro l hl
  rcases (S.links l).mp hl with ⟨p,_,rfl⟩ | ⟨k,hk,rfl⟩
  · exact Or.inr (Or.inr (makeLayer T n b p).arity)
  · exact S.arity k hk

private theorem Rerouting.attach_tri {n T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (hl : T.labelling n) (hb : b ∈ T.bags) (l : TriAt T b) : F.attachPart l.val = F.tag l := by
  cases he : l.val.keys with
  | nil => have := l.property.2.2; simp [he] at this
  | cons k ks =>
    have hkey : k ∈ l.val.keys := he ▸ List.mem_cons_self
    obtain ⟨i,hi⟩ := l.subset_labels hl hb hkey
    let a : Slot K.edges := ⟨b.label i,K.cls i,K.neg i⟩
    have ha : a ∈ slotsOf K := slotsOf_mem.mpr ⟨i,rfl⟩
    rw [attachPart,he,← hi]
    exact (F.keyPart_slot (hl.1 _ hb).1 a ha).trans (F.whole l a (show b.label i ∈ l.val.labels from hi.symm ▸ hkey))

private theorem Site.kept_end {n O T b} (S : Site n O T b) {c} (hc : c ∈ T.bags) (hne : c ≠ b) {l}
    (hl : l ∈ T.links) : (S.shift l).incident c.id ↔ l.incident c.id := by
  have hid : c.id ≠ b.id := fun h ↦ hne (List.inj_on_of_nodup_map S.topology.2.1 hc S.member h)
  apply moveLink_out hid
  intro H he
  exact S.placement.survivor S.topology hc hne S.member (he.symm ▸ S.placement.attach_in l hl H)

private theorem Site.piece_end {n O T b} (S : Site n O T b) {p} (hp : p ∈ active S.two)
    {l} (hl : l ∈ T.links) : (S.shift l).incident (S.piece p).id ↔ l.incident b.id ∧ p = S.route.attachPart l := by
  have hs : (S.piece p).id ∈ S.placement.pieces.map Bag.id := List.mem_map_of_mem (List.mem_map_of_mem hp)
  have he (u) (hu : u ∈ T.bags.map Bag.id) (hn : u ≠ b.id) : (S.piece p).id ≠ u :=
    fun h ↦ hn (h ▸ S.placement.separate _ hs (h.symm ▸ hu))
  rw [moveLink_in (he _ (S.topology.2.2.2.1 l hl).1) (he _ (S.topology.2.2.2.1 l hl).2.1),S.drawing.ids p hp,
    (newBagId_injective T b S.member).eq_iff]

private theorem Site.fresh_end {n O T b} (S : Site n O T b) {p q} (hp : p ∈ active S.two) :
    (makeLayer T n b q).link.incident (S.piece p).id ↔ p = q ∨ p = .middle := by
  rw [S.drawing.ids p hp]
  change newBagId T b p = newBagId T b q ∨ newBagId T b p = newBagId T b .middle ↔ _
  simp only [(newBagId_injective T b S.member).eq_iff]

private theorem Site.kept_fresh {n O T b} (S : Site n O T b) {c} (hc : c ∈ T.bags) (hne : c ≠ b)
    {p} (hp : p ∈ sideList S.two) : ¬ (makeLayer T n b p).link.incident c.id := by
  intro hi
  have ends := S.placement.internal _ (added_mem.mpr ⟨p,hp,rfl⟩)
  exact S.placement.survivor S.topology hc hne S.member
    (hi.elim (fun h ↦ h.symm ▸ ends.1) (fun h ↦ h.symm ▸ ends.2))

private theorem Site.tri_piece {n O T b} (S : Site n O T b) {p} (hp : p ∈ active S.two)
    (k : TriAt S.tree (S.piece p)) :
    (∃ q ∈ sideList S.two, (makeLayer T n b q).link = k.val ∧ (p = q ∨ p = .middle)) ∨
    ∃ l : TriAt T b, S.shift l.val = k.val ∧ S.route.tag l = p := by
  rcases (S.links k.val).mp k.property.1 with ⟨q,hq,he⟩ | ⟨l,hl,he⟩
  · exact Or.inl ⟨q,hq,he,(S.fresh_end hp).mp (he.symm ▸ k.property.2.1)⟩
  · obtain ⟨hi,ha⟩ := (S.piece_end hp hl).mp (he.symm ▸ k.property.2.1)
    let t : TriAt T b := ⟨l,hl,hi,show (S.shift l).keys.length = 3 from he.symm ▸ k.property.2.2⟩
    exact Or.inr ⟨t,he,(S.route.attach_tri S.labels S.member t).symm.trans ha.symm⟩

private def Copies (T U : SumTree) (b : Bag) : Prop :=
  ∀ k ∈ U.links, k.incident b.id → ∃ l ∈ T.links, l.incident b.id ∧ k.id = l.id ∧ k.keys = l.keys

private theorem Copies.tri {T U b} (h : Copies T U b) (k : TriAt U b) :
    ∃ l : TriAt T b, k.val.id = l.val.id ∧ k.val.keys = l.val.keys := by
  obtain ⟨l,hm,hh,hi,hk⟩ := h k.val k.property.1 k.property.2.1
  exact ⟨⟨l,hm,hh,hk ▸ k.property.2.2⟩,hi,hk⟩

private theorem Site.kept_copies {n O T b} (S : Site n O T b) {c} (hc : c ∈ T.bags) (hne : c ≠ b) :
    Copies T S.tree c := by
  intro k hk hi
  rcases (S.links k).mp hk with ⟨p,hp,rfl⟩ | ⟨l,hl,rfl⟩
  · exact (S.kept_fresh hc hne hp hi).elim
  · exact ⟨l,hl,(S.kept_end hc hne hl).mp hi,rfl,rfl⟩

private theorem labels_of_keys {k l : Link} (h : k.keys = l.keys) : k.labels = l.labels := by ext; simp only [Link.labels,mem_setOf_eq,h]

private theorem Frame.copy_exact {O T U b} (B : Frame O T b) (h : Copies T U b) (ht : U.topology) :
    ∃ F : Frame O U b, F.core = B.core := by
  refine ⟨⟨B.core,B.models,B.graph,?_,?_,?_⟩,rfl⟩
  · intro k
    obtain ⟨l,_,he⟩ := h.tri k
    rw [labels_of_keys he]
    exact B.cuts l
  · intro k hf
    obtain ⟨l,hi,he⟩ := h.tri k
    have hfo : ¬ IsOld O l.val := fun ho ↦ hf (show k.val.id ∈ O.links.map Link.id from hi.symm ▸ ho)
    obtain ⟨hs,hu⟩ := B.reserved l hfo
    refine ⟨labels_of_keys he ▸ hs,?_⟩
    intro j hj
    obtain ⟨t,hj',hk⟩ := h.tri j
    rw [labels_of_keys he,labels_of_keys hk] at hj
    have ht' := hu t hj
    exact Subtype.ext (List.inj_on_of_nodup_map ht.2.2.1 j.property.1 k.property.1
      (hj'.trans ((congrArg (fun a : TriAt T b ↦ a.val.id) ht').trans hi.symm)))
  · intro k hk hi ha i hm
    obtain ⟨l,hl,hh,_,he⟩ := h k hk hi
    exact B.singles l hl hh (he ▸ ha) i (labels_of_keys he ▸ hm)

private theorem EndWitness.copy {T U b} (B : EndWitness T b) (h : Copies T U b) : EndWitness U b := by
  obtain ⟨M,hm,H⟩ := B
  refine ⟨M,hm,fun k hk hi ↦ ?_⟩
  obtain ⟨l,hl,hh,_,he⟩ := h k hk hi
  simpa only [ProperEnd,he,labels_of_keys he] using H l hl hh

private theorem Site.no_old {n O T b} (S : Site n O T b)
    (hold : ∀ id ∈ O.links.map Link.id, id ∈ T.links.map Link.id) {p} (hp : p ∈ sideList S.two) :
    ¬ IsOld O (makeLayer T n b p).link := fun h ↦ S.placement.freshIds _
      (List.mem_map_of_mem (added_mem.mpr ⟨p,hp,rfl⟩)) (hold _ h)

private theorem Site.cap_tri {n O T b} (S : Site n O T b) {p} (hp : p ∈ sideList S.two)
    (k : TriAt S.tree (S.caps p hp).bag) :
    (makeLayer T n b p).link = k.val ∨ ∃ l : TriAt T b, S.shift l.val = k.val ∧ S.route.tag l = p := by
  have eq := drawAll_side S.route S.index S.caps S.labels S.member p hp
  let t : TriAt S.tree (S.piece p) := ⟨k.val,k.property.1,by rw [show S.piece p = _ from eq]; exact k.property.2.1,k.property.2.2⟩
  rcases S.tri_piece (List.mem_cons_of_mem _ hp) t with ⟨q,_,he,h | h⟩ | hh
  · exact Or.inl (h.symm ▸ he)
  · exact (side_ne_mid hp h).elim
  · exact Or.inr hh

private theorem CapData.parent_class {n T b} {K : Core b} {A} {F : Rerouting (T := T) K A}
    {idx : Fin 3 ≃ cut K.graph A} {p} (C : CapData n F idx p) (hp : p ≠ .middle)
    (hb : b ∈ T.bags) (hinj : Function.Injective b.label) (hne : (retained A p)ᶜ.Nonempty)
    {i j} (he : b.label i = C.bag.label j) (hc : K.cls i ≠ none) : C.core.cls j ≠ none := by
  have H : Capped K (retained A p) C.core (makeLayer T n b p).link := by
    apply fresh_frames F idx (makeLayer T n b p).key (fun k ↦ (makeLayer_fresh b p k).2 _ hb)
      hinj _ (makeLayer T n b p).labels (decide (p = .left)) (retained A p) (F.route.list p) _ hne C
    cases p <;> simp_all [retained,Routing.list]
  obtain ⟨_,_,_,_,_,_,_,hcls,_⟩ := H
  intro hh
  exact hc ((hcls i j he).symm.trans (hh ▸ rfl))

private theorem Site.cap_frame_exact {n O T b} (S : Site n O T b) {p} (hp : p ∈ sideList S.two) :
    ∃ F : Frame O S.tree (S.caps p hp).bag, F.core = (S.caps p hp).core := by
  let C := S.caps p hp
  let K := S.frame.core
  obtain ⟨w,H,hH,hconn,_,_⟩ := C.display
  have hlift := fun (l : TriAt T b) (ht : S.route.tag l = p) ↦
    C.projection_lift l (side_ne_mid hp) ht S.labels S.member
  have hnew := C.fresh_lift S.member
  have htri (k : TriAt S.tree C.bag) := S.cap_tri hp k
  refine ⟨⟨C.core,C.models,⟨w,H,hH,hconn⟩,?_,?_,?_⟩,rfl⟩
  · intro k
    rcases htri k with he | ⟨l,he,ht⟩
    · have hs := C.fresh_star S.member
      rw [← he]
      exact ⟨_,hs,by rw [← hs,← ncard_image_of_injective _ ((keptEdge (CapEdges K.graph (retained S.shore p))).injective.comp C.edge.injective),hnew,S.cutSize]⟩
    · obtain ⟨B,hB,eq⟩ := S.route.tag_shore l (side_ne_mid hp) ht
      have hs := C.old_cut l (side_ne_mid hp) ht S.labels S.member hB.subset eq
      obtain ⟨Z,hZ,hc⟩ := S.frame.cuts l
      rw [← he]
      exact ⟨_,hs,by rw [← hs,C.old_cut_size l (side_ne_mid hp) ht S.labels S.member,hZ,hc]⟩
  · intro k hf
    rcases htri k with he | ⟨l,he,ht⟩
    · refine ⟨⟨_,he ▸ C.fresh_star S.member⟩,?_⟩
      intro t eq
      rcases htri t with h | ⟨j,hj,htag⟩
      · exact Subtype.ext (h.symm.trans he)
      · rw [← hj,← he] at eq
        exact (C.fresh_distinct j (side_ne_mid hp) htag S.labels S.member eq).elim
    · have hfo (h : IsOld O l.val) : False := hf (he ▸ h)
      obtain ⟨⟨u,hu⟩,huniq⟩ := S.frame.reserved l hfo
      have hs := C.old_star l (side_ne_mid hp) ht S.labels S.member S.frame.models (S.other p) hu
      refine ⟨he ▸ hs,?_⟩
      intro t eq
      rcases htri t with h | ⟨j,hj,htag⟩
      · rw [← he,← h] at eq
        exact (C.fresh_distinct l (side_ne_mid hp) ht S.labels S.member eq.symm).elim
      · have same := congrArg (Set.image (keptEdge (CapEdges K.graph (retained S.shore p)) ∘ C.edge)) eq
        rw [← he,← hj] at same
        change _ '' (C.core.projection j.val.labels) = _ '' (C.core.projection l.val.labels) at same
        rw [hlift j htag,hlift l ht] at same
        exact Subtype.ext (hj.symm.trans ((congrArg (fun k : TriAt T b ↦ S.shift k.val) (huniq j same)).trans he))
  · intro k hk hi ha i hz
    rcases (S.links k).mp hk with ⟨q,_,rfl⟩ | ⟨l,hl,rfl⟩
    · have hh := (makeLayer T n b q).arity
      omega
    · have hid := drawAll_side S.route S.index S.caps S.labels S.member p hp
      have hi' := ((S.piece_end (List.mem_cons_of_mem _ hp) hl).mp (by rw [show S.piece p = _ from hid]; exact hi)).1
      have hs : C.bag.label i ∈ b.labels := (S.labels.2.2.2.2 b S.member _ (S.labels.2.2.2.1 l hl _ hz)).mpr
        ⟨l,hl,hi',hz⟩
      obtain ⟨j,hj⟩ := hs
      exact C.parent_class (side_ne_mid hp) S.member (S.labels.1 _ S.member).1 (S.other p) hj
        (S.frame.singles l hl hi' ha j (hj.symm ▸ hz))

private def Balanced (T : SumTree) : Prop :=
  ∀ l ∈ T.links, l.keys.length = 3 → ∀ b ∈ T.bags, l.incident b.id →
    ∀ c ∈ T.bags, l.incident c.id → SameLine b c l

private theorem balanced_of_proper {n T} (h : SumTree.proper T n) : Balanced T := by
  intro l hl ha b hb h₁ c hc h₂
  have eq (he : b.id = c.id) : SameLine b c l := by
    obtain rfl := List.inj_on_of_nodup_map h.1.2.1 hb hc he
    exact fun _ _ ↦ Iff.rfl
  rcases h₁ with hd | hd <;> rcases h₂ with he | he
  · exact eq (hd.trans he.symm)
  · exact h.2.2.2 l hl ha b hb hd c hc he
  · exact fun x hx ↦ (h.2.2.2 l hl ha c hc he b hb hd x hx).symm
  · exact eq (hd.trans he.symm)

private theorem Site.line_back {n O T b} (S : Site n O T b) {l} (hL : l ∈ T.links) (ha : l.keys.length = 3)
    {c} (hc : c ∈ S.tree.bags) (hi : (S.shift l).incident c.id) :
    ∃ d ∈ T.bags, l.incident d.id ∧ SameLine d c l := by
  rcases (S.bags c).mp hc with ⟨p,hp,rfl⟩ | ⟨hh,hne⟩
  · obtain ⟨he,ht⟩ := (S.piece_end hp hL).mp hi
    let t : TriAt T b := ⟨l,hL,he,ha⟩
    have tag : S.route.tag t = p := (S.route.attach_tri S.labels S.member t).symm.trans ht.symm
    refine ⟨b,S.member,he,?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [show S.piece .middle = _ from drawAll_middle S.route S.index S.caps S.labels S.member]
      exact rawMid_old_line S.route S.index S.two t tag S.labels S.member S.frame.models S.cutSize
    · rw [show S.piece p = _ from drawAll_side S.route S.index S.caps S.labels S.member p hp]
      exact (S.caps p hp).old_line t (side_ne_mid hp) tag S.labels S.member S.frame.models S.cutSize (S.other p)
  · exact ⟨c,hh,(S.kept_end hh hne hL).mp hi,fun _ _ ↦ Iff.rfl⟩

private theorem Site.line_fresh {n O T b} (S : Site n O T b) {q} (hq : q ∈ sideList S.two) {c}
    (hc : c ∈ S.tree.bags) (hi : (makeLayer T n b q).link.incident c.id) :
    SameLine c (rawMid n S.two S.route S.index) (makeLayer T n b q).link := by
  rcases (S.bags c).mp hc with ⟨p,hp,rfl⟩ | ⟨hh,hne⟩
  · rcases (S.fresh_end hp).mp hi with rfl | rfl
    · rw [show S.piece p = _ from drawAll_side S.route S.index S.caps S.labels S.member p hq]
      exact (S.caps p hq).fresh_line hq S.member S.frame.models S.cutSize
    · rw [show S.piece .middle = _ from drawAll_middle S.route S.index S.caps S.labels S.member]
      exact fun _ _ ↦ Iff.rfl
  · exact (S.kept_fresh hh hne hq hi).elim

private theorem Site.balanced {n O T b} (S : Site n O T b) (h : Balanced T) : Balanced S.tree := by
  intro k hk ha c hc h₁ d hd h₂ x hx
  rcases (S.links k).mp hk with ⟨p,hp,rfl⟩ | ⟨l,hl,rfl⟩
  · exact (S.line_fresh hp hc h₁ x hx).trans (S.line_fresh hp hd h₂ x hx).symm
  · obtain ⟨a,ham,hₐ,hac⟩ := S.line_back hl ha hc h₁
    obtain ⟨b',hbm,hb',hbd⟩ := S.line_back hl ha hd h₂
    exact (hac x hx).symm.trans ((h l hl ha a ham hₐ b' hbm hb' x hx).trans (hbd x hx))

private theorem Copies.balanced_redraw {T U : SumTree} {b c : Bag} (h : Balanced T) (hb : b ∈ T.bags)
    (hid : c.id = b.id) (hlink : U.links = T.links)
    (hbag : ∀ d, d ∈ U.bags ↔ d = c ∨ d ∈ T.bags ∧ d ≠ b)
    (hZ : ∀ x : ℕ → ℤ, b.allows x ↔ c.allows x) : Balanced U := by
  intro l hl ha d hd hi f hf hj x hx
  have back (a : Bag) (hh : a ∈ U.bags) (he : l.incident a.id) :
      ∃ k ∈ T.bags, l.incident k.id ∧ (k.allows x ↔ a.allows x) := by
    rcases (hbag a).mp hh with rfl | ⟨hh,_⟩
    · exact ⟨b,hb,hid ▸ he,hZ x⟩
    · exact ⟨a,hh,he,Iff.rfl⟩
  obtain ⟨a,ham,he,h₁⟩ := back d hd hi
  obtain ⟨k,hkm,hk,h₂⟩ := back f hf hj
  exact h₁.symm.trans ((h l (hlink ▸ hl) ha a ham he k hkm hk x hx).trans h₂)

/-! ### Graphic properness through triangle-to-spokes exchanges -/

private def Spans (G : Graph v e) (S : Set (Fin e)) : Prop := ∀ u w, G.joined S u w

private theorem Spans.mono {G : Graph v e} {S D : Set (Fin e)} (h : Spans G S) (hd : S ⊆ D) : Spans G D := by
  intro u w
  exact joined_hom (G := G) (H := G) id (fun i hi ↦ .rel _ _ ⟨i,hd hi,rfl,rfl⟩) (h u w)

private theorem triangle_spans {G : Graph 3 e} {S : Set (Fin e)} (h : DirectedTriangle G S) : Spans G S := by
  obtain ⟨u,a,he,ht,hh⟩ := triangle_arcs h
  have step (j : Fin 3) : G.joined S (u j) (u (j+1)) := .rel _ _ ⟨a j,he ▸ mem_range_self _,ht j,hh j⟩
  have from0 (j : Fin 3) : G.joined S (u 0) (u j) := by
    fin_cases j
    · exact .refl _
    · exact step 0
    · exact .trans _ _ _ (step 0) (step 1)
  intro x y
  obtain ⟨j,rfl⟩ := (Finite.surjective_of_injective u.injective) x
  obtain ⟨k,rfl⟩ := (Finite.surjective_of_injective u.injective) y
  exact .trans _ _ _ (.symm _ _ (from0 j)) (from0 k)

private def StrongMiddle (T : SumTree) (b : Bag) : Prop :=
  ∃ (v : ℕ) (G : Graph v b.edges), b.rep = .graphic v G ∧ 7 ≤ b.edges ∧ Loopless G ∧ G.Connected ∧
    (∀ i, Spans G {i}ᶜ) ∧ ∀ l : TriAt T b, DirectedTriangle G (b.label ⁻¹' l.val.labels) ∧
      Spans G (b.label ⁻¹' l.val.labels)ᶜ

private theorem StrongMiddle.ends {T b} (B : StrongMiddle T b) (har : Arity T) : EndWitness T b := by
  obtain ⟨v,G,hG,hsize,hl,hc,hs,ht⟩ := B
  obtain ⟨M,⟨hg,hr⟩,_⟩ := BinaryMatroids.exists_column_matroid (ratInc G) univ
  have hm : b.represents M := ⟨hg,by simpa only [hG] using hr⟩
  let u := G.tail ⟨0,by omega⟩
  have hd : BinaryMatroids.Represents (ratInc G) M.dual.dual := M.dual_dual.symm ▸ hr
  have hind (S) : M.dual.Indep S ↔ Spans G Sᶜ := cographic_indep (M := M.dual) u hc hg hd S
  refine ⟨M,hm,fun l hh hi ↦ ?_⟩
  rcases har l hh with he | he | he
  · simp only [ProperEnd,he]; omega
  · simp only [ProperEnd,he]
    exact ⟨by omega,fun i _ ↦ ⟨graph_nonloop hl hg hr i,fun h ↦ h.notMem_of_indep ((hind _).mpr (hs i)) (mem_singleton i)⟩⟩
  · simp only [ProperEnd,he]
    obtain ⟨hT,hS⟩ := ht ⟨l,hh,hi,he⟩
    exact ⟨hsize,directed_circuit hg hr hT,fun D hD hbad ↦ hbad.not_indep (((hind _).mpr hS).subset hD)⟩

private theorem StrongMiddle.copy {T U b} (B : StrongMiddle T b) (h : Copies T U b) : StrongMiddle U b := by
  obtain ⟨v,G,hr,hs,hl,hc,hn,ht⟩ := B
  refine ⟨v,G,hr,hs,hl,hc,hn,fun k ↦ ?_⟩
  obtain ⟨l,_,he⟩ := h.tri k
  rw [labels_of_keys he]
  exact ht l

private theorem three_layers {n T b} (hl : SumTree.labelling T n) {G : Graph 3 b.edges}
    (hr : b.rep = .graphic 3 G) (hloop : Loopless G) (h : ∀ l : TriAt T b, DirectedTriangle G (b.label ⁻¹' l.val.labels))
    (l k t : TriAt T b) (h₁ : l ≠ k) (h₂ : l ≠ t) (h₃ : k ≠ t) : StrongMiddle T b := by
  let Q (a : TriAt T b) := b.label ⁻¹' a.val.labels
  have hj (a : TriAt T b) : Spans G (Q a) := triangle_spans (h a)
  have hc : (Q l ∪ Q k ∪ Q t).ncard = 9 := by
    rw [ncard_union_eq ((triangle_disjoint hl h₂).union_left (triangle_disjoint hl h₃)),
      ncard_union_eq (triangle_disjoint hl h₁),(h l).1,(h k).1,(h t).1]
  have hcard := (Q l ∪ Q k ∪ Q t).ncard_le_card
  rw [Nat.card_fin,hc] at hcard
  refine ⟨3,G,hr,by omega,hloop,(hj l).mono (subset_univ _),?_,fun a ↦ ⟨h a,?_⟩⟩
  · intro i
    by_cases hi : i ∈ Q l
    · exact (hj k).mono (fun j hj he ↦ Set.disjoint_left.mp (triangle_disjoint hl h₁) hi ((show j = i from he) ▸ hj))
    · exact (hj l).mono (fun j hj he ↦ hi ((show j = i from he) ▸ hj))
  · by_cases he : a = l
    · subst a
      exact (hj k).mono (fun _ hk hl' ↦ Set.disjoint_left.mp (triangle_disjoint hl h₁) hl' hk)
    · exact (hj l).mono (fun _ hk hl' ↦ Set.disjoint_left.mp (triangle_disjoint hl he) hl' hk)

private theorem Site.mid_eq {n O T b} (S : Site n O T b) : S.piece .middle = rawMid n S.two S.route S.index :=
  drawAll_middle S.route S.index S.caps S.labels S.member

private noncomputable def Site.nLayer {n O T b} (S : Site n O T b) (q : Part) (hq : q ∈ sideList S.two) :
    TriAt S.tree (S.piece .middle) :=
  ⟨(makeLayer T n b q).link,(S.links _).mpr (.inl ⟨q,hq,rfl⟩),
    (S.fresh_end List.mem_cons_self).mpr (Or.inr rfl),(makeLayer T n b q).arity⟩

private noncomputable def Site.oLayer {n O T b} (S : Site n O T b) (l : Link)
    (hs : l ∈ chosenLinks (T := T) S.frame.core S.shore) : TriAt S.tree (S.piece .middle) := by
  let t : TriAt T b := ⟨l,hs.1,hs.2.1,hs.2.2.1⟩
  have he := (S.route.middle_iff t).mpr hs.2.2.2
  exact ⟨S.shift l,(S.links _).mpr (.inr ⟨l,hs.1,rfl⟩),(S.piece_end List.mem_cons_self hs.1).mpr
    ⟨hs.2.1,he.symm.trans (S.route.attach_tri S.labels S.member t).symm⟩,hs.2.2.1⟩

private theorem Site.layer_sep {n O T b} (S : Site n O T b) {l p} (hl : l ∈ chosenLinks (T := T) S.frame.core S.shore)
    (hp : p ∈ sideList S.two) : S.oLayer l hl ≠ S.nLayer p hp := by
  intro he
  have hid := congrArg (fun t : TriAt S.tree (S.piece .middle) ↦ t.val.id) he
  change l.id = (makeLayer T n b p).link.id at hid
  exact S.placement.freshIds _ (List.mem_map_of_mem (added_mem.mpr ⟨p,hp,rfl⟩))
    (hid ▸ List.mem_map_of_mem (f := Link.id) hl.1)

private theorem Site.layer_count {n O T b} (S : Site n O T b) :
    ∃ l k t : TriAt S.tree (S.piece .middle), l ≠ k ∧ l ≠ t ∧ k ≠ t := by
  rcases S.mode with ⟨h,_,_⟩ | ⟨h,_,_,l,hl,k,hk,hne⟩
  · obtain ⟨l,hl,_⟩ := S.charged
    have h₁ : Part.left ∈ sideList S.two := by simp [h,sideList]
    have h₂ : Part.right ∈ sideList S.two := by simp [h,sideList]
    refine ⟨_,_,_,S.layer_sep hl h₁,S.layer_sep hl h₂,fun he ↦ ?_⟩
    have hh := congrArg (fun t : TriAt S.tree (S.piece .middle) ↦ t.val.id) he
    change nextLink T + 0 = nextLink T + 1 at hh
    omega
  · have h₂ : Part.right ∈ sideList S.two := by simp [h,sideList]
    exact ⟨_,_,_,fun he ↦ hne (congrArg (fun t : TriAt S.tree (S.piece .middle) ↦ t.val.id) he),
      S.layer_sep hl h₂,S.layer_sep hk h₂⟩

private theorem Site.strong_middle {n O T b} (S : Site n O T b) : StrongMiddle S.tree (S.piece .middle) := by
  let xs := bundleRec S.route.route.middle S.index (sideLayers T n b S.two)
  let G := bundleGraph (fun i : Fin xs.length ↦ xs[i].lane)
  have ht (k : TriAt S.tree (S.piece .middle)) : DirectedTriangle G ((rawMid n S.two S.route S.index).label ⁻¹' k.val.labels) := by
    have hnodup := rawMiddleNodup (n := n) S.two S.route S.index S.member (S.labels.1 _ S.member).1
    rcases S.tri_piece List.mem_cons_self k with ⟨q,hq,he,_⟩ | ⟨l,he,htag⟩
    · rw [← he]
      apply bundle_layer b.id xs _ (bundle_injective _ _ hnodup) (makeLayer T n b q).arity
      intro j
      let a : BundleSlot := ⟨(makeLayer T n b q).key j,j,true⟩
      have hmem : a ∈ bundleFresh (makeLayer T n b q).key := List.mem_ofFn.mpr ⟨j,rfl⟩
      exact ⟨a,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hq,hmem⟩),
        (makeLayer T n b q).labels.symm ▸ mem_range_self j,rfl⟩
    · rw [← he]
      apply bundle_layer b.id xs _ (bundle_injective _ _ hnodup) l.property.2.2
      intro j
      have hproj := (S.route.middle_iff l).mp htag
      obtain ⟨i,hkey,hcls⟩ := hproj.symm.subset (S.index j).property
      let a : Slot S.frame.core.edges := ⟨b.label i,S.frame.core.cls i,S.frame.core.neg i⟩
      have ha : a ∈ S.route.route.middle := (S.route.mid_mem a).mpr ⟨slotsOf_mem.mpr ⟨i,rfl⟩,
        (S.route.whole l a hkey).trans htag⟩
      refine ⟨bundleOld S.frame.core.graph S.shore S.index a,List.mem_append_left _ (List.mem_map_of_mem ha),?_,?_⟩
      · exact bundleOld_key S.index a ▸ hkey
      · rw [bundleOld_with S.index a (S.index j) hcls,S.index.symm_apply_apply]
  obtain ⟨l,k,t,h₁,h₂,h₃⟩ := S.layer_count
  -- Reindex just the bag-dependent interface subtype along the displayed identity.
  generalize he : S.piece .middle = m at l k t h₁ h₂ h₃ ht ⊢
  obtain rfl : m = rawMid n S.two S.route S.index := he.symm.trans S.mid_eq
  apply three_layers S.hl (G := G) rfl _ ht l k t h₁ h₂ h₃
  intro i
  exact fun hh ↦ (show (1:Fin 3) ≠ 0 by decide) (by simpa [G,bundleGraph,eq_comm] using hh.symm)

private def endId (l : Link) (side : Bool) : ℕ := if side then l.right else l.left

private theorem endId_mem {T : SumTree} (ht : T.topology) (l : Link) (hl : l ∈ T.links) (s : Bool) :
    endId l s ∈ T.bags.map Bag.id := by cases s; exact (ht.2.2.2.1 l hl).1; exact (ht.2.2.2.1 l hl).2.1

private theorem move_endId (old dest : ℕ) (l : Link) (s : Bool) :
    endId (moveLink old dest l) s = moveEnd old dest (endId l s) := by cases s <;> rfl

private def pending (O T : SumTree) : Set (ℕ × Bool) := {z | ∃ l ∈ T.links, l.id = z.1 ∧
  IsOld O l ∧ l.keys.length = 3 ∧ ∃ c ∈ T.bags, c.isCographic ∧ c.id = endId l z.2}

private def incidenceKeys (T : SumTree) := (T.bags.filter Bag.isCographic).flatMap fun b ↦
  (T.links.filter (fun l ↦ l.keys.length == 3 && (b.id == l.left || b.id == l.right))).map
    (fun l ↦ (l.id,decide (b.id = l.right)))

private theorem incidenceKeys_length (T : SumTree) : (incidenceKeys T).length = T.triangleIncidences := by
  simp [incidenceKeys,SumTree.triangleIncidences,List.length_flatMap,List.countP_eq_length_filter,Function.comp_def]

private theorem pending_bound (O T : SumTree) (ht : T.topology) :
    pending O T ⊆ (incidenceKeys T).toFinset ∧ (pending O T).ncard ≤ T.triangleIncidences := by
  classical
  have incl : pending O T ⊆ (incidenceKeys T).toFinset := by
    rintro ⟨z,s⟩ ⟨l,hl,hid,_,ha,c,hc,hco,he⟩
    have hne : l.left ≠ l.right := fun hh ↦ (ht.2.2.2.1 l hl).2.2 (hh ▸ joined_self _ _)
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    refine ⟨c,List.mem_filter.mpr ⟨hc,hco⟩,List.mem_map.mpr ⟨l,?_,?_⟩⟩
    · apply List.mem_filter.mpr
      refine ⟨hl,?_⟩
      cases s <;> simp_all [endId]
    · cases s <;> simp_all [endId]
  refine ⟨incl,(Set.ncard_le_ncard incl (Finset.finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset,← incidenceKeys_length]
  exact List.toFinset_card_le _

private theorem Site.cographic_end {n O T b} (S : Site n O T b) {l} (hl : l ∈ T.links) (s : Bool)
    {c} (hc : c ∈ S.tree.bags) (hco : c.isCographic) (he : c.id = endId (S.shift l) s) :
    ∃ d ∈ T.bags, d.isCographic ∧ d.id = endId l s := by
  rw [move_endId] at he
  by_cases hh : endId l s = b.id
  · exact ⟨b,S.member,S.frame.models.1,hh.symm⟩
  · have eq : c.id = endId l s := he.trans (if_neg hh)
    rcases (S.bags c).mp hc with ⟨p,hp,rfl⟩ | ⟨hk,_⟩
    · exact (hh (eq ▸ S.placement.separate _ (List.mem_map_of_mem (List.mem_map_of_mem hp)) (eq.symm ▸ endId_mem S.topology l hl s))).elim
    · exact ⟨c,hk,hco,eq⟩

private theorem Site.decreases {n O T b} (S : Site n O T b)
    (hold : ∀ id ∈ O.links.map Link.id, id ∈ T.links.map Link.id) :
    (pending O S.tree).ncard < (pending O T).ncard := by
  apply ncard_lt_ncard _ (Set.Finite.subset (Finset.finite_toSet _) (pending_bound O T S.topology).1)
  apply ssubset_of_subset_of_ne
  · rintro z ⟨k,hk,he,ho,ha,c,hc,hco,hend⟩
    rcases (S.links k).mp hk with ⟨p,hp,rfl⟩ | ⟨l,hl,rfl⟩
    · exact (S.no_old hold hp ho).elim
    · exact ⟨l,hl,he,ho,ha,S.cographic_end hl z.2 hc hco hend⟩
  · intro eq
    obtain ⟨l,hsel,ho⟩ := S.charged
    let t : TriAt T b := ⟨l,hsel.1,hsel.2.1,hsel.2.2.1⟩
    have htag : S.route.attachPart l = .middle := (S.route.attach_tri S.labels S.member t).trans
      ((S.route.middle_iff t).mpr hsel.2.2.2)
    obtain ⟨s,hs⟩ : ∃ s : Bool, b.id = endId l s := by
      rcases hsel.2.1 with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    have hx : (l.id,s) ∈ pending O T := ⟨l,hsel.1,rfl,ho,hsel.2.2.1,b,S.member,S.frame.models.1,hs⟩
    obtain ⟨k,hk,he,ho',_,c,hc,hco,hend⟩ := eq.symm.subset hx
    rcases (S.links k).mp hk with ⟨p,hp,rfl⟩ | ⟨j,hj,rfl⟩
    · exact S.no_old hold hp ho'
    · have hij := List.inj_on_of_nodup_map S.topology.2.2.1 hj hsel.1 he
      subst j
      have mid : S.piece .middle ∈ S.tree.bags := (S.bags _).mpr (.inl ⟨_,List.mem_cons_self,rfl⟩)
      have hid : c.id = (S.piece .middle).id := by
        rw [S.drawing.ids _ List.mem_cons_self]
        change c.id = endId (S.shift l) s at hend
        simpa only [move_endId,moveEnd,← hs,ite_true,htag] using hend
      have hcm := List.inj_on_of_nodup_map S.ht.2.1 hc mid hid
      rw [hcm,S.mid_eq] at hco
      contradiction

private def Immobile (O T : SumTree) (c : Bag) : Prop :=
  c ∈ O.bags ∧ ¬ O.marked c ∧ EndWitness T c ∧ ¬ T.marked c

private structure ActiveBag (O T : SumTree) (c : Bag) where
  frame : Frame O T c
  marked : T.marked c
  small : c.edges ≤ 6 → ∃ l : TriAt T c, ¬ IsOld O l.val

private def BagState (O T : SumTree) (c : Bag) : Prop :=
  Immobile O T c ∨ StrongMiddle T c ∨ Nonempty (ActiveBag O T c)

private def HubId (O : SumTree) (i : ℕ) : Prop := ∀ c ∈ O.bags, ¬ O.marked c → c.id ≠ i

private structure Common (n : ℕ) (O T : SumTree) : Prop where
  topology : T.topology
  labelling : T.labelling n
  arity : Arity T
  lines : Balanced T
  oldIds : ∀ id ∈ O.links.map Link.id, id ∈ T.links.map Link.id
  fixed : ∀ c ∈ O.bags, ¬ O.marked c → c ∈ T.bags ∧ ¬ T.marked c
  hubs : ∀ l ∈ T.links, ¬ IsOld O l → ∃ c ∈ T.bags, l.incident c.id ∧ StrongMiddle T c ∧ HubId O c.id

private structure Splitting (n : ℕ) (O T : SumTree) : Prop extends Common n O T where
  bags : ∀ c ∈ T.bags, BagState O T c

private theorem initial_splitting {n : ℕ} {T : SumTree} (hp : T.proper n) (hm : T.inputPromise) : Splitting n T T := by
  refine ⟨⟨hp.1,hp.2.1,arity_of_proper hp,balanced_of_proper hp,fun _ ↦ id,fun _ hc hn ↦ ⟨hc,hn⟩,
    fun l hl hn ↦ (hn (List.mem_map_of_mem hl)).elim⟩,?_⟩
  intro c hc
  by_cases h : T.marked c
  · obtain ⟨B⟩ := initial_frame hp hm hc h
    refine Or.inr (Or.inr ⟨⟨B,h,fun hsmall ↦ ?_⟩⟩)
    obtain ⟨_,l,hl,hinc,ha⟩ := h
    obtain ⟨M,_,he⟩ := hp.2.2.1 c hc
    have hh := he l hl hinc
    simp only [ProperEnd,ha] at hh
    omega
  · exact Or.inl ⟨hc,h,hp.2.2.1 c hc,h⟩

private theorem Copies.unmarked {T U c} (h : Copies T U c) (hu : ¬ T.marked c) : ¬ U.marked c := by
  rintro ⟨hco,l,hl,hi,ha⟩
  obtain ⟨k,hk,hi',_,he⟩ := h l hl hi
  exact hu ⟨hco,k,hk,hi',he ▸ ha⟩

private theorem Immobile.copy {O T U c} (B : Immobile O T c) (h : Copies T U c) : Immobile O U c :=
  ⟨B.1,B.2.1,B.2.2.1.copy h,h.unmarked B.2.2.2⟩

private theorem Site.marked {n O T b} (S : Site n O T b) : T.marked b := by
  obtain ⟨l,hm,_⟩ := S.charged
  exact ⟨S.frame.models.1,l,hm.1,hm.2.1,hm.2.2.1⟩

private theorem Site.keep_bag {n O T b} (S : Site n O T b) {c} (hc : c ∈ T.bags) (hne : c ≠ b) : c ∈ S.tree.bags :=
  (S.bags c).mpr (Or.inr ⟨hc,hne⟩)

private theorem Site.has_piece {n O T b} (S : Site n O T b) {p} (hp : p ∈ active S.two) :
    S.piece p ∈ S.tree.bags := (S.bags _).mpr (.inl ⟨p,hp,rfl⟩)

private theorem StrongMiddle.graphic {T c} (h : StrongMiddle T c) : c.isCographic = false := by
  obtain ⟨v,G,hG,_⟩ := h
  simp [Bag.isCographic,hG]

private theorem Site.common {n O T b} (S : Site n O T b) (B : Common n O T) : Common n O S.tree := by
  refine ⟨S.ht,S.hl,S.new_arity,S.balanced B.lines,?_,?_,?_⟩
  · intro i hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (B.oldIds i hi)
    exact List.mem_map.mpr ⟨S.shift l,(S.links _).mpr (.inr ⟨l,hl,rfl⟩),rfl⟩
  · intro c hc hn
    obtain ⟨hh,hu⟩ := B.fixed c hc hn
    have hne : c ≠ b := fun h ↦ hu (h.symm ▸ S.marked)
    exact ⟨S.keep_bag hh hne,(S.kept_copies hh hne).unmarked hu⟩
  · intro k hk hf
    rcases (S.links k).mp hk with ⟨p,hp,rfl⟩ | ⟨l,hl,rfl⟩
    · refine ⟨_,S.has_piece List.mem_cons_self,(S.fresh_end List.mem_cons_self).mpr (Or.inr rfl),S.strong_middle,?_⟩
      intro c hc hn he
      have hold := B.fixed c hc hn
      have h : c.id = b.id := he.trans (S.drawing.ids .middle List.mem_cons_self)
      exact hold.2 ((List.inj_on_of_nodup_map S.topology.2.1 hold.1 S.member h).symm ▸ S.marked)
    · obtain ⟨c,hc,hi,hmid,hid⟩ := B.hubs l hl hf
      have hne : c ≠ b := by rintro rfl; exact Bool.noConfusion (hmid.graphic.symm.trans S.frame.models.1)
      exact ⟨c,S.keep_bag hc hne,(S.kept_end hc hne hl).mpr hi,hmid.copy (S.kept_copies hc hne),hid⟩

private abbrev AnySeen := fun (_ : ℕ) (_ : SumTree) ↦ True

private def FinalCog (O T : SumTree) (b : Bag) : Prop :=
  ∃ (v : ℕ) (G : Graph v b.edges), b.rep = .cographic v G ∧ G.Connected ∧ SimpleGraphDisplay G ∧
    (∀ l : TriAt T b, CoherentStar G (b.label ⁻¹' l.val.labels)) ∧ (7 ≤ b.edges → EndWitness T b) ∧
    (b.edges ≤ 6 → v = 4 ∧ b.edges = 6 ∧ ∃ l : TriAt T b, ¬ IsOld O l.val)

private theorem same_copies {T U : SumTree} (he : T.links = U.links) (b : Bag) : Copies T U b :=
  fun k hk hi ↦ ⟨k,he.symm ▸ hk,hi,rfl,rfl⟩

private theorem FinalCog.copy {O T U b} (B : FinalCog O T b) (h : Copies T U b) (rev : Copies U T b) :
    FinalCog O U b := by
  obtain ⟨v,G,hr,hc,hs,hstar,hend,ht⟩ := B
  refine ⟨v,G,hr,hc,hs,fun k ↦ ?_,fun he ↦ (hend he).copy h,fun he ↦ ?_⟩
  · obtain ⟨l,_,hl⟩ := h.tri k
    exact (labels_of_keys hl).symm ▸ hstar l
  · obtain ⟨hv,he,⟨l,hf⟩⟩ := ht he
    obtain ⟨k,hi,_⟩ := rev.tri l
    exact ⟨hv,he,k,fun hn ↦ hf (show l.val.id ∈ O.links.map Link.id from hi.symm ▸ hn)⟩

private theorem Common.redraw {n O T U} (B : Common n O T) {b c : Bag} (hb : b ∈ T.bags) (hm : T.marked b)
    (hid : c.id = b.id) (hz : ∀ x : ℕ → ℤ, b.allows x ↔ c.allows x)
    (hp : Patch n T U [b] [c] [] []) (he : U.links = T.links)
    (bags : ∀ k, k ∈ U.bags ↔ k = c ∨ k ∈ T.bags ∧ k ≠ b) : Common n O U := by
  refine ⟨hp.1,hp.2.1,by simpa only [Arity,he] using B.arity,
    Copies.balanced_redraw B.lines hb hid he bags hz,by simpa only [he] using B.oldIds,?_,?_⟩
  · intro d hd hu
    obtain ⟨hh,hn⟩ := B.fixed d hd hu
    have hne : d ≠ b := fun h ↦ hn (h.symm ▸ hm)
    exact ⟨(bags d).mpr (.inr ⟨hh,hne⟩),(same_copies he.symm d).unmarked hn⟩
  · intro l hl hf
    obtain ⟨d,hd,hi,hD,hid⟩ := B.hubs l (he ▸ hl) hf
    have hne : d ≠ b := by rintro rfl; exact Bool.noConfusion (hD.graphic.symm.trans hm.1)
    exact ⟨d,(bags d).mpr (.inr ⟨hd,hne⟩),hi,hD.copy (same_copies he.symm d),hid⟩

private theorem normalized_display_at {n O T} (B : Common n O T) {b : Bag} (hb : b ∈ T.bags)
    (F : ActiveBag O T b) (D : FinalDisplay (T := T) b) :
    let c := redraw b D.graph D.sign
    let U := redrawTree T b c
    Redisplay n T U ∧ Common n O U ∧ FinalCog O U c ∧
      ∀ d, d ∈ U.bags ↔ d = c ∨ d ∈ T.bags ∧ d ≠ b := by
  let c := redraw b D.graph D.sign
  have phys (i) (hi : c.label i < n) : c.neg i = false := D.physical i
    (fun l hm ↦ hi.not_ge (B.labelling.2.2.2.1 l.val l.property.1 _ hm))
  let U := redrawTree T b c
  obtain ⟨hp,he,hh⟩ := patch_redraw_at hb B.topology B.labelling (c := c) rfl rfl ⟨(B.labelling.1 b hb).1,phys⟩
    D.integer D.binary
  have common := B.redraw (c := c) hb F.marked rfl D.integer hp he hh
  refine ⟨⟨b,c,F.marked,rfl,hp⟩,common,⟨D.verts,D.graph,rfl,D.connected,D.simple,?_,?_,?_⟩,hh⟩
  · intro t
    let l : TriAt T b := ⟨t.val,t.property.1,t.property.2.1,t.property.2.2⟩
    exact D.stars l
  · intro hn
    exact (D.ends hn).copy (same_copies he.symm c)
  · intro hn
    obtain ⟨hv,hs⟩ := D.small hn
    obtain ⟨l,hf⟩ := F.small hn
    exact ⟨hv,hs,⟨l.val,l.property.1,l.property.2.1,l.property.2.2⟩,hf⟩

private theorem spoke_spans {G : Graph v e} {u : Fin 3 ↪ Fin v} {a : Fin 3 ↪ Fin e}
    (ht : ∀ j, G.tail (a j) = u j) (hh : ∀ j, G.head (a j) = u (j+1)) (flip : Fin 3 → Bool)
    {S P : Set (Fin e)} (hold : Spans G S) (ho : ∀ i ∈ S, i ∉ range a → i ∈ P)
    (hr : ∀ j, a j ∈ S → a j ∈ P ∧ a (j+1) ∈ P) (hcenter : ∃ j, a j ∈ P) :
    Spans (spokeGraph G u a flip) P := by
  let H := spokeGraph G u a flip
  have edge (i) (hi : i ∈ P) : H.joined P (H.tail i) (H.head i) := .rel _ _ ⟨i,hi,rfl,rfl⟩
  have leg (j) (hj : a j ∈ P) : H.joined P (Fin.last v) (u j).castSucc := by
    rcases spoke_on (G := G) (u := u) (a := a) (flip := flip) j with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · exact ht ▸ hh ▸ edge _ hj
    · exact ht ▸ hh ▸ .symm _ _ (edge _ hj)
  have runs (i) (hi : i ∈ S) : H.joined P (G.tail i).castSucc (G.head i).castSucc := by
    by_cases ha : i ∈ range a
    · obtain ⟨j,rfl⟩ := ha
      rw [ht,hh]
      exact .trans _ _ _ (.symm _ _ (leg j (hr j hi).1)) (leg _ (hr j hi).2)
    · obtain ⟨hta,hhe⟩ := spoke_off (G := G) (u := u) (a := a) (flip := flip) ha
      exact hta ▸ hhe ▸ edge i (ho i hi ha)
  obtain ⟨t,hm⟩ := hcenter
  have all (w : Fin (v+1)) : H.joined P (Fin.last v) w := by
    induction w using Fin.lastCases with
    | last => exact .refl _
    | cast w => exact .trans _ _ _ (leg t hm) (joined_hom Fin.castSucc runs (hold (u t) w))
  exact fun x y ↦ .trans _ _ _ (.symm _ _ (all x)) (all y)

private theorem spoke_resilience {G : Graph v e} {u : Fin 3 ↪ Fin v} {a : Fin 3 ↪ Fin e}
    (ht : ∀ j, G.tail (a j) = u j) (hh : ∀ j, G.head (a j) = u (j+1)) (flip : Fin 3 → Bool)
    (hs : Spans G (range a)ᶜ) (hd : ∀ i, Spans G {i}ᶜ) :
    (spokeGraph G u a flip).Connected ∧ ∀ i, Spans (spokeGraph G u a flip) {i}ᶜ := by
  constructor
  · exact spoke_spans ht hh flip hs (fun _ _ _ ↦ mem_univ _)
      (fun j h ↦ (h (mem_range_self j)).elim) ⟨0,mem_univ _⟩
  · intro i
    by_cases hi : i ∈ range a
    · obtain ⟨j,rfl⟩ := hi
      refine spoke_spans ht hh flip hs (fun k hk _ (he : k = a j) ↦ hk (he.symm ▸ mem_range_self j))
        (fun j h ↦ (h (mem_range_self j)).elim) ⟨j+1,?_⟩
      exact a.injective.ne (by fin_cases j <;> decide)
    · have he (j) : a j ≠ i := fun h ↦ hi ⟨j,h⟩
      exact spoke_spans ht hh flip (hd i) (fun _ h _ ↦ h) (fun j _ ↦ ⟨he j,he (j+1)⟩) ⟨0,he 0⟩

private theorem spoke_preserves_triangle {G : Graph v e} {u : Fin 3 ↪ Fin v} {a : Fin 3 ↪ Fin e}
    (ht : ∀ j, G.tail (a j) = u j) (hh : ∀ j, G.head (a j) = u (j+1)) (flip : Fin 3 → Bool)
    {S : Set (Fin e)} (hd : Disjoint S (range a)) (htri : DirectedTriangle G S) (hs : Spans G Sᶜ) :
    DirectedTriangle (spokeGraph G u a flip) S ∧ Spans (spokeGraph G u a flip) Sᶜ := by
  obtain ⟨hn,t,hm⟩ := htri
  let f : Fin v ↪ Fin (v+1) := ⟨Fin.castSucc, Fin.castSucc_injective v⟩
  have avoid (j) : a j ∉ S := fun h ↦ Set.disjoint_left.mp hd h (mem_range_self j)
  refine ⟨⟨hn,t.trans f,fun j ↦ ?_⟩,spoke_spans ht hh flip hs (fun _ h _ ↦ h)
    (fun j _ ↦ ⟨avoid j,avoid (j+1)⟩) ⟨0,avoid 0⟩⟩
  obtain ⟨i,hi,ht',hh'⟩ := hm j
  obtain ⟨hoa,hob⟩ := spoke_off (G := G) (u := u) (a := a) (flip := flip) (Set.disjoint_left.mp hd hi)
  exact ⟨i,hi,hoa.trans (congrArg Fin.castSucc ht'),hob.trans (congrArg Fin.castSucc hh')⟩

private theorem Matching.other_subset {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    {k : Link} (hl : Disjoint k.labels l.labels) (hb : Disjoint k.labels b.labels) :
    (fun i : Fin m.edges ↦ (D.out eps).label i) ⁻¹' k.labels = m.label ⁻¹' k.labels := by
  ext i
  change (D.out eps).label i ∈ k.labels ↔ m.label i ∈ k.labels
  by_cases hi : i ∈ range D.layer
  · obtain ⟨j,rfl⟩ := hi
    simp only [mem_preimage,out,applyLayer_on]
    exact iff_of_false (fun h ↦ Set.disjoint_left.mp hb h (mem_range_self _))
      (fun h ↦ Set.disjoint_left.mp hl h (D.oldKeys.subset (mem_range_self j)))
  · simp only [mem_preimage,out,applyLayer_off _ _ _ hi]

private theorem Matching.other_line {w b m l H G} (D : @Matching v w b m l H G) (eps : Bool)
    (hm : m.rep = .graphic v G) {k : Link} (hl : Disjoint k.labels l.labels) (hb : Disjoint k.labels b.labels) :
    SameLine m (D.out eps) k := by
  intro x hx
  let y := localVector m x
  let z : Fin m.edges → ℤ := localVector (D.out eps) x
  have yn (j) : y (D.layer j) = 0 := (signed_zero_iff ..).mpr
    (hx _ (fun h ↦ Set.disjoint_left.mp hl h (D.oldKeys.subset (mem_range_self j))))
  have zn (j) : z (D.layer j) = 0 := (D.onVector eps x j).trans
    (hx _ (fun h ↦ Set.disjoint_left.mp hb h (mem_range_self _)))
  change m.allows x ↔ circulation (spokeGraph G D.nodes D.layer (D.bits eps)) z
  rw [Bag.allows,hm]
  exact spoke_law D.nodes D.layer D.tail D.head (D.bits eps) y z (D.unchanged eps (fun _ _ ↦ rfl))
    (fun j ↦ by simp [yn,zn,signed])

private theorem only_k4_star {n : ℕ} {T b} (hl : T.labelling n) {G : Graph v b.edges}
    (hv : v = 4) (he : b.edges = 6) (hs : SimpleGraphDisplay G)
    (star : ∀ k : TriAt T b, CoherentStar G (b.label ⁻¹' k.val.labels)) (l k : TriAt T b) : k = l := by
  by_contra hn
  have hd := triangle_disjoint hl hn
  obtain ⟨_,u,h₁,_⟩ := star k
  obtain ⟨_,w,h₂,_⟩ := star l
  rw [h₁,h₂] at hd
  by_cases hu : u = w
  · obtain ⟨i,hm⟩ := (ncard_pos (b.label ⁻¹' k.val.labels).toFinite).mp
      (show 0 < _ by rw [(star k).1]; decide)
    rw [h₁] at hm
    exact Set.disjoint_left.mp hd hm (hu ▸ hm)
  · obtain ⟨i,hi⟩ := complete_four hv he hs u w hu
    rcases hi with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · exact Set.disjoint_left.mp hd (Or.inl ht) (Or.inr hh)
    · exact Set.disjoint_left.mp hd (Or.inr hh) (Or.inl ht)

private structure Fusion (n : ℕ) (O T : SumTree) where
  cap : Bag
  mid : Bag
  link : Link
  adjacent : Adjacent T cap mid link
  fresh : ¬ IsOld O link
  arity : link.keys.length = 3
  hub : HubId O mid.id
  only : ∀ k : TriAt T cap, k.val = link
  bare : BareK4 cap link
  w : ℕ
  v : ℕ
  H : Graph w cap.edges
  G : Graph v mid.edges
  capRep : cap.rep = .cographic w H
  midRep : mid.rep = .graphic v G
  midSize : 7 ≤ mid.edges
  loopless : Loopless G
  robust : ∀ i, Spans G {i}ᶜ
  triangles : ∀ l : TriAt T mid, DirectedTriangle G (mid.label ⁻¹' l.val.labels) ∧ Spans G (mid.label ⁻¹' l.val.labels)ᶜ
  matched : Matching cap mid link H G
  eps : Bool
  align : ∀ j, (mid.neg (matched.layer j) ^^ matched.zSign j) = eps

private noncomputable abbrev Fusion.out {n O T} (F : Fusion n O T) := F.matched.out F.eps
private noncomputable abbrev Fusion.tree {n O T} (F : Fusion n O T) := fuse T F.cap F.mid F.out F.link
private abbrev Fusion.move {n O T} (F : Fusion n O T) := moveLink F.cap.id F.mid.id

private theorem Fusion.tri {n O T} (F : Fusion n O T) :
    DirectedTriangle F.G (F.mid.label ⁻¹' F.link.labels) ∧ Spans F.G (F.mid.label ⁻¹' F.link.labels)ᶜ :=
  F.triangles ⟨F.link,F.adjacent.link,F.adjacent.incidents.2,F.arity⟩

private theorem Fusion.patch {n O T} (F : Fusion n O T) (B : Common n O T) :
    Patch n T F.tree [F.cap,F.mid] [F.out] [F.link] [] :=
  F.matched.patch F.adjacent B.topology B.labelling F.capRep F.midRep F.align

private theorem Fusion.absorb {n O T} (F : Fusion n O T) (B : Common n O T) : Absorb n O T F.tree :=
  ⟨F.cap,F.mid,F.out,F.link,F.fresh,F.arity,F.adjacent.ends,F.bare,F.matched.spokes F.eps F.midRep F.tri.1,F.patch B⟩

private theorem Fusion.kept_id {n O T} (F : Fusion n O T) (B : Common n O T) {c : Bag}
    (hc : c ∈ T.bags) (hb : c ≠ F.cap) (hm : c ≠ F.mid) : c.id ≠ F.cap.id ∧ c.id ≠ F.mid.id :=
  ⟨fun h ↦ hb (List.inj_on_of_nodup_map B.topology.2.1 hc F.adjacent.cap h),
   fun h ↦ hm (List.inj_on_of_nodup_map B.topology.2.1 hc F.adjacent.mid h)⟩

private theorem Fusion.copies {n O T} (F : Fusion n O T) (B : Common n O T) {c : Bag}
    (hc : c ∈ T.bags) (hb : c ≠ F.cap) (hm : c ≠ F.mid) : Copies T F.tree c ∧ Copies F.tree T c := by
  obtain ⟨h₁,h₂⟩ := F.kept_id B hc hb hm
  have he (k) : (F.move k).incident c.id ↔ k.incident c.id := moveLink_out h₁ (fun _ ↦ h₂)
  have hn : ¬ F.link.incident c.id := by
    rcases F.adjacent.ends with ⟨ht,hh⟩ | ⟨ht,hh⟩ <;> simp [Link.incident,ht,hh,h₁,h₂]
  constructor
  · intro k hk hi
    obtain ⟨t,ht,_,rfl⟩ := (fuse_links B.topology ..).mp hk
    exact ⟨t,ht,(he t).mp hi,rfl,rfl⟩
  · intro k hk hi
    exact ⟨F.move k,(fuse_links B.topology ..).mpr ⟨k,hk,fun eq ↦ hn (eq ▸ hi),rfl⟩,(he k).mpr hi,rfl,rfl⟩

private theorem Fusion.other_end {n O T} (F : Fusion n O T) (B : Common n O T) {k : Link} (hk : k ∈ T.links)
    (hn : k ≠ F.link) (ha : k.keys.length = 3) (hi : (F.move k).incident F.out.id) :
    k.incident F.mid.id ∧ Disjoint k.labels F.link.labels ∧ Disjoint k.labels F.cap.labels := by
  have he : k.incident F.mid.id := by
    rcases (moveLink_fused k).mp hi with h | h
    · exact (hn (F.only ⟨k,hk,h,ha⟩)).elim
    · exact h
  have hd : Disjoint k.labels F.link.labels := Set.disjoint_left.mpr
    (fun _ h₁ h₂ ↦ hn (key_owner B.labelling.2.2.1 hk F.adjacent.link h₁ h₂))
  let t : TriAt T F.mid := ⟨k,hk,he,ha⟩
  exact ⟨he,hd,Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ Set.disjoint_left.mp hd h₁
    (F.adjacent.shared B.topology B.labelling ⟨h₂,t.subset_labels B.labelling F.adjacent.mid h₁⟩))⟩

private theorem Fusion.strong {n O T} (F : Fusion n O T) (B : Common n O T) : StrongMiddle F.tree F.out := by
  let D := F.matched
  let f := D.bits F.eps
  let H := spokeGraph F.G D.nodes D.layer f
  obtain ⟨hcon,hs⟩ := spoke_resilience D.tail D.head f (D.oldKeys.symm ▸ F.tri.2) F.robust
  refine ⟨F.v+1,H,rfl,F.midSize,spoke_loopless F.loopless D.nodes D.layer f,hcon,hs,fun k ↦ ?_⟩
  obtain ⟨l,hl,hne,he⟩ := (fuse_links B.topology ..).mp k.property.1
  have he' : F.move l = k.val := he
  have ha : l.keys.length = 3 := show (F.move l).keys.length = 3 from he'.symm ▸ k.property.2.2
  obtain ⟨hi,hdis,hcap⟩ := F.other_end B hl hne ha (he'.symm ▸ k.property.2.1)
  obtain ⟨htri,hspan⟩ := F.triangles ⟨l,hl,hi,ha⟩
  have hh : Disjoint (F.mid.label ⁻¹' l.labels) (range D.layer) := by
    rw [D.oldKeys]
    exact hdis.preimage _
  rw [← he]
  change DirectedTriangle H ((fun i : Fin F.mid.edges ↦ (D.out F.eps).label i) ⁻¹' l.labels) ∧ Spans H ((fun i : Fin F.mid.edges ↦ (D.out F.eps).label i) ⁻¹' l.labels)ᶜ
  rw [D.other_subset F.eps hdis hcap]
  exact spoke_preserves_triangle D.tail D.head f hh htri hspan

private theorem Fusion.balanced {n O T} (F : Fusion n O T) (B : Common n O T) : Balanced F.tree := by
  intro k hk ha c hc hi d hd hj x hx
  obtain ⟨l,hl,hn,rfl⟩ := (fuse_links B.topology ..).mp hk
  have back (z : Bag) (hz : z ∈ F.tree.bags) (he : (F.move l).incident z.id) :
      ∃ w ∈ T.bags, l.incident w.id ∧ (z.allows x ↔ w.allows x) := by
    rcases (fuse_bags B.topology ..).mp hz with rfl | ⟨hk,hb,hm⟩
    · obtain ⟨hend,hdis,hcap⟩ := F.other_end B hl hn ha he
      exact ⟨F.mid,F.adjacent.mid,hend,(F.matched.other_line F.eps F.midRep hdis hcap x hx).symm⟩
    · obtain ⟨h₁,h₂⟩ := F.kept_id B hk hb hm
      exact ⟨z,hk,(moveLink_out h₁ (fun _ ↦ h₂)).mp he,Iff.rfl⟩
  obtain ⟨a,ham,hₐ,hc'⟩ := back c hc hi
  obtain ⟨b,hbm,hb,hd'⟩ := back d hd hj
  exact hc'.trans ((B.lines l hl ha a ham hₐ b hbm hb x hx).trans hd'.symm)

private theorem Fusion.common {n O T} (F : Fusion n O T) (B : Common n O T) : Common n O F.tree := by
  have hp := F.patch B
  have memOut : F.out ∈ F.tree.bags := (fuse_bags B.topology ..).mpr (Or.inl rfl)
  refine ⟨hp.1,hp.2.1,?_,F.balanced B,?_,?_,?_⟩
  · intro k hk
    obtain ⟨l,hl,_,rfl⟩ := (fuse_links B.topology ..).mp hk
    exact B.arity l hl
  · intro id ho
    obtain ⟨l,hl,hid⟩ := List.mem_map.mp (B.oldIds id ho)
    have hn : l ≠ F.link := by
      intro eq
      apply F.fresh
      change F.link.id ∈ O.links.map Link.id
      rw [← eq,hid]
      exact ho
    exact List.mem_map.mpr ⟨F.move l,(fuse_links B.topology ..).mpr ⟨l,hl,hn,rfl⟩,hid⟩
  · intro c hc hn
    obtain ⟨hh,hu⟩ := B.fixed c hc hn
    have hcap : T.marked F.cap := ⟨by simp [Bag.isCographic,F.capRep],F.link,F.adjacent.link,F.adjacent.incidents.1,F.arity⟩
    have h₁ : c ≠ F.cap := fun h ↦ hu (h.symm ▸ hcap)
    have h₂ : c ≠ F.mid := fun h ↦ F.hub c hc hn (congrArg Bag.id h)
    exact ⟨(fuse_bags B.topology ..).mpr (.inr ⟨hh,h₁,h₂⟩),(F.copies B hh h₁ h₂).1.unmarked hu⟩
  · intro k hk hf
    obtain ⟨l,hl,_,rfl⟩ := (fuse_links B.topology ..).mp hk
    obtain ⟨c,hc,hi,hM,hub⟩ := B.hubs l hl hf
    by_cases he : c = F.mid
    · exact ⟨F.out,memOut,(moveLink_fused l).mpr (Or.inr (he ▸ hi)),F.strong B,F.hub⟩
    · have hb : c ≠ F.cap := by
        intro eq
        rw [eq] at hM
        simpa [Bag.isCographic,F.capRep] using hM.graphic
      have ids := F.kept_id B hc hb he
      exact ⟨c,(fuse_bags B.topology ..).mpr (.inr ⟨hc,hb,he⟩),(moveLink_out ids.1 (fun _ ↦ ids.2)).mpr hi,
        hM.copy (F.copies B hc hb he).1,hub⟩

private theorem fusion_exists {n O T} (B : Common n O T) {b} (hb : b ∈ T.bags) (C : FinalCog O T b)
    (hs : b.edges ≤ 6) : ∃ F : Fusion n O T, F.cap = b := by
  obtain ⟨w,H,hH,_,hsimple,hstars,_,hsize⟩ := C
  obtain ⟨hw,he,t,hfresh⟩ := hsize hs
  let l := t.val
  obtain ⟨m,hm,hi,hmid,hub⟩ := B.hubs l t.property.1 hfresh
  obtain ⟨v,G,hG,hmSize,hloop,_,hrob,htri⟩ := hmid
  have hn : b.id ≠ m.id := by
    intro h
    have eq := List.inj_on_of_nodup_map B.topology.2.1 hb hm h
    have hc : b.isCographic = true := by simp [Bag.isCographic,hH]
    have hg : m.isCographic = false := by simp [Bag.isCographic,hG]
    simp [eq,hg] at hc
  have hends : sameEnds l.left l.right b.id m.id := by
    have h := t.property.2.1
    change b.id = l.left ∨ b.id = l.right at h
    change m.id = l.left ∨ m.id = l.right at hi
    rcases h with h | h <;> rcases hi with h' | h' <;> simp_all [sameEnds]
  let J : Adjacent T b m l := ⟨hb,hm,t.property.1,hends⟩
  let D := makeMatch l H G hw he hsimple (hstars t) (htri ⟨l,t.property.1,hi,t.property.2.2⟩).1
    (B.labelling.1 m hm).1 (J.keys B.labelling).1
  obtain ⟨eps,hc⟩ := D.common_sign hH hG (htri ⟨l,t.property.1,hi,t.property.2.2⟩).1 (B.labelling.1 m hm).1
    (B.lines l t.property.1 t.property.2.2 b hb t.property.2.1 m hm hi)
  exact ⟨⟨b,m,l,J,hfresh,t.property.2.2,hub,fun k ↦ congrArg Subtype.val (only_k4_star B.labelling hw he
    hsimple hstars t k),⟨w,H,hH,hw,he,hsimple,hstars t⟩,w,v,H,G,hH,hG,hmSize,hloop,hrob,htri,D,eps,hc⟩,rfl⟩

private theorem Fusion.decreases {n O T} (F : Fusion n O T) (B : Common n O T) :
    F.tree.bags.length < T.bags.length := by
  let P := F.adjacent.layout B.topology F.out rfl
  have h₁ := P.oldBags.length_eq
  have h₂ := P.newBags.length_eq
  change T.bags.length = P.kept.length+2 at h₁
  change F.tree.bags.length = P.kept.length+1 at h₂
  omega

private def ProperBag (O T : SumTree) (b : Bag) : Prop :=
  Immobile O T b ∨ StrongMiddle T b ∨ FinalCog O T b ∧ 7 ≤ b.edges

private theorem final_output {n O T} (B : Common n O T) (bags : ∀ c ∈ T.bags, ProperBag O T c) :
    T.proper n ∧ StarOutput O T := by
  refine ⟨⟨B.topology,B.labelling,?_,?_⟩,fun c hc hu ↦ (B.fixed c hc hu).1,?_⟩
  · intro c hc
    have H : Immobile O T c ∨ StrongMiddle T c ∨ FinalCog O T c ∧ 7 ≤ c.edges := bags c hc
    rcases H with H | H | ⟨⟨_,_,_,_,_,_,hE,_⟩,hs⟩
    · exact H.2.2.1
    · exact H.ends B.arity
    · exact hE hs
  · intro l hl ha b hb he c hc he'
    exact B.lines l hl ha b hb (Or.inl he) c hc (Or.inr he')
  · intro c hc
    have H : Immobile O T c ∨ StrongMiddle T c ∨ FinalCog O T c ∧ 7 ≤ c.edges := bags c hc
    rcases H with H | H | ⟨⟨v,G,hG,hcon,hs,stars,_,_⟩,_⟩
    · cases hG : c.rep with
      | graphic => exact fun h ↦ (h H.1).elim
      | matrix => exact H.1
      | cographic v G =>
        intro l hl hi ha
        exact (H.2.2.2 ⟨by simp [Bag.isCographic,hG],l,hl,hi,ha⟩).elim
    · obtain ⟨v,G,hG,_,hloop,_,_,htri⟩ := H
      rw [hG]
      exact fun _ ↦ ⟨hloop,fun l hl hi ha ↦ (htri ⟨l,hl,hi,ha⟩).1⟩
    · rw [hG]
      exact fun l hl hi ha ↦ ⟨hcon,hs.1,stars ⟨l,hl,hi,ha⟩⟩

/-! ### A uniform tape interpreter for encoded refinement histories -/

namespace Playback

open IntegerTape

/-- Straight-line tape blocks used by the record interpreter. Tests are ordinary
charged comparisons. Each syntactic sequence and branch incurs a control tick. -/
private inductive Block where
  | move (t : ℕ) (d : RationalTape.Dir)
  | copy (dst src : ℕ)
  | emit (t : ℕ)
  | cmp (op : RationalTape.Test) (a b : ℕ)
  | seq (p q : Block)
  | branch (p q : Block)

private def Block.code : Block → Program
  | .move t d => copyInstr (.ratMove t d)
  | .copy d a => copyInstr (.copy d a)
  | .emit a => copyInstr (.emitRat a)
  | .cmp op a b => copyInstr (.compare op a b)
  | .seq p q => .seq p.code q.code
  | .branch p q => .branch p.code q.code

private def shift (s : Store) (t : ℕ) (d : RationalTape.Dir) : Store :=
  { s with rat := Function.update s.rat t ((s.rat t).move d) }

private def Block.after : Block → Store → Store
  | .move t d, s => shift s t d
  | .copy d a, s => s.putRat d (s.rat a).read
  | .emit a, s => { s with outputRev := (s.rat a).read :: s.outputRev }
  | .cmp op a b, s => { s with flag := op.value (s.rat a).read (s.rat b).read }
  | .seq p q, s => q.after (p.after s)
  | .branch p q, s => if s.flag then p.after s else q.after s

private def Block.events : Block → Store → Trace
  | .move _ _, _ => [tick]
  | .copy _ a, s | .emit a, s => [.base (.store (s.rat a).read)]
  | .cmp op a b, s => [.base (.comparison (op.value (s.rat a).read (s.rat b).read))]
  | .seq p q, s => tick :: (p.events s ++ q.events (p.after s))
  | .branch p q, s => tick :: (if s.flag then p.events s else q.events s)

private theorem Block.run (b : Block) (s : Store) :
    Executes b.code s (b.events s) (b.after s) := by
  induction b generalizing s with
  | move | copy | emit | cmp => exact .next rfl (.refl _ _)
  | seq p q hp hq => exact .next rfl (reach_trans (reach_suffix (hp s) [some q.code]) (hq _))
  | branch p q hp hq =>
    cases h : s.flag
    · simp only [code,events,after,h,Bool.false_eq_true,if_false]
      exact .next (by simp [step,h]) (hq s)
    · simp only [code,events,after,h,if_true]
      exact .next (by simp [step,h]) (hp s)

private theorem Block.free (b : Block) : OracleFree b.code := by
  induction b <;> simp_all [code,copyInstr,OracleFree]

private def Block.cost : Block → ℕ
  | .move .. | .copy .. | .emit .. | .cmp .. => 1
  | .seq p q => 1 + p.cost + q.cost
  | .branch p q => 1 + max p.cost q.cost

private theorem Block.length (p : Block) (s : Store) : (p.events s).length ≤ p.cost := by
  induction p generalizing s with
  | move | copy | emit | cmp => exact le_rfl
  | seq p q hp hq => have := hp s; have := hq (p.after s); simp [events,cost]; omega
  | branch p q hp hq => have := hp s; have := hq s; cases h : s.flag <;> simp [events,cost,h] <;> omega

inductive Command where
  | back
  | put (value : ℚ)
  | emit (value : ℚ)
  deriving DecidableEq

def Command.tag : Command → ℚ
  | .back => 0
  | .put _ => 1
  | .emit _ => -1

def Command.value : Command → ℚ
  | .back => 0
  | .put x | .emit x => x

/-- Tape 1 supplies the command tag, tape 2 its operand, and tape 3 is the
checkpoint tape. Tags 1, 0, -1 denote write, rewind one cell and emit. Tag -2
terminates the stream. Tapes 4 and 5 supply the constants 0 and -1. -/
private def guardBlock : Block := .cmp .le 5 1
private def dispatch : Block := .seq (.cmp .lt 4 1) (.branch
  (.seq (.copy 3 2) (.move 3 .right))
  (.seq (.cmp .lt 1 4) (.branch (.emit 2) (.move 3 .left))))
private def advance : Block := .seq (.move 1 .right) (.seq (.move 2 .right) guardBlock)
private def body : Block := .seq dispatch advance

def program : Program := .seq guardBlock.code (.loop body.code)

theorem oracleFree : OracleFree program := ⟨guardBlock.free,body.free⟩

def Prepared (s : Store) (cs : List Command) : Prop :=
  (s.rat 4).read = 0 ∧ (s.rat 5).read = -1 ∧ ∀ j ≤ cs.length,
    (s.rat 1).cell ((s.rat 1).pos + j) = ((cs[j]?).map Command.tag).getD (-2) ∧
    (j < cs.length → (s.rat 2).cell ((s.rat 2).pos + j) = ((cs[j]?).map Command.value).getD 0)

private theorem Prepared.flag {s cs} (h : Prepared s cs) :
    (guardBlock.after s).flag = !cs.isEmpty := by
  have hh := (h.2.2 0 (Nat.zero_le _)).1
  simp only [Nat.add_zero] at hh
  have hn : (s.rat 5).cell (s.rat 5).pos = -1 := h.2.1
  cases cs with
  | nil => norm_num [guardBlock,Block.after,RationalTape.Test.value,h.2.1,RationalTape.Tape.read,hh,hn]
  | cons c cs =>
    cases c <;> norm_num [guardBlock,Block.after,RationalTape.Test.value,h.2.1,RationalTape.Tape.read,hh,hn,Command.tag]

private def Command.change (q : RationalTape.Tape ℚ) : Command → RationalTape.Tape ℚ
  | .back => q.move .left
  | .put x => (q.write x).move .right
  | .emit _ => q

private def Command.output (o : List ℚ) : Command → List ℚ
  | .back | .put _ => o
  | .emit x => x :: o

private theorem run_action {s c cs} (h : Prepared s (c :: cs)) :
    let u := body.after s
    Prepared u cs ∧ u.flag = !cs.isEmpty ∧ u.rat 3 = c.change (s.rat 3) ∧
    u.outputRev = c.output s.outputRev ∧ u.tagRev = s.tagRev := by
  have hh := h.2.2 0 (Nat.zero_le _)
  have hr : (s.rat 1).read = c.tag := by simpa [RationalTape.Tape.read] using hh.1
  have hv : (s.rat 2).read = c.value := by simpa [RationalTape.Tape.read] using hh.2 (by simp)
  let v := dispatch.after s
  have state : v.rat 1 = s.rat 1 ∧ v.rat 2 = s.rat 2 ∧ v.rat 3 = c.change (s.rat 3) ∧
      v.rat 4 = s.rat 4 ∧ v.rat 5 = s.rat 5 ∧ v.outputRev = c.output s.outputRev ∧ v.tagRev = s.tagRev := by
    cases c <;> norm_num [v,dispatch,Block.after,hr,hv,h.1,RationalTape.Test.value,Command.tag,Command.value,
      Command.change,Command.output,shift,RationalTape.Store.putRat]
  let w := shift (shift v 1 .right) 2 .right
  have prep : Prepared w cs := by
    refine ⟨by simpa [w,shift,state.2.2.2.1] using h.1,
      by simpa [w,shift,state.2.2.2.2.1] using h.2.1,?_⟩
    intro j hj
    have hj' := h.2.2 (j+1) (by simp; omega)
    simpa [w,shift,state.1,state.2.1,RationalTape.Tape.move,Nat.add_assoc,Nat.add_comm 1 j] using hj'
  exact ⟨prep,prep.flag,by simpa [body,advance,guardBlock,Block.after,shift] using state.2.2.1,
    state.2.2.2.2.2.1,state.2.2.2.2.2.2⟩

private theorem fits_tick {tr B} (h : WritesFit tr B) : WritesFit (tick :: tr) B := by
  intro e he q hq
  rcases List.mem_cons.mp he with rfl | he
  · exact nomatch hq
  · exact h e he q hq

private theorem fits_append {t v B} (h : WritesFit t B) (g : WritesFit v B) : WritesFit (t ++ v) B :=
  fun e he q hq ↦ (List.mem_append.mp he).elim (fun he ↦ h e he q hq) (fun he ↦ g e he q hq)

private theorem Block.writes {p : Block} {s B} (h : Fits s B) : WritesFit (p.events s) B := by
  induction p generalizing s with
  | move | cmp => simp [WritesFit,events,tick,Event.rationals,RationalTape.Event.rational]
  | copy d a | emit a => simpa [WritesFit,events,Event.rationals,RationalTape.Event.rational,RationalTape.Tape.read] using h.1 a (s.rat a).pos
  | seq p q hp hq =>
    exact fits_tick (fits_append (hp h) (hq (prefixSizes none _ _ _ _ _ _ (p.run s) h (hp h))))
  | branch p q hp hq =>
    cases hf : s.flag
    · simpa [events,hf] using fits_tick (hq h)
    · simpa [events,hf] using fits_tick (hp h)

/-- Physical loop states and event prefixes parametrized by a command prefix.
The tag tape selects each instruction; the list only indexes the proof. -/
private def execPrefix (s : Store) : List Command → Trace
  | [] => []
  | _ :: cs => tick :: (body.events s ++ execPrefix (body.after s) cs)

private def afterPrefix (s : Store) : List Command → Store
  | [] => s
  | _ :: cs => afterPrefix (body.after s) cs

private abbrev loopStack : Stack Empty := [some (.loop body.code)]

private theorem prefixes {s xs ys} (h : Prepared s (xs ++ ys)) (hf : s.flag = !(xs ++ ys).isEmpty) :
    let u := afterPrefix s xs
    Prepared u ys ∧ u.flag = !ys.isEmpty ∧
    Reach none noCalls loopStack s (execPrefix s xs) loopStack u ∧
    u.rat 3 = xs.foldl Command.change (s.rat 3) ∧
    u.outputRev = xs.foldl Command.output s.outputRev ∧ u.tagRev = s.tagRev := by
  induction xs generalizing s with
  | nil => exact ⟨h,hf,.refl _ _,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨prep,flag,tape,out,tag⟩ := run_action (c := c) (cs := cs++ys) h
    obtain ⟨ready,stop,run,tape',out',tag'⟩ := ih prep flag
    refine ⟨ready,stop,.next (u := s) (rest := some body.code :: loopStack) (by simp [loopStack,step,hf]) ?_,
      by simpa only [afterPrefix,List.foldl_cons,tape] using tape',
      by simpa only [afterPrefix,List.foldl_cons,out] using out',tag'.trans tag⟩
    exact reach_trans (reach_suffix (body.run s) loopStack) run

private theorem execPrefix_append (s : Store) (xs ys : List Command) :
    execPrefix s (xs ++ ys) = execPrefix s xs ++ execPrefix (afterPrefix s xs) ys := by
  induction xs generalizing s <;> simp [execPrefix,afterPrefix,List.append_assoc, *]

private theorem prefix_length (s : Store) (xs : List Command) :
    xs.length ≤ (execPrefix s xs).length ∧ (execPrefix s xs).length ≤ 16 * xs.length := by
  induction xs generalizing s with
  | nil => simp [execPrefix]
  | cons c cs ih =>
    have hb := body.length s
    have hc : body.cost ≤ 15 := by decide
    have := ih (body.after s)
    simp only [execPrefix,List.length_cons,List.length_append]; omega

private theorem prefix_writes {s B} (h : Fits s B) (xs : List Command) :
    WritesFit (execPrefix s xs) B := by
  induction xs generalizing s with
  | nil => simp [execPrefix,WritesFit]
  | cons c xs ih => exact fits_tick (fits_append (body.writes h)
      (ih (prefixSizes none _ _ _ _ _ _ (body.run s) h (body.writes h))))

private def entered (s : Store) := guardBlock.after s
private def opening (s : Store) : Trace := tick :: guardBlock.events s

private theorem opening_run (s : Store) :
    Reach none noCalls [some program] s (opening s) loopStack (entered s) :=
  .next rfl (reach_suffix (guardBlock.run s) loopStack)

private def trace (s : Store) (cs : List Command) : Trace :=
  opening s ++ execPrefix (entered s) cs ++ [tick]

private theorem loaded {s cs} (h : Prepared s cs) : Prepared (entered s) cs := h

private theorem trace_run {s cs} (h : Prepared s cs) :
    Executes program s (trace s cs) (afterPrefix (entered s) cs) := by
  obtain ⟨_,hf,rr,_,_,_⟩ := prefixes (xs := cs) (ys := []) (by simpa using loaded h)
    (by simpa [entered] using h.flag)
  exact reach_trans (reach_trans (opening_run s) rr) (.next (by simp [loopStack,step,hf]) (.refl _ _))

private theorem trace_bound {s B} (h : Fits s B) (cs : List Command) :
    Within s (trace s cs) (16 * cs.length + 3) B := by
  have ho : (opening s).length = 2 := rfl
  have hb := (prefix_length (entered s) cs).2
  refine ⟨by simp only [trace,List.length_append,List.length_singleton,ho]; omega,h,?_⟩
  have hw := guardBlock.writes h
  exact fits_append (fits_append (fits_tick hw)
    (prefix_writes (prefixSizes none _ _ _ _ _ _ (guardBlock.run s) h hw) cs))
    (by simp [WritesFit,tick,Event.rationals,RationalTape.Event.rational])

private def clock (s : Store) (xs : List Command) : ℕ :=
  (opening s ++ execPrefix (entered s) xs).length

private theorem clock_strict {s xs ys} (hn : ys ≠ []) : clock s xs < clock s (xs++ys) := by
  have hh := (prefix_length (afterPrefix (entered s) xs) ys).1
  have hp : 0 < ys.length := List.length_pos_iff.mpr hn
  simp only [clock,execPrefix_append,List.length_append]; omega

private theorem record_prefix {n s xs ys T} (h : Prepared s (xs++ys))
    (hr : ∀ i : Fin (T.encode n).length,
      (xs.foldl Command.change (s.rat 3)).cell i.val = (T.encode n)[i]) :
    Checkpoint n program s (trace s (xs++ys)) (clock s xs) T := by
  obtain ⟨_,_,r,ht,_,_⟩ := prefixes (loaded h) h.flag
  have rr := reach_trans (opening_run s) r
  have et : (trace s (xs++ys)).take (clock s xs) = opening s ++ execPrefix (entered s) xs := by
    have e : trace s (xs++ys) = (opening s ++ execPrefix (entered s) xs) ++
        (execPrefix (afterPrefix (entered s) xs) ys ++ [tick]) := by
      simp only [trace,execPrefix_append,List.append_assoc]
    rw [e]
    exact List.take_left
  refine ⟨by simp [clock,trace,execPrefix_append,List.length_append],_,_,3,et ▸ rr,?_⟩
  intro i
  rw [ht]
  exact hr i

private theorem write_cells (q : RationalTape.Tape ℚ) (r : List ℚ) :
    let t := (r.map Command.put).foldl Command.change q
    t.pos = q.pos + r.length ∧ (∀ i < q.pos, t.cell i = q.cell i) ∧
      ∀ i : Fin r.length, t.cell (q.pos + i.val) = r[i] := by
  induction r generalizing q with
  | nil => exact ⟨rfl,fun _ _ ↦ rfl,fun i ↦ Fin.elim0 i⟩
  | cons x r ih =>
    let q' := (q.write x).move .right
    obtain ⟨hp,hc,hr⟩ := ih q'
    have pos : q'.pos = q.pos + 1 := rfl
    refine ⟨by simpa [q',Command.change,RationalTape.Tape.move,RationalTape.Tape.write,Nat.add_assoc,Nat.add_comm 1] using hp,?_,?_⟩
    · intro i hi
      change ((r.map Command.put).foldl Command.change q').cell i = _
      rw [hc i (by omega)]
      simp [q',RationalTape.Tape.move,RationalTape.Tape.write,ne_of_lt hi]
    · intro i
      change ((r.map Command.put).foldl Command.change q').cell (q.pos + i.val) = _
      cases i using Fin.cases with
      | zero =>
        change ((r.map Command.put).foldl Command.change q').cell (q.pos + 0) = x
        rw [Nat.add_zero,hc q.pos (by omega)]; simp [q',RationalTape.Tape.move,RationalTape.Tape.write]
      | succ j =>
        simpa [pos,Nat.add_assoc,Nat.add_comm 1] using hr j

private theorem rewind (q : RationalTape.Tape ℚ) (k : ℕ) :
    (List.replicate k Command.back).foldl Command.change q = {q with pos := q.pos - k} := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    simp [Command.change,RationalTape.Tape.move,Nat.sub_sub,Nat.add_comm]

def segment (r : List ℚ) : List Command := r.map .put ++ List.replicate r.length .back

private theorem segment_state (q : RationalTape.Tape ℚ) (r : List ℚ) (hp : q.pos = 0) :
    let t := (segment r).foldl Command.change q
    t.pos = 0 ∧ ∀ i : Fin r.length, t.cell i.val = r[i] := by
  obtain ⟨pos,_,h⟩ := write_cells q r
  simpa [segment,List.foldl_append,rewind,hp,pos] using
    And.intro (show r.length - r.length = 0 by omega) (by simpa [hp] using h)

private theorem segment_output (r : List ℚ) (o : List ℚ) :
    (segment r).foldl Command.output o = o := by
  have put (xs : List ℚ) : (xs.map Command.put).foldl Command.output o = o := by
    induction xs <;> simp_all [Command.output]
  have back (k : ℕ) : (List.replicate k Command.back).foldl Command.output o = o := by
    induction k <;> simp_all [List.replicate_succ,Command.output]
  rw [segment,List.foldl_append,put,back]

private theorem emit_output (r o : List ℚ) :
    (r.map Command.emit).foldl Command.output o = r.reverse ++ o := by
  induction r generalizing o <;> simp [Command.output,List.append_assoc, *]

def records (n : ℕ) (trees : List SumTree) := trees.flatMap (fun T ↦ segment (T.encode n))

def script (n : ℕ) (trees : List SumTree) (last : SumTree) :=
  records n trees ++ (last.encode n).map Command.emit

private theorem records_pos {n q} (trees : List SumTree) (hp : q.pos = 0) :
    ((records n trees).foldl Command.change q).pos = 0 := by
  induction trees generalizing q with
  | nil => exact hp
  | cons c cs ih => exact (List.foldl_append ..) ▸ ih (segment_state q (c.encode n) hp).1

private theorem records_output {n} (trees : List SumTree) (o : List ℚ) :
    (records n trees).foldl Command.output o = o := by
  induction trees with
  | nil => rfl
  | cons c cs ih =>
    change ((segment (c.encode n)) ++ records n cs).foldl Command.output o = o
    rw [List.foldl_append,segment_output,ih]

private theorem script_result {n s trees last} (h : Prepared s (script n trees last))
    (ht : s.tagRev = []) (ho : s.outputRev = []) :
    (afterPrefix (entered s) (script n trees last)).result = ([],last.encode n) := by
  obtain ⟨_,_,_,_,out,tag⟩ := prefixes (xs := script n trees last) (ys := []) (by simpa using loaded h)
    (by simpa [entered] using h.flag)
  change _ at out
  simp only [RationalTape.Store.result,tag,out]
  change (s.tagRev.reverse, ((script n trees last).foldl Command.output s.outputRev).reverse) = _
  simp [script,List.foldl_append,records_output,emit_output,ht,ho]

private theorem segment_nonempty (n : ℕ) (U : SumTree) : segment (U.encode n) ≠ [] := by
  simp [segment,SumTree.encode]

private theorem prefix_checkpoint {n s trees U rest last} (hp : (s.rat 3).pos = 0)
    (h : Prepared s (script n (trees ++ U :: rest) last)) :
    Checkpoint n program s (trace s (script n (trees ++ U :: rest) last))
      (clock s (records n (trees ++ [U]))) U := by
  let xs := records n trees ++ segment (U.encode n)
  let ys := records n rest ++ (last.encode n).map Command.emit
  have he : script n (trees ++ U :: rest) last = xs ++ ys := by simp [script,records,xs,ys,List.append_assoc]
  have hf : records n (trees ++ [U]) = xs := by simp [records,xs]
  rw [he,hf]
  apply record_prefix (he ▸ h)
  simpa only [xs,List.foldl_append] using (segment_state _ _ (records_pos trees hp)).2

/-- The intermediate trees in chronological order, omitting the source. -/
inductive Route (n : ℕ) (O : SumTree) : List SumTree → SumTree → ℕ → Prop where
  | start : Route n O [] O 0
  | display {xs T U k} : Route n O xs T k → Redisplay n T U → Route n O (xs ++ [U]) U k
  | split {xs T U k} : Route n O xs T k → Split n T U → Route n O (xs ++ [U]) U (k+1)
  | absorb {xs T U k} : Route n O xs T k → Absorb n O T U → Route n O (xs ++ [U]) U k

/-- The generator leaves its heads at the start of two encoded command blocks.
It may use all other storage while computing the blocks. -/
def Loaded (s : Store) (cs : List Command) : Prop :=
  Prepared s cs ∧ (s.rat 3).pos = 0 ∧ s.tagRev = [] ∧ s.outputRev = []

private theorem checkpoint_prepend {n pre s u tr t xt j T} (rr : Executes pre s xt u)
    (ht : Checkpoint n program u tr j T) (eq : t = (tick :: xt) ++ tr) :
    Checkpoint n (.seq pre program) s t ((tick :: xt).length + j) T := by
  obtain ⟨hj,ks,w,tape,r,hv⟩ := ht
  have openRun : Reach none noCalls [some (.seq pre program)] s (tick :: xt) [some program] u :=
    .next rfl (reach_suffix rr [some program])
  subst t
  exact ⟨by simp; omega,ks,w,tape,by simpa only [List.take_length_add_append] using reach_trans openRun r,hv⟩

private def point (n : ℕ) (s : Store) (offset : ℕ) (xs : List SumTree) : ℕ :=
  if xs.isEmpty then 0 else offset + clock s (records n xs)

private theorem point_add (n s offset xs U) : point n s offset xs < point n s offset (xs ++ [U]) := by
  have ne := segment_nonempty n U
  have add : records n (xs ++ [U]) = records n xs ++ segment (U.encode n) := by simp [records]
  cases hx : xs.isEmpty
  · simp only [point,hx,List.isEmpty_append,List.isEmpty_cons,Bool.and_false,if_false,Bool.false_eq_true]
    rw [add]
    exact Nat.add_lt_add_left (clock_strict ne) _
  · simp only [point,hx,List.isEmpty_append,List.isEmpty_cons,Bool.and_false,if_true,if_false,Bool.false_eq_true]
    have : 0 < clock s (records n (xs ++ [U])) := by
      change 0 < (opening s ++ _).length
      rw [List.length_append]
      have : (opening s).length = 2 := rfl
      omega
    omega

private theorem route_seen {n O U k states} (R : Route n O states U k) {seen : ℕ → SumTree → Prop}
    (t : List SumTree → ℕ) (hz : t [] = 0) (h₀ : seen 0 O)
    (hlt : ∀ xs W, t xs < t (xs++[W]))
    (hh : ∀ xs W ys, states = xs ++ W :: ys → seen (t (xs++[W])) W) :
    History n O seen U k (t states) := by
  induction R with
  | start => rw [hz]; exact .start h₀
  | @display xs V W k r d ih | @split xs V W k r d ih | @absorb xs V W k r d ih =>
    have hr := ih (fun a b c eq ↦ hh a b (c ++ [W]) (by simp [eq,List.append_assoc]))
    have hW := hh xs W [] rfl
    first | exact hr.display d (hlt xs W) hW | exact hr.split d (hlt xs W) hW | exact hr.absorb d (hlt xs W) hW

private theorem fits_mono {s : Store} {a b : ℕ} (h : Fits s a) (le : a ≤ b) : Fits s b :=
  ⟨fun t i ↦ (h.1 t i).trans le,fun q hq ↦ (h.2 q hq).trans le⟩

/-- Execute the generator followed by one fixed interpreter. Every tree in the
legal route is materialized at an increasing event count on this very run. -/
theorem compile_route {n O U k states} (R : Route n O states U k) {generator : Program}
    {start : Store} {genTrace : Trace} {u : Store} {ops bits : ℕ}
    (run : Executes generator start genTrace u) (bound : Within start genTrace ops bits)
    (readable : Loaded u (script n states U))
    (initialTree : ∀ i : Fin (O.encode n).length, (start.rat 0).cell i.val = (O.encode n)[i]) :
    let p := Code.seq generator program
    ∃ tr halt j, Executes p start tr halt ∧ Within start tr (ops + 16 * (script n states U).length + 4) bits ∧
      halt.result = ([],U.encode n) ∧ History n O (Checkpoint n p start tr) U k j := by
  let cs := script n states U
  let t := (tick :: genTrace) ++ trace u cs
  let endStore := afterPrefix (entered u) cs
  have rr := trace_run readable.1
  have pre : Reach none noCalls [some (.seq generator program)] start (tick :: genTrace) [some program] u :=
    .next rfl (reach_suffix run [some program])
  have fit := prefixSizes none _ _ _ _ _ _ run bound.2.1 bound.2.2
  obtain ⟨stepBound,_,valBound⟩ := trace_bound fit cs
  let f := point n u (tick :: genTrace).length
  refine ⟨t,endStore,f states,reach_trans pre rr,⟨?_,bound.2.1,
    fits_append (fits_tick bound.2.2) valBound⟩,script_result readable.1 readable.2.2.1 readable.2.2.2,?_⟩
  · have := bound.1
    change ((tick :: genTrace) ++ trace u cs).length ≤ ops + 16 * cs.length + 4
    simp only [List.length_append,List.length_cons]; omega
  · apply route_seen R f rfl _ (point_add n u _) _
    · exact ⟨Nat.zero_le _,_,_,0,.refl _ _,initialTree⟩
    · intro xs W ys eq
      have hW := prefix_checkpoint (n := n) (trees := xs) (U := W) (rest := ys) (last := U)
        readable.2.1 (eq ▸ readable.1)
      have hp := checkpoint_prepend run hW (t := t) (by simp [t,cs,eq])
      simpa [f,point] using hp

/-! The record-length estimate retains the original matrix payloads. These can
be much longer than the number of their column occurrences. -/

private def matrixCells (b : Bag) : ℕ :=
  match b.rep with
  | .matrix _ A => (RationalSolve.rowMajor (A.map (fun z ↦ (z : ℚ)))).length
  | _ => 0

private theorem cog_cells {b : Bag} (h : b.isCographic) : matrixCells b = 0 := by
  cases he : b.rep <;> simp_all [matrixCells,Bag.isCographic]

private def matrices (bs : List Bag) := (bs.map matrixCells).sum

private theorem patch_records {n T U old new rm add} (hp : Patch n T U old new rm add) :
    matrices U.bags + matrices old = matrices T.bags + matrices new ∧
    U.links.length + rm.length = T.links.length + add.length := by
  obtain ⟨_,_,⟨keep,hT,hU⟩,⟨ls,ks,ht,hu,rel⟩,_⟩ := hp
  have A := (hT.map matrixCells).sum_eq
  have B := (hU.map matrixCells).sum_eq
  have C := ht.length_eq
  have D := hu.length_eq
  have E := rel.length_eq
  simp only [List.map_append,List.sum_append,List.length_append] at *
  unfold matrices
  omega

private theorem Route.history {n O xs U k} (h : Route n O xs U k) :
    History n O AnySeen U k xs.length := by
  induction h with
  | start => exact .start trivial
  | display _ d ih => exact ih.display d (by simp) trivial
  | split _ d ih => exact ih.split d (by simp) trivial
  | absorb _ d ih => exact ih.absorb d (by simp) trivial

private theorem Route.payload {n O xs U k} (h : Route n O xs U k) :
    matrices U.bags ≤ matrices O.bags ∧ U.links.length ≤ O.links.length + 2*k := by
  induction h with
  | start => simp
  | display _ d ih =>
    obtain ⟨b,c,_,hc,p⟩ := d
    obtain ⟨a,b'⟩ := patch_records p
    simp [matrices,cog_cells hc] at a
    simp at b'
    dsimp [matrices] at ih ⊢
    omega
  | split _ d ih =>
    obtain ⟨b,m,arms,K,A,_,_,_,sh,mid,p⟩ := d
    obtain ⟨v,G,hG,_⟩ := mid
    have hm : matrixCells m = 0 := by simp [matrixCells,hG]
    have hc {a : Arm} {S} (ha : a.caps K S m) : matrixCells a.bag = 0 := by
      obtain ⟨_,_,L,hL⟩ := ha
      exact cog_cells hL.1.1
    obtain ⟨a,b'⟩ := patch_records p
    dsimp [matrices] at ih ⊢
    rcases sh with ⟨_,_,u,v,rfl,hu,hv⟩ | ⟨_,_,u,rfl,hu⟩
    · simp [matrices,hm,hc hu,hc hv] at a b'
      omega
    · simp [matrices,hm,hc hu] at a b'
      omega
  | absorb _ d ih =>
    obtain ⟨b,m,c,l,_,_,_,_,⟨v,w,G,H,_,he,_⟩,p⟩ := d
    obtain ⟨a,b'⟩ := patch_records p
    simp [matrices,matrixCells,he] at a
    simp at b'
    dsimp [matrices] at ih ⊢
    omega

private theorem bag_length (b : Bag) :
    4 + 2*b.edges + matrixCells b ≤ b.encode.length ∧
      b.encode.length ≤ 4 + 4*b.edges + matrixCells b := by
  cases h : b.rep <;> simp [Bag.encode,matrixCells,h,IntegerTape.idArray] <;> omega

private theorem bags_length (bs : List Bag) :
    4*bs.length + 2*(bs.map Bag.edges).sum + matrices bs ≤ (bs.flatMap Bag.encode).length ∧
      (bs.flatMap Bag.encode).length ≤ 4*bs.length + 4*(bs.map Bag.edges).sum + matrices bs := by
  induction bs with
  | nil => simp [matrices]
  | cons b bs ih =>
    have := bag_length b
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,matrices] at *
    omega

private theorem links_length (ls : List Link) :
    (ls.flatMap Link.encode).length = 4*ls.length + (ls.flatMap Link.keys).length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
    simp [Link.encode]; omega

private theorem input_room (n : ℕ) (T : SumTree) :
    3 + 4*T.bags.length + 2*T.occurrences + matrices T.bags + 4*T.links.length +
      (T.links.flatMap Link.keys).length ≤ (T.encode n).length := by
  have := (bags_length T.bags).1
  simp only [SumTree.encode,List.length_append,List.length_cons,List.length_nil,links_length,SumTree.occurrences]
  omega

private theorem Route.record_bound {n O xs U k} (h : Route n O xs U k) (ht : O.topology) (hl : O.labelling n) :
    (U.encode n).length ≤ 2*(O.encode n).length + 70*k := by
  have hb := (bags_length U.bags).2
  obtain ⟨hc,he⟩ := h.history.size_bounds ht hl
  obtain ⟨_,hk⟩ := history_counts h.history
  obtain ⟨hm,hn⟩ := h.payload
  have ho := input_room n O
  have eq : (U.encode n).length = 3 + (U.bags.flatMap Bag.encode).length +
      (4*U.links.length + (U.links.flatMap Link.keys).length) := by
    simp only [SumTree.encode,List.length_append,List.length_cons,List.length_nil,links_length]
  rw [eq]
  dsimp [SumTree.occurrences] at *
  omega

private theorem Route.states_bound {n O xs U k} (h : Route n O xs U k) (ht : O.topology) (hl : O.labelling n) :
    ∀ V ∈ xs, (V.encode n).length ≤ 2*(O.encode n).length + 70*k := by
  induction h with
  | start => simp
  | display r d ih | split r d ih | absorb r d ih =>
    intro V hV
    rcases List.mem_append.mp hV with hv | hv
    · have := ih V hv; omega
    · obtain rfl := List.mem_singleton.mp hv
      first | exact (r.display d).record_bound ht hl | exact (r.split d).record_bound ht hl
            | exact (r.absorb d).record_bound ht hl

private theorem incidence_le (T : SumTree) : T.triangleIncidences ≤ T.bags.length * T.links.length := by
  let bs := T.bags.filter Bag.isCographic
  let f (b : Bag) := T.links.countP fun l ↦ l.keys.length == 3 && (b.id == l.left || b.id == l.right)
  have le (l : List Bag) : (l.map f).sum ≤ l.length * T.links.length := by
    induction l with
    | nil => simp
    | cons b l ih =>
      have hb : f b ≤ T.links.length := List.countP_le_length
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact (le bs).trans (Nat.mul_le_mul_right _ (List.length_filter_le ..))

private theorem commands_bound {n xs} {limit : ℕ} (h : ∀ V ∈ xs, (V.encode n).length ≤ limit) :
    (records n xs).length ≤ xs.length * (2*limit) := by
  induction xs with
  | nil => simp [records]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun v hv ↦ h v (by simp [hv]))
    change (segment (x.encode n) ++ records n xs).length ≤ _
    simp only [List.length_append,segment,List.length_map,List.length_replicate,List.length_cons]
    rw [Nat.succ_mul]
    omega

end Playback

/-! ### Deterministic marked-core data from deletion reachability -/

namespace Canonical

def live (G : Graph v e) (i : Fin e) : Prop := ∀ a b, G.joined ({i}ᶜ) a b

def parallel (G : Graph v e) (i j : Fin e) : Prop :=
  live G i ∧ live G j ∧ (i = j ∨ ¬ ∀ a b, G.joined ({i,j}ᶜ) a b)

private theorem live_refl {G : Graph v e} {i} (h : live G i) : parallel G i i := ⟨h,h,Or.inl rfl⟩

open scoped Classical in
/-- The minimum edge ID in each nonbridge series class. A bridge returns its own
ID here, and receives no class in the actual core. -/
noncomputable def rep (G : Graph v e) (i : Fin e) : Fin e :=
  if h : live G i then firstOf {j | parallel G i j} ⟨i,live_refl h⟩ else i

def representatives (G : Graph v e) : Set (Fin e) := {j | ∃ i, live G i ∧ rep G i = j}

open scoped Classical in
noncomputable def cls (G : Graph v e) (i : Fin e) : Option (representatives G) :=
  if h : live G i then some ⟨rep G i,i,h,rfl⟩ else none

private theorem rep_related {G : Graph v e} {i} (h : live G i) : parallel G i (rep G i) := by
  rw [rep,dif_pos h]
  exact first_mem {j | parallel G i j} _

private theorem rep_le {G : Graph v e} {i j} (h : parallel G i j) : rep G i ≤ j := by
  rw [rep,dif_pos h.1]
  exact first_le _ _ h

private structure Model (G : Graph v e) (M : Matroid (Fin e)) : Prop where
  connected : G.Connected
  ground : M.E = univ
  represented : BinaryMatroids.Represents (ratInc G) M.dual

private theorem Model.isLive {G : Graph v e} {M} (h : Model G M) (i : Fin e) :
    live G i ↔ M.IsNonloop i :=
  (cographic_indep (G.head i) h.connected h.ground h.represented _).symm.trans Matroid.indep_singleton

private theorem Model.same {G : Graph v e} {M} (h : Model G M) (i j : Fin e) :
    parallel G i j ↔ M.IsNonloop i ∧ M.closure {i} = M.closure {j} := by
  rw [parallel,h.isLive,h.isLive,← cographic_indep (G.head i) h.connected h.ground h.represented]
  constructor
  · rintro ⟨hi,hj,hp⟩; exact ⟨hi,(hi.closure_eq_closure_iff_eq_or_dep hj).mpr hp⟩
  · rintro ⟨hi,he⟩
    have hj := hi.isNonloop_of_mem_closure (he ▸ M.mem_closure_self i (h.ground ▸ mem_univ _))
    exact ⟨hi,hj,(hi.closure_eq_closure_iff_eq_or_dep hj).mp he⟩

private theorem Model.rep_eq {G : Graph v e} {M} (h : Model G M) {i j} (hr : parallel G i j) :
    rep G i = rep G j := by
  have hi := (h.same i j).mp hr
  have hj := (h.isLive j).mp hr.2.1
  have ai := (h.same ..).mp (rep_related hr.1)
  have aj := (h.same ..).mp (rep_related hr.2.1)
  exact le_antisymm (rep_le ((h.same ..).mpr ⟨hi.1,hi.2.trans aj.2⟩))
    (rep_le ((h.same ..).mpr ⟨hj,hi.2.symm.trans ai.2⟩))

private theorem Model.fixed {G : Graph v e} {M} (h : Model G M) {j} (hj : j ∈ representatives G) :
    live G j ∧ rep G j = j := by
  obtain ⟨i,hi,rfl⟩ := hj
  exact ⟨(rep_related hi).2.1,(h.rep_eq (rep_related hi)).symm⟩

private theorem Model.classes {G : Graph v e} {M} (h : Model G M) :
    (∀ i, cls G i = none ↔ M.IsLoop i) ∧ (∀ j : representatives G, cls G j = some j) ∧
    ∀ i j, cls G i ≠ none → (cls G i = cls G j ↔ i = j ∨ M.IsCircuit {i,j}) := by
  have ne (i : Fin e) : ¬ live G i ↔ M.IsLoop i := by
    rw [h.isLive,Matroid.isNonloop_iff_mem_compl_loops]
    simp only [h.ground,mem_sdiff,mem_univ,true_and,not_not]
    rfl
  refine ⟨fun i ↦ by by_cases hi : live G i <;> simp [cls,hi,← ne],?_,?_⟩
  · intro j
    obtain ⟨hj,hf⟩ := h.fixed j.property
    exact (dif_pos hj).trans (congrArg some (Subtype.ext hf))
  · intro i j hn
    have hi : live G i := Classical.byContradiction (fun hh ↦ hn (by simp [cls,hh]))
    rw [parallel_closure ((h.isLive i).mp hi)]
    by_cases hj : live G j
    · constructor
      · intro hh
        have eq : rep G i = rep G j := by simpa [cls,hi,hj,Subtype.ext_iff] using hh
        have a := ((h.same ..).mp (rep_related hi)).2
        have b := ((h.same ..).mp (rep_related hj)).2
        rw [← eq,← a] at b
        exact b.symm
      · intro eq
        have hh := h.rep_eq ((h.same ..).mpr ⟨(h.isLive i).mp hi,eq⟩)
        simp [cls,hi,hj,Subtype.ext_iff,hh]
    · simp only [cls,dif_pos hi,dif_neg hj,reduceCtorEq,false_iff]
      intro eq
      exact hj (((h.same ..).mpr ⟨(h.isLive i).mp hi,eq⟩).2.1)

/-- Replacing each representative by a parallel element preserves the ranks and
cardinalities of both shores of every separation. -/
private theorem connected_transversal {M : Matroid (Fin e)} (hE : M.E = univ)
    {A B : Set (Fin e)} (f : Fin e → Fin e) (hf : A.InjOn f) (onto : f '' A = B)
    (par : ∀ i ∈ A, M.closure {i} = M.closure {f i}) (hc : BinaryMatroids.KConnected 3 (M.restrict B)) :
    BinaryMatroids.KConnected 3 (M.restrict A) := by
  have closure (X : Set (Fin e)) (hx : X ⊆ A) : M.closure X = M.closure (f '' X) := by
    apply subset_antisymm <;> apply M.closure_subset_closure_of_subset_closure
    · intro i hi
      have hm := M.mem_closure_self i (hE ▸ mem_univ _)
      rw [par i (hx hi)] at hm
      exact M.closure_subset_closure (singleton_subset_iff.mpr (mem_image_of_mem f hi)) hm
    · rintro _ ⟨i,hi,rfl⟩
      have hm := M.mem_closure_self (f i) (hE ▸ mem_univ _)
      rw [← par i (hx hi)] at hm
      exact M.closure_subset_closure (singleton_subset_iff.mpr hi) hm
  have rank (X : Set (Fin e)) (hx : X ⊆ A) :
      BinaryMatroids.rank (M.restrict B) (f '' X) = BinaryMatroids.rank (M.restrict A) X := by
    have hy : f '' X ⊆ B := onto ▸ image_mono hx
    rw [BinaryMatroids.rank,BinaryMatroids.rank,M.restrict_eRk_eq hy,M.restrict_eRk_eq hx,
      ← M.eRk_closure_eq X,closure X hx,M.eRk_closure_eq]
  rintro j hj X ⟨hX,ha,hb,hr⟩
  change X ⊆ A at hX
  have diff : B \ f '' X = f '' (A \ X) := by rw [← onto,hf.image_sdiff_subset hX]
  apply hc j hj (f '' X)
  refine ⟨onto ▸ image_mono hX,?_,?_,?_⟩
  · rwa [(hf.mono hX).ncard_image]
  · change j ≤ (B \ f '' X).ncard
    rwa [diff,(hf.mono sdiff_subset).ncard_image]
  · change BinaryMatroids.rank (M.restrict B) (f '' X) + BinaryMatroids.rank (M.restrict B) (B \ f '' X) -
      BinaryMatroids.rank (M.restrict B) B < j
    have entire := rank A Subset.rfl
    rw [onto] at entire
    rwa [diff,rank X hX,rank _ sdiff_subset,entire]

private theorem Model.transversal {G : Graph v e} {M} (h : Model G M) (good : GoodSimplification M) :
    4 ≤ (representatives G).ncard ∧ BinaryMatroids.KConnected 3 (M.restrict (representatives G)) := by
  classical
  obtain ⟨S,_,hs,hc,hn,hu⟩ := good
  let A := representatives G
  have existsRep (i : Fin e) (hi : live G i) : ∃! j, j ∈ S ∧ parallel G i j := by
    have he := ((h.isLive i).mp hi)
    simpa only [h.same,he,true_and,← parallel_closure he] using hu i (h.ground ▸ mem_univ _) he.not_isLoop
  let f (i : Fin e) := if h : live G i then (existsRep i h).choose else i
  have spec (i) (hi : live G i) : f i ∈ S ∧ parallel G i (f i) := by
    rw [show f i = (existsRep i hi).choose from dif_pos hi]
    exact (existsRep i hi).choose_spec.1
  have inject : A.InjOn f := by
    intro i hi j hj eq
    obtain ⟨li,fi⟩ := h.fixed hi
    obtain ⟨lj,fj⟩ := h.fixed hj
    rw [← fi,← fj,h.rep_eq (spec i li).2,h.rep_eq (spec j lj).2,eq]
  have onto : f '' A = S := by
    ext j
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (spec i (h.fixed hi).1).1
    · intro hj
      have nl : M.IsNonloop j := Matroid.isNonloop_iff_mem_compl_loops.mpr ⟨h.ground ▸ mem_univ _,hn j hj⟩
      have lj := (h.isLive j).mpr nl
      let a := rep G j
      have ha : a ∈ A := ⟨j,lj,rfl⟩
      have la := (h.fixed ha).1
      refine ⟨a,ha,(existsRep a la).unique (spec a la) ⟨hj,?_⟩⟩
      exact (h.same ..).mpr ⟨(h.isLive a).mp la,((h.same ..).mp (rep_related lj)).2.symm⟩
  refine ⟨?_,connected_transversal h.ground f inject onto
    (fun i hi ↦ ((h.same ..).mp (spec i (h.fixed hi).1).2).2) hc⟩
  rwa [← onto,inject.ncard_image] at hs

private def side (G : Graph v e) (S : Set (Fin e)) (i : Fin e) : Set (Fin v) :=
  {w | G.joined Sᶜ (G.head i) w}

private theorem side_cut {G : Graph v e} {M} (h : Model G M) {S} (hc : M.IsCircuit S) {i} (hi : i ∈ S) :
    cut G (side G S i) = S := by
  obtain ⟨B,he⟩ := cographic_circuit_cut (G.head i) h.connected h.ground h.represented hc
  have hh : G.head i ∈ side G S i := .refl _
  have ht : G.tail i ∉ side G S i := by
    intro hj
    apply (show i ∈ cut G B from he ▸ hi)
    exact (joined_same_side (G := G) he.le disjoint_compl_left hj).symm
  have crosses : i ∈ cut G (side G S i) := fun hp ↦ ht (hp.mpr hh)
  have sub : cut G (side G S i) ⊆ S := by
    intro k hk
    by_contra no
    have link : G.joined Sᶜ (G.tail k) (G.head k) := .rel _ _ ⟨k,no,rfl,rfl⟩
    exact hk ⟨fun p ↦ .trans _ _ _ p link,fun p ↦ .trans _ _ _ p (.symm _ _ link)⟩
  exact hc.eq_of_dep_subset ((cographic_dep_iff_cut (G.head i) h.connected h.ground h.represented _).mpr
    ⟨_,⟨i,crosses⟩,Subset.rfl⟩) sub

open scoped Classical in
noncomputable def rev (G : Graph v e) (i : Fin e) : Bool :=
  decide (live G i ∧ i ≠ rep G i ∧ G.head (rep G i) ∈ side G {i,rep G i} i)

open scoped Classical in
private noncomputable def potential (G : Graph v e) (S : Set (Fin e)) (i : Fin e) (v : Fin v) : ℤ :=
  if v ∈ side G S i then 1 else 0

open scoped Classical in
private theorem potential_on {G : Graph v e} {M} (h : Model G M) {S} (hc : M.IsCircuit S) {i} (hi : i ∈ S) :
    gradient G (potential G S i) i = 1 ∧ (∀ k ∉ S, gradient G (potential G S i) k = 0) ∧
      ∀ k ∈ S, gradient G (potential G S i) k = (if G.head k ∈ side G S i then 1 else -1) := by
  classical
  have he := side_cut h hc hi
  have cross (k) (hk : k ∈ S) : ¬ (G.tail k ∈ side G S i ↔ G.head k ∈ side G S i) :=
    (show k ∈ cut G (side G S i) by rwa [he])
  have hh : G.head i ∈ side G S i := .refl _
  refine ⟨by simp [potential,gradient,hh,show G.tail i ∉ side G S i from fun ht ↦
    cross _ hi (iff_of_true ht hh)],?_,?_⟩
  · intro k hk
    have hf := Classical.not_not.mp (show ¬ k ∈ cut G (side G S i) by rwa [he])
    simp [gradient,potential,hf]
  · intro k hk
    have hn := cross k hk
    by_cases a : G.head k ∈ side G S i <;> by_cases b : G.tail k ∈ side G S i <;>
      simp_all [gradient,potential]

private theorem Model.transfer {G : Graph v e} {M} (h : Model G M) (i : Fin e) :
    ∃ p : Fin v → ℤ, ∀ k, gradient G p k = (if i = k then 1 else 0) -
      (if ((cls G i).map Subtype.val) = some k then signed (rev G i) 1 else 0) := by
  classical
  by_cases hi : live G i
  · by_cases eq : i = rep G i
    · exact ⟨0,fun k ↦ by simp [gradient,cls,hi,rev,← eq,signed]⟩
    have hc := ((h.same ..).mp (rep_related hi)).2
    have cir := (((h.isLive i).mp hi).closure_eq_closure_iff_isCircuit_of_ne eq).mp hc
    obtain ⟨one,off,on⟩ := potential_on h cir (show i ∈ ({i,rep G i} : Set (Fin e)) by simp)
    refine ⟨potential G {i,rep G i} i,fun k ↦ ?_⟩
    by_cases ik : i = k
    · subst k; simp [cls,hi,one,Ne.symm eq]
    · by_cases jk : rep G i = k
      · subst k
        have val := on (rep G i) (by simp)
        by_cases hh : G.head (rep G i) ∈ side G {i,rep G i} i <;> simp [cls,hi,rev,eq,val,hh,signed]
      · have hz := off k (by simp [Ne.symm ik,Ne.symm jk])
        simp [cls,hi,hz,ik,jk]
  · have loop := (h.classes.1 i).mp (by simp [cls,hi])
    obtain ⟨one,off,_⟩ := potential_on h loop.isCircuit (mem_singleton i)
    refine ⟨potential G {i} i,fun k ↦ ?_⟩
    by_cases ik : i = k
    · subst k; simp [cls,hi,one]
    · simp [cls,hi,ik,off k (by simpa using Ne.symm ik)]

/-- A fixed, ordered core. Its labels, endpoints and signs are determined by
singleton and pair deletions in the given graph and minimum original IDs. -/
noncomputable def core (b : Bag) (G : Graph v b.edges) : Core b :=
  contractedCore b G (representatives G) (cls G) (rev G)

theorem core_models {b : Bag} {G : Graph v b.edges} (he : b.rep = .cographic v G) (hc : G.Connected)
    {M : Matroid (Fin b.edges)} (hrep : b.represents M) (hg : GoodSimplification M) :
    (core b G).models := by
  classical
  let S := representatives G
  have h : Model G M := ⟨hc,hrep.1,by simpa [Bag.represents,he] using hrep.2⟩
  obtain ⟨size,conn⟩ := h.transversal hg
  obtain ⟨j,hj⟩ := (Set.ncard_pos S.toFinite).mp (show 0 < S.ncard from lt_of_lt_of_le (by decide : 0 < 4) size)
  let u := G.tail j
  obtain ⟨N,hn,hr,eq⟩ := quotient_represents u hc h.ground h.represented S
  have geom := graph_three_vertices (quotientVertex G S u) (quotient_connected hc S) hn hr
    (connected_of_embedding (keptEdge S) (eq ▸ conn)) size
  obtain ⟨hnone,fix,par⟩ := h.classes
  choose p hp using h.transfer
  refine ⟨by simp [Bag.isCographic,he],geom.1,geom.2.1,geom.2.2,?_,?_,contractedCore_lattice he _ _ p hp⟩
  · intro j
    let k := (sortedIndex S).symm j
    refine ⟨k.val,?_⟩
    change (cls G k.val).map (sortedIndex S) = some j
    rw [fix,Option.map_some]; exact congrArg some ((sortedIndex S).apply_symm_apply j)
  · refine ⟨M,hrep,fun i ↦ ?_,?_⟩
    · change (cls G i).map (sortedIndex S) = none ↔ _
      simpa only [Option.map_eq_none_iff] using hnone i
    · intro i j hi
      have non : cls G i ≠ none := fun eq ↦ hi (by simp [core,contractedCore,eq])
      rw [← par i j non]
      change (cls G i).map (sortedIndex S) = (cls G j).map (sortedIndex S) ↔ _
      cases cls G i <;> cases cls G j <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,
        (sortedIndex S).injective.eq_iff,reduceCtorEq,iff_self]

end Canonical

/-! ### Uniform arithmetic queries on finite indexed tables

Each query below is compiled by the charged IntegerTape finite-grid evaluator.
Counting binds an index of the common finite universe, and lookup uses the
row-major tape address of the supplied row and column. -/

namespace Query

open TapeData.Uniform
open RationalSolve.Uniform (Rate)

structure World (n : ℕ) where
  mem : ℕ → Matrix (Fin n) (Fin n) ℚ
  val : ℕ → ℚ

/-- Pad an out-of-range or nonintegral lookup with zero. The position preceding
a rational key is obtained by counting the indices strictly below that key. -/
noncomputable def rank (n : ℕ) (q : ℚ) : ℕ := count (fun i : Fin n ↦ (i.val : ℚ) < q)

private theorem rank_index {n} (i : Fin n) : rank n (i.val : ℚ) = i.val := by
  classical
  unfold rank count
  simpa only [Nat.cast_lt, min_eq_right i.isLt.le] using (Fin.card_filter_val_lt (n := n) (m := i.val))

noncomputable def address {n} (hn : 0 < n) (q : ℚ) : Fin n :=
  if h : rank n q < n then ⟨rank n q,h⟩ else ⟨0,hn⟩

private theorem address_index {n} (hn : 0 < n) (i : Fin n) : address hn (i.val : ℚ) = i := by
  apply Fin.ext
  simp [address,rank_index,i.isLt]

noncomputable def lookup {n} (a : Matrix (Fin n) (Fin n) ℚ) (r c : ℚ) : ℚ :=
  if hn : 0 < n then
    let i := address hn r
    let j := address hn c
    if (i.val : ℚ) = r ∧ (j.val : ℚ) = c then a i j else 0
  else 0

theorem lookup_at {n} (a : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    lookup a (i.val : ℚ) (j.val : ℚ) = a i j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  simp [lookup,hn,address_index]

private theorem rank_scalar {α} {G : Context α} {f : α → ℚ} (h : Scalar G f) :
    Scalar G (fun x ↦ (rank (G.par x).rows (f x) : ℚ)) := by
  apply computes_count .row
  intro reg
  exact tests_lt (index_scalar G .row reg) (h.indexed .row reg)

private theorem scalar_choose {α} {G : Context α} {P : α → Prop} [∀ x, Decidable (P x)] {f g : α → ℚ}
    (h : Tests G P) (hf : Scalar G f) (hg : Scalar G g) : Scalar G (fun x ↦ if P x then f x else g x) := by
  apply scalar_congr (scalar_if .eq h (scalar_const G .one) hf hg)
  intro x
  by_cases h : P x <;> simp [TapeData.Uniform.indicator,RationalTape.Test.value,RationalTape.Literal.value,h]

private theorem address_scalar {α} {G : Context α} (hn : ∀ x, 0 < (G.par x).rows)
    {f : α → ℚ} (h : Scalar G f) : Scalar G (fun x ↦ ((address (hn x) (f x)).val : ℚ)) := by
  let u : α → ℚ := fun x ↦ (rank (G.par x).rows (f x) : ℚ)
  have hu : Scalar G u := rank_scalar h
  apply scalar_congr (scalar_if .lt hu (scalar_dim G .row) hu (scalar_const G .zero))
  intro x
  by_cases hh : rank (G.par x).rows (f x) < (G.par x).rows <;>
    simp [u,address,hh,RationalTape.Test.value,RationalTape.Literal.value]

set_option maxHeartbeats 1000000 in
private theorem lookup_scalar {α} {G : Context α} (pos : ∀ x, 0 < (G.par x).rows)
    {a : (x : α) → Grid (G.par x) .row .row} (ha : Computes G a)
    {r c : α → ℚ} (hr : Scalar G r) (hc : Scalar G c) :
    Scalar G (fun x ↦ lookup (a x) (r x) (c x)) := by
  let i x := address (pos x) (r x)
  let j x := address (pos x) (c x)
  have hi := address_scalar pos hr
  have hj := address_scalar pos hc
  have entry := computes_entry (G := G) (a := .row) (b := .row) (i := i) (j := j) ha hi hj
  have test := tests_and (tests_eq hi hr) (tests_eq hj hc)
  apply scalar_congr (scalar_choose test entry (scalar_const G .zero))
  intro x; simp [lookup,pos x,i,j,RationalTape.Literal.value]

/-- Program parameters can designate several read-only tables and rational
scalars. Only a finite number of them occur in an individual query. -/
structure Known {α : Type} (G : Context α) (W : (x : α) → World (G.par x).rows) : Prop where
  pos : ∀ x, 0 < (G.par x).rows
  read (k : ℕ) : Computes (a := .row) (b := .row) G (fun x ↦ (W x).mem k)
  reg (k : ℕ) : Scalar G (fun x ↦ (W x).val k)

private theorem Known.indexed {α G W} (H : @Known α G W) (d : Axis) (idx : ℕ) :
    Known (indexed G d idx) (fun t ↦ W t.x) :=
  ⟨fun t ↦ H.pos t.x,fun k ↦ (H.read k).indexed d idx,fun k ↦ (H.reg k).indexed d idx⟩

private def grow {n} (r : Fin n → Fin n → Prop) (A : Set (Fin n)) : Set (Fin n) :=
  A ∪ {w | ∃ u ∈ A, r u w}

private def layer {n} (r : Fin n → Fin n → Prop) (u : Fin n) : ℕ → Set (Fin n)
  | 0 => {u}
  | k+1 => grow r (layer r u k)

private theorem layer_fixed {n} (r : Fin n → Fin n → Prop) (u : Fin n) :
    layer r u n = grow r (layer r u n) := by
  have step (k) : layer r u k = layer r u (k+1) ∨ k < (layer r u k).ncard := by
    induction k with
    | zero => right; simp [layer]
    | succ k ih =>
      by_cases he : layer r u k = layer r u (k+1)
      · exact .inl (congrArg (grow r) he)
      · have le := ih.resolve_left he
        have sub : layer r u k ⊆ layer r u (k+1) := fun _ h ↦ Or.inl h
        have lt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne sub he)
        exact .inr (by omega)
  have le : (layer r u n).ncard ≤ n := by simpa using Set.ncard_le_ncard (subset_univ (layer r u n))
  exact (step n).resolve_right (by omega)

private theorem layer_iff {n} (r : Fin n → Fin n → Prop) (u w : Fin n) :
    w ∈ layer r u n ↔ Relation.ReflTransGen r u w := by
  constructor
  · have go (k w) (h : w ∈ layer r u k) : Relation.ReflTransGen r u w := by
      induction k generalizing w with
      | zero => obtain rfl := mem_singleton_iff.mp h; exact .refl
      | succ k ih =>
        rcases h with h | ⟨v,hv,he⟩
        · exact ih w h
        · exact (ih v hv).tail he
    exact go n w
  · intro h
    induction h with
    | refl =>
      have hh (k) : u ∈ layer r u k := by induction k with
                                          | zero => rfl
                                          | succ k ih => exact Or.inl ih
      exact hh n
    | tail _ he ih =>
      rw [layer_fixed]
      exact Or.inr ⟨_,ih,he⟩

private noncomputable def mask {n} (R : Fin n → Fin n → Prop) : Matrix (Fin n) (Fin n) ℚ :=
  .of fun i j ↦ TapeData.Uniform.indicator (R i j)

set_option maxHeartbeats 1500000 in
private theorem closure_computes {α} {G : Context α} {r : (x : α) → Fin (G.par x).rows → Fin (G.par x).rows → Prop}
    (edges : Computes (a := .row) (b := .row) G (fun x ↦ mask (r x))) :
    Computes (a := .row) (b := .row) G (fun x ↦ mask (Relation.ReflTransGen (r x))) := by
  let S : (x : α) → ℕ → Grid (G.par x) .row .row := fun x k ↦ mask (fun u v ↦ v ∈ layer (r x) u k)
  have size (x k i j) : RationalTape.ratSize (S x k i j) ≤ 3 := by
    change RationalTape.ratSize (TapeData.Uniform.indicator _) ≤ 3
    unfold TapeData.Uniform.indicator; split <;> decide
  have C : Computes G (fun x ↦ S x (G.par x).rows) := by
    apply computes_iterate .row S ⟨3,fun x t _ i j ↦ size x t i j⟩
    · apply computes_grid
      intro ri rj
      apply scalar_congr (tests_eq (point_j G .row .row ri rj) (point_i G .row .row ri rj))
      intro t
      change TapeData.Uniform.indicator (_ = _) = TapeData.Uniform.indicator (_ ∈ layer _ _ 0)
      simp [layer,Fin.ext_iff]
    · intro acc idx
      let H := stageCtx G .row S acc idx
      have prev := stage_value G .row S acc idx ⟨3,fun t i j ↦ size t.x t.i.val i j⟩
      apply computes_grid
      intro ri rj
      let P := pointed H .row .row ri rj
      have ix := point_i H .row .row ri rj
      have jx := point_j H .row .row ri rj
      have prior := prev.point .row .row ri rj
      have arc := (edges.stage .row S acc idx).point .row .row ri rj
      have old : Tests P (fun t ↦ t.j ∈ layer (r t.x.x) t.i t.x.i.val) :=
        computes_entry (G := P) (a := .row) (b := .row) (i := Point.i) (j := Point.j) prior ix jx
      have fresh : Tests P (fun t ↦ ∃ v, v ∈ layer (r t.x.x) t.i t.x.i.val ∧ r t.x.x v t.j) := by
        apply tests_exists .row
        intro reg
        let E := indexed P .row reg
        have v := index_scalar P .row reg
        exact tests_and (computes_entry (G := E) (a := .row) (b := .row) (i := fun t ↦ t.x.i) (j := Cursor.i)
          (prior.indexed .row reg) (ix.indexed .row reg) v)
          (computes_entry (G := E) (a := .row) (b := .row) (i := Cursor.i) (j := fun t ↦ t.x.j)
            (arc.indexed .row reg) v (jx.indexed .row reg))
      exact tests_or old fresh
  apply C.congr
  intro x
  ext i j
  exact congrArg TapeData.Uniform.indicator (propext (layer_iff (r x) i j))

open scoped Classical in
/-- Iteration may keep arbitrary entries of a previously computed table and
any ordinal in the finite universe. The resulting cell-size bound is independent
of the number of iterations, including when the update uses multiplication. -/
private noncomputable def limit {n} (palette : Matrix (Fin n) (Fin n) ℚ) (v : ℚ) : ℚ :=
  if (∃ i j, palette i j = v) ∨ (∃ i : Fin n, (i.val : ℚ) = v) then v else 0

private theorem limit_index {n} (p : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    limit p (i.val : ℚ) = i.val := if_pos (Or.inr ⟨_,rfl⟩)

private theorem limit_entry {n} (p : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    limit p (p i j) = p i j := if_pos (Or.inl ⟨_,_,rfl⟩)

set_option maxHeartbeats 1000000 in
private theorem limit_computes {α} {G : Context α} {p : (x : α) → Grid (G.par x) .row .row}
    (hp : Computes G p) {f : α → ℚ} (hf : Scalar G f) : Scalar G (fun x ↦ limit (p x) (f x)) := by
  classical
  have old : Tests G (fun x ↦ ∃ i j, p x i j = f x) := by
    apply tests_exists .row
    intro ri
    let I := indexed G .row ri
    apply tests_exists .row
    intro rj
    let J := indexed I .row rj
    exact tests_eq (computes_entry (G := J) (a := .row) (b := .row) (i := fun t ↦ t.x.i) (j := Cursor.i)
      ((hp.indexed .row ri).indexed .row rj) ((index_scalar G .row ri).indexed .row rj) (index_scalar I .row rj))
      ((hf.indexed .row ri).indexed .row rj)
  have small : Tests G (fun x ↦ ∃ i : Fin (G.par x).rows, (i.val : ℚ) = f x) := by
    apply tests_exists .row
    intro ri
    exact tests_eq (index_scalar G .row ri) (hf.indexed .row ri)
  exact scalar_choose (tests_or old small) hf (scalar_const G .zero)

private theorem limit_size {n} {p : Matrix (Fin n) (Fin n) ℚ} {B : ℕ}
    (h : ∀ i j, RationalTape.ratSize (p i j) ≤ B) (q : ℚ) :
    RationalTape.ratSize (limit p q) ≤ B + n.size + 2 := by
  unfold limit
  split
  next hh =>
    rcases hh with ⟨i,j,rfl⟩ | ⟨i,rfl⟩
    · have := h i j; omega
    · rw [TapeData.natSize]
      have := Nat.size_le_size i.isLt.le; omega
  next => rw [RationalTape.ratSize_zero]; omega

private theorem natural_scalar {α} (G : Context α) (n : ℕ) : Scalar G (fun _ ↦ (n : ℚ)) := by
  induction n with
  | zero => exact scalar_const G .zero
  | succ n ih => simpa only [Nat.cast_succ,RationalTape.Literal.value] using scalar_add ih (scalar_const G .one)

private theorem tests_nonzero {α} {G : Context α} {f : α → ℚ} (h : Scalar G f) :
    Tests G (fun x ↦ f x ≠ 0) := tests_not (tests_eq h (scalar_const G .zero))

/-! The input tape is used directly as the first row of the padded table.
All logical registers initially denote the input length. Register 0 is rebound
to the command index when compiling the two output columns. -/

def span (xs : List ℚ) := (xs.length+4)^8

private def params (xs : List ℚ) : Params :=
  ⟨span xs,1,RationalTape.entriesSize xs + span xs + 10⟩

theorem span_pos (xs : List ℚ) : 0 < span xs := pow_pos (by omega) _
private theorem span_long (xs : List ℚ) : 1080*(1+xs.length)^4 < span xs := by
  unfold span
  ring_nf
  omega

noncomputable def input (xs : List ℚ) : World (span xs) :=
  ⟨fun _ ↦ .of fun i j ↦ xs[i.val*span xs + j.val]?.getD 0,fun _ ↦ xs.length⟩

private def context : Context (List ℚ) where
  par := params
  lim := 10
  know xs v := (∀ a, v.mem (dimReg a) 0 = ((params xs).dim a : ℚ)) ∧
    (∀ j, v.mem 0 j = xs[j]?.getD 0) ∧ v.mem 9 0 = (xs.length : ℚ)
  keep := by
    rintro xs v w h ⟨hd,hv,hl⟩
    exact ⟨fun a ↦ by rw [h.mem _ (by cases a <;> decide)]; exact hd a,
      fun j ↦ by rw [h.mem 0 (by decide)]; exact hv j,by rw [h.mem 9 (by decide)]; exact hl⟩
  dims := fun h ↦ h.1
  reserved := by decide

private theorem value_size (xs : List ℚ) (j : ℕ) :
    RationalTape.ratSize (xs[j]?.getD 0) ≤ (params xs).space := by
  cases h : xs[j]? with
  | none => change RationalTape.ratSize 0 ≤ _; simp [RationalTape.ratSize_zero,Params.space,params]; omega
  | some q =>
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := RationalTape.ratSize) (List.mem_of_getElem? h))
    change RationalTape.ratSize q ≤ _
    dsimp [Params.space,params,RationalTape.entriesSize]; omega

private theorem input_known : Known context input := by
  refine ⟨span_pos,fun k ↦ ?_,fun k ↦ ?_⟩
  · apply computes_read (r := 0) ⟨Rate.arg,fun xs i j ↦ value_size xs _⟩
    exact fun xs v h i j ↦ h.2.1 _
  · apply computes_read (r := 9) (a := .unit) (b := .unit)
    · refine ⟨Rate.arg,fun xs _ _ ↦ ?_⟩
      change RationalTape.ratSize (xs.length : ℚ) ≤ (params xs).space
      rw [TapeData.natSize]
      have := (Nat.size_le).mpr (Nat.lt_two_pow_self (n := xs.length))
      dsimp [Params.space,params,RationalTape.entriesSize]
      omega
    · exact fun _ _ h ↦ (stored_scalar ..).mpr h.2.2

open TapeData (Data)
open RationalTape (ratSize)

/-- Preserves all input registers and earlier output columns. -/
private structure Keep (dst : ℕ) (v w : Data) : Prop where
  mem : ∀ j < 10, j ≠ dst → w.mem j = v.mem j
  out : w.out = v.out
  tags : w.tags = v.tags

private theorem Keep.know {dst v w xs} (h : Keep dst v w) (d : dst = 1 ∨ dst = 2)
    (ready : context.know xs v) : context.know xs w := by
  refine ⟨fun a ↦ ?_,fun j ↦ ?_,?_⟩
  · rw [h.mem _ (by cases a <;> decide) (by rcases d with rfl | rfl <;> cases a <;> decide)]
    exact ready.1 a
  · rw [h.mem 0 (by decide) (by omega)]; exact ready.2.1 j
  · rw [h.mem 9 (by decide) (by omega)]; exact ready.2.2

private theorem Keep.write_hi {dst v w} (h : Keep dst v w) (j : ℕ) (hj : 10 ≤ j) (k q) :
    Keep dst v (w.write j k q) :=
  ⟨fun a ha hn ↦ (Data.write_other w (by omega : a ≠ j) _ _).trans (h.mem a ha hn),h.out,h.tags⟩

private theorem Keep.write_dst {dst v w} (h : Keep dst v w) (k q) : Keep dst v (w.write dst k q) :=
  ⟨fun a ha hn ↦ (Data.write_other w hn _ _).trans (h.mem a ha hn),h.out,h.tags⟩

private theorem Keep.frame {dst v w z l} (h : Keep dst v w) (fr : TapeData.Uniform.Frame l w z) (hl : 10 ≤ l) :
    Keep dst v z :=
  ⟨fun a ha hn ↦ (fr.mem a (by omega)).trans (h.mem a ha hn),(congrArg Prod.fst fr.out).trans h.out,
    (congrArg Prod.snd fr.out).trans h.tags⟩

set_option maxHeartbeats 1500000 in
private theorem write_column (f : List ℚ → ℕ → ℚ)
    (uniform : ∀ idx, Scalar (indexed context .row idx) (fun t ↦ f t.x t.i.val)) (dst : ℕ) (hd : dst = 1 ∨ dst = 2) :
    ∃ (prog : RationalTape.Program) (q : Rate), RationalSolve.OracleFree prog ∧ ∀ xs v, context.know xs v →
      ∃ w, TapeData.Realizes (width q (params xs).space) (q.eval (params xs).time) prog v w ∧ Keep dst v w ∧
        ∀ i < span xs, w.mem dst i = f xs i := by
  let idx := 10
  obtain ⟨r,pg,q,F,run⟩ := (uniform idx).2 11 (by decide)
  obtain ⟨sz,size⟩ := (uniform idx).1
  let tmp := max 11 (r+1)
  let body := RationalTape.Code.seq pg (.seq (TapeData.cp tmp r) (TapeData.transfer false dst idx tmp))
  let B : Rate := 20+q+sz+Rate.arg
  let K : Rate := (5+(q+32+12*Rate.arg)*Rate.arg)+B
  refine ⟨TapeData.forCode idx (dimReg .row) body,K,by simp [body,F],?_⟩
  intro xs v rv
  let d := params xs
  let bit := width K d.space
  let dt := d.time
  let n := span xs
  have hcnt : v.mem (dimReg .row) 0 = (n : ℚ) := rv.1 .row
  have bd : n.size+2 ≤ bit := by
    have h := d.dim_size .row
    change n.size ≤ d.space at h
    dsimp [bit,K,B]; omega
  let I (k : ℕ) (u : Data) := Keep dst v u ∧ ∀ j < k, u.mem dst j = f xs j
  have base : Keep dst v v := ⟨fun _ _ _ ↦ rfl,rfl,rfl⟩
  obtain ⟨w,run',keep,arr⟩ := TapeData.realizes_for (B := bit) (T := q.eval dt+14+12*dt+2)
    (n := dimReg .row) (j := idx) (p := body) I (by decide) hcnt bd ⟨base.write_hi idx le_rfl ..,by simp⟩ (by
    intro i hi u hu index counter
    let x : Cursor context .row := ⟨xs,⟨i,hi⟩⟩
    have ready : (indexed context .row idx).know x u := ⟨hu.1.know hd rv,index⟩
    obtain ⟨z,rr,fr,ev⟩ := run x u ready
    have val : z.mem r 0 = f xs i := (stored_scalar ..).mp ev
    have vs : RationalTape.ratSize (z.mem r 0) ≤ bit := by
      rw [val]
      have hs := size x 0 0
      change RationalTape.ratSize (f xs i) ≤ width sz d.space at hs
      dsimp [bit,K,B]; omega
    let z' := z.write tmp 0 (z.mem r 0)
    have copy := TapeData.realizes_cp (B := bit) z tmp r vs
    have temp : 11 ≤ tmp := le_max_left ..
    have ne : dst ≠ idx := by dsimp [idx]; omega
    have pre : z'.mem idx 0 = (i : ℚ) := by
      rw [show z'.mem idx = z.mem idx from Data.write_other z (by dsimp [idx]; omega) ..,
        fr.mem idx (by decide),index]
    have cv := TapeData.realizes_transfer (B := bit) z' false dst idx tmp i ne (by omega)
      (by dsimp [idx]; omega) pre ((Nat.add_le_add_right (Nat.size_le_size hi.le) 2).trans bd)
      (by simpa [z'] using vs)
    let z'' := z'.write dst i (z.mem r 0)
    have ca : TapeData.Realizes bit (12*i+13) (TapeData.transfer false dst idx tmp) z' z'' := by
      simpa [z',z''] using cv
    have keep : Keep dst v z'' := (((hu.1.frame fr (by decide)).write_hi tmp (by omega) 0 (z.mem r 0)).write_dst i (z.mem r 0))
    have cost := rr.weaken (B' := bit) (by change width q d.space ≤ bit; dsimp [bit,K,B]; omega) le_rfl
    refine ⟨z'',(cost.seq (copy.seq ca)).mono ?_,?_,?_,keep.write_hi idx le_rfl ..,?_⟩
    · have hh : n ≤ dt := d.dim_time .row
      change _ ≤ q.eval dt+14+12*dt+2
      change (1+q.eval dt+(1+1+(12*i+13))) ≤ _
      omega
    · simp [z'',ne.symm,pre]
    · have hh : dimReg .row ≠ dst := by rcases hd with rfl | rfl <;> decide
      exact congrFun (keep.mem _ (by decide) hh) 0 |>.trans hcnt
    · intro j hj
      rw [Data.write_other _ ne]
      change (z'.write dst i (z.mem r 0)).mem dst j = _
      by_cases he : j = i
      · subst j; simp [val]
      · rw [Data.write_at_other _ _ he,Data.write_other _ (by omega : dst ≠ tmp),fr.mem dst (by omega)]
        exact hu.2 j (by omega))
  refine ⟨w,run'.mono ?_,keep,arr⟩
  have ht : n ≤ dt := d.dim_time .row
  have mul := Nat.mul_le_mul (Nat.le_refl (q.eval dt+20+12*dt)) ht
  change 5+(q.eval dt+14+12*dt+2+6)*n ≤ K.eval dt
  dsimp [K,B]
  have mul' := Nat.mul_le_mul (Nat.le_refl (q.eval dt+14+12*dt+2+6)) ht
  ring_nf at * <;> omega

open TapeData (lit arith bank)
open RationalSolve.Machine (Run)

private def configure : RationalTape.Program :=
  .seq (lit 6 .one) (.seq (lit 7 .one) (.seq (arith .add 8 7 7) (.seq (arith .add 8 8 8) (.seq (arith .add 5 9 8) (.seq (arith .mul 5 5 5) (.seq (arith .mul 5 5 5) (arith .mul 5 5 5)))))))

private theorem configure_spec (xs : List ℚ) (v : Data) (h0 : ∀ i, v.mem 0 i = xs[i]?.getD 0)
    (h9 : v.mem 9 0 = (xs.length : ℚ)) {B : ℕ} (hb : span xs + 4 ≤ B) :
    ∃ w, TapeData.Realizes B 15 configure v w ∧ context.know xs w ∧
      w.out = v.out ∧ w.tags = v.tags ∧ w.mem 4 = v.mem 4 := by
  have fits (k : ℕ) (hk : k ≤ span xs) : RationalTape.ratSize (k : ℚ) ≤ B := by
    rw [TapeData.natSize]
    have := (Nat.size_le).mpr (Nat.lt_two_pow_self (n := k)); omega
  let v1 := v.write 6 0 ((1 : ℕ) : ℚ)
  have h1 : TapeData.Realizes B 1 (lit 6 .one) v v1 := by
    exact TapeData.realizes_lit _ _ _ (fits 1 (by unfold span; ring_nf; omega))
  let v2 := v1.write 7 0 ((1 : ℕ) : ℚ)
  have h2 : TapeData.Realizes B 1 (lit 7 .one) v1 v2 := by
    exact TapeData.realizes_lit _ _ _ (fits 1 (by unfold span; ring_nf; omega))
  let v3 := v2.write 8 0 ((2 : ℕ) : ℚ)
  have h3 : TapeData.Realizes B 1 (arith .add 8 7 7) v2 v3 := by
    have eq : RationalTape.FieldOp.add.value (v2.mem 7 0) (v2.mem 7 0) = ((2 : ℕ) : ℚ) := by
      simp [v1,v2,h9,RationalTape.FieldOp.value] <;> ring
    have run := TapeData.realizes_arith (B := B) v2 .add 8 7 7 (by simp)
      (eq ▸ fits _ (by unfold span; ring_nf; omega))
    rwa [eq] at run
  let v4 := v3.write 8 0 ((4 : ℕ) : ℚ)
  have h4 : TapeData.Realizes B 1 (arith .add 8 8 8) v3 v4 := by
    have eq : RationalTape.FieldOp.add.value (v3.mem 8 0) (v3.mem 8 0) = ((4 : ℕ) : ℚ) := by
      simp [v1,v2,v3,h9,RationalTape.FieldOp.value] <;> ring
    have run := TapeData.realizes_arith (B := B) v3 .add 8 8 8 (by simp)
      (eq ▸ fits _ (by unfold span; ring_nf; omega))
    rwa [eq] at run
  let v5 := v4.write 5 0 (((xs.length+4) : ℕ) : ℚ)
  have h5 : TapeData.Realizes B 1 (arith .add 5 9 8) v4 v5 := by
    have eq : RationalTape.FieldOp.add.value (v4.mem 9 0) (v4.mem 8 0) = (((xs.length+4) : ℕ) : ℚ) := by
      simp [v1,v2,v3,v4,h9,RationalTape.FieldOp.value] <;> ring
    have run := TapeData.realizes_arith (B := B) v4 .add 5 9 8 (by simp)
      (eq ▸ fits _ (by unfold span; ring_nf; omega))
    rwa [eq] at run
  let v6 := v5.write 5 0 ((((xs.length+4)^2) : ℕ) : ℚ)
  have h6 : TapeData.Realizes B 1 (arith .mul 5 5 5) v5 v6 := by
    have eq : RationalTape.FieldOp.mul.value (v5.mem 5 0) (v5.mem 5 0) = ((((xs.length+4)^2) : ℕ) : ℚ) := by
      simp [v1,v2,v3,v4,v5,h9,RationalTape.FieldOp.value] <;> ring
    have run := TapeData.realizes_arith (B := B) v5 .mul 5 5 5 (by simp)
      (eq ▸ fits _ (by unfold span; ring_nf; omega))
    rwa [eq] at run
  let v7 := v6.write 5 0 ((((xs.length+4)^4) : ℕ) : ℚ)
  have h7 : TapeData.Realizes B 1 (arith .mul 5 5 5) v6 v7 := by
    have eq : RationalTape.FieldOp.mul.value (v6.mem 5 0) (v6.mem 5 0) = ((((xs.length+4)^4) : ℕ) : ℚ) := by
      simp [v1,v2,v3,v4,v5,v6,h9,RationalTape.FieldOp.value] <;> ring
    have run := TapeData.realizes_arith (B := B) v6 .mul 5 5 5 (by simp)
      (eq ▸ fits _ (by unfold span; ring_nf; omega))
    rwa [eq] at run
  let v8 := v7.write 5 0 ((((xs.length+4)^8) : ℕ) : ℚ)
  have h8 : TapeData.Realizes B 1 (arith .mul 5 5 5) v7 v8 := by
    have eq : RationalTape.FieldOp.mul.value (v7.mem 5 0) (v7.mem 5 0) = ((((xs.length+4)^8) : ℕ) : ℚ) := by
      simp [v1,v2,v3,v4,v5,v6,v7,h9,RationalTape.FieldOp.value] <;> ring
    have run := TapeData.realizes_arith (B := B) v7 .mul 5 5 5 (by simp)
      (eq ▸ fits _ (by unfold span; ring_nf; omega))
    rwa [eq] at run
  refine ⟨v8,h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8))))))),⟨?_,?_,?_⟩,rfl,rfl,?_⟩
  · intro a
    cases a <;> simp [v8,v7,v6,v5,v4,v3,v2,v1,params,Params.dim,dimReg,span]
  · simpa [v8,v7,v6,v5,v4,v3,v2,v1] using h0
  · simpa [v8,v7,v6,v5,v4,v3,v2,v1] using h9
  · simp [v8,v7,v6,v5,v4,v3,v2,v1]

private abbrev start (xs : List ℚ) := IntegerTape.initial [xs.length] [xs]

private def prepare : RationalTape.Program := .seq (.op (.literal 5 .zero)) (.seq (.op (.literal 6 .one))
  (.seq (TapeData.readDim 9 0) configure))

private theorem prepare_free : RationalSolve.OracleFree prepare := by repeat constructor

set_option maxHeartbeats 1000000 in
private theorem prepare_run (xs : List ℚ) {B : ℕ} (hb : span xs + 4 ≤ B) :
    ∃ v z, Run B (6*xs.length+25) prepare (start xs) z ∧ TapeData.Represents v z ∧
      context.know xs v ∧ v.out = [] ∧ v.tags = [] ∧ v.mem 4 0 = 0 := by
  let s := start xs
  let v : Data := ⟨fun j ↦ (s.rat (bank j)).cell,[],[]⟩
  let s' := (s.putRat 5 0).putRat 6 1
  have repr : TapeData.Represents v s' := by
    constructor
    · intro j
      have h5 : bank j ≠ 5 := by unfold bank; split <;> omega
      have h6 : bank j ≠ 6 := by unfold bank; split <;> omega
      simp only [s',RationalTape.Store.putRat,Function.update_of_ne h5,Function.update_of_ne h6]; rfl
    · simp [s',RationalSolve.Machine.read,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
    · simp [s',RationalSolve.Machine.read,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
    · rfl
    · rfl
  have run0 := RationalSolve.Machine.run_lit (B := B) s 5 (v := .zero) (by change RationalTape.ratSize 0 ≤ B; rw [RationalTape.ratSize_zero]; omega)
  have run1 := RationalSolve.Machine.run_lit (B := B) (s.putRat 5 0) 6 (v := .one) (by change RationalTape.ratSize 1 ≤ B; rw [RationalTape.ratSize_one]; omega)
  have len : xs.length.size+2 ≤ B := by
    have := (Nat.size_le).mpr (Nat.lt_two_pow_self (n := xs.length))
    have : xs.length ≤ span xs := by unfold span; ring_nf; omega
    omega
  obtain ⟨u,rd,hv,_⟩ := TapeData.readDim_spec 9 0 xs.length v s' repr
    (by intro j; simp [s',s,start,IntegerTape.initial,RationalTape.initial,RationalTape.Store.putRat]) len
  obtain ⟨w,cc,ctx,ho,ht,h4⟩ := configure_spec xs (v.write 9 0 xs.length)
    (by intro j; simp [v,s,start,IntegerTape.initial,RationalTape.initial,bank]) (by simp) hb
  obtain ⟨z,rr,hz⟩ := cc u hv
  refine ⟨w,z,(run0.seq (run1.seq (rd.seq rr))).mono (by omega),hz,ctx,ho,ht,?_⟩
  rw [h4]
  rfl

private theorem budget (q : Rate) : ∃ C d : ℕ, ∀ xs : List ℚ,
    let b := C*(1+RationalTape.entriesSize xs)^d
    q.eval (params xs).time ≤ b ∧ width q (params xs).space ≤ b ∧
    (params xs).space ≤ b ∧ span xs+4 ≤ b := by
  obtain ⟨ct,dt,work⟩ := q.majorant
  obtain ⟨cb,bits⟩ := width_bound q
  let m := 8*(dt+1)
  let a : ℕ := 4^8+10
  refine ⟨ct*a^dt+cb*(3*a+20)+(3*a+20),m,?_⟩
  intro xs
  let s := 1+RationalTape.entriesSize xs
  have one : 1 ≤ s := by dsimp [s]; omega
  have mpos : 8 ≤ m := by dsimp [m]; omega
  have power (i : ℕ) (hi : i ≤ m) : s^i ≤ s^m := Nat.pow_le_pow_right one hi
  have base : xs.length+4 ≤ 4*s := by dsimp [s,RationalTape.entriesSize]; omega
  have dim : span xs ≤ 4^8*s^8 := by simpa only [span,Nat.mul_pow] using Nat.pow_le_pow_left base 8
  have eight : 1 ≤ s^8 := Nat.one_le_pow _ _ one
  have e₁ : s ≤ s^8 := by simpa using Nat.pow_le_pow_right one (by decide : 1 ≤ 8)
  have dimT : (params xs).time+1 ≤ a*s^8 := by dsimp [params,Params.time,a]; norm_num at dim; omega
  have log := (Nat.size_le).mpr (Nat.lt_two_pow_self (n := span xs+1+2))
  have space : (params xs).space+1 ≤ (3*a+20)*s^m := by
    have mult := Nat.mul_le_mul_left (3*a+20) (power 8 mpos)
    have room : (params xs).space+1 ≤ (3*a+20)*s^8 := by
      change RationalTape.entriesSize xs+span xs+10+(span xs+1+2).size+1+1 ≤ _
      change 1+RationalTape.entriesSize xs ≤ s^8 at e₁
      dsimp [a]; norm_num at * <;> omega
    exact room.trans mult
  have time := (work (params xs).time).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left dimT dt))
  rw [Nat.mul_pow,← Nat.pow_mul] at time
  have tm := Nat.mul_le_mul_left (ct*a^dt) (power (8*dt) (by dsimp [m]; omega))
  have bw := (bits (params xs).space).trans (Nat.mul_le_mul_left cb space)
  let C := ct*a^dt+cb*(3*a+20)+(3*a+20)
  change _ ≤ C*s^m ∧ _ ≤ C*s^m ∧ _ ≤ C*s^m ∧ _ ≤ C*s^m
  dsimp only [C]
  simp only [Nat.add_mul,Nat.mul_assoc] at tm bw ⊢
  have vs : span xs+4 ≤ (params xs).space := by dsimp [params,Params.space]; omega
  omega

private theorem initial_fits (xs : List ℚ) {B} (hb : (params xs).space ≤ B) : RationalTape.Fits (start xs) B := by
  refine ⟨fun j k ↦ ?_,by simp [start,IntegerTape.initial,RationalTape.initial]⟩
  cases j with
  | zero => exact (value_size xs k).trans hb
  | succ j =>
    change RationalTape.ratSize 0 ≤ B
    rw [RationalTape.ratSize_zero]; dsimp [params,Params.space] at hb; omega

/-- Compiles two pointwise output queries. Their first columns appear on tapes
1 and 2 with both heads at the origin. The missing-tag code is supplied by the
first query itself. -/
private theorem uniform_columns (tag value : List ℚ → ℕ → ℚ)
    (hTag : ∀ idx, Scalar (indexed context .row idx) (fun t ↦ tag t.x t.i.val))
    (hValue : ∀ idx, Scalar (indexed context .row idx) (fun t ↦ value t.x t.i.val)) :
    ∃ (g : IntegerTape.Program) (C d : ℕ), IntegerTape.OracleFree g ∧ ∀ xs : List ℚ,
      let b := C*(1+RationalTape.entriesSize xs)^d
      ∃ t z, IntegerTape.Executes g (start xs) t z ∧ IntegerTape.Within (start xs) t b b ∧
        span xs ≤ b ∧ (z.rat 1).pos = 0 ∧ (z.rat 2).pos = 0 ∧ (z.rat 3).pos = 0 ∧
        (z.rat 4).read = 0 ∧ (z.rat 5).read = -1 ∧ z.tagRev = [] ∧ z.outputRev = [] ∧
        ∀ i < span xs, (z.rat 1).cell i = tag xs i ∧ (z.rat 2).cell i = value xs i := by
  obtain ⟨pg,q,fg,rt⟩ := write_column tag hTag 1 (Or.inl rfl)
  obtain ⟨ph,w,fh,rv⟩ := write_column value hValue 2 (Or.inr rfl)
  let literal : RationalTape.Program := .op (.literal 5 .negOne)
  let gen := RationalTape.Code.seq prepare (.seq pg (.seq ph literal))
  let total : Rate := 40+6*Rate.arg+q+w
  obtain ⟨C,d,cost⟩ := budget total
  have free : RationalSolve.OracleFree gen := ⟨prepare_free,fg,fh,rfl⟩
  refine ⟨IntegerTape.liftTape gen,C,d,(IntegerTape.lift.2 gen free).1,?_⟩
  intro xs
  let B := C*(1+RationalTape.entriesSize xs)^d
  obtain ⟨ops,bits,hs,hn⟩ := cost xs
  obtain ⟨v,z,prep,hz,ctx,vo,vt,h4⟩ := prepare_run xs hn
  obtain ⟨u,ra,ka,A⟩ := rt xs v ctx
  obtain ⟨u',rb,kb,P⟩ := rv xs u (ka.know (Or.inl rfl) ctx)
  have ba : width q (params xs).space ≤ B := by change width total (params xs).space ≤ B at bits; dsimp [total] at bits; omega
  have bb : width w (params xs).space ≤ B := by change width total (params xs).space ≤ B at bits; dsimp [total] at bits; omega
  obtain ⟨za,ha,hza⟩ := ra z hz
  obtain ⟨zb,hb,hzb⟩ := rb za hza
  let final := zb.putRat 5 (-1)
  have litRun := RationalSolve.Machine.run_lit (B := B) zb 5 (v := .negOne) (by
    change RationalTape.ratSize (-1) ≤ B; have : RationalTape.ratSize (-1) = 3 := rfl; omega)
  have rr : Run B B gen (start xs) final := (prep.seq ((ha.widen ba).seq ((hb.widen bb).seq litRun))).mono (by
    have room : xs.length ≤ (params xs).time := by
      dsimp [params,Params.time,span]; ring_nf; omega
    change total.eval (params xs).time ≤ B at ops
    dsimp [total] at ops; omega)
  let f : RationalTape.Word → Bool := fun _ ↦ false
  obtain ⟨t,r,le,_,hw⟩ := rr f
  refine ⟨t.map IntegerTape.Event.base,final,((IntegerTape.lift.2 gen free).2 f ..).mpr ((IntegerTape.lift.1 f gen ..).mpr ⟨_,r,rfl⟩),
    ⟨by simpa using le,initial_fits _ hs,(IntegerTape.writesFit_base_iff ..).mpr hw⟩,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [final,RationalTape.Store.putRat,bank] using congrArg RationalTape.Tape.pos (hzb.tape 1)
  · simpa [final,RationalTape.Store.putRat,bank] using congrArg RationalTape.Tape.pos (hzb.tape 2)
  · simpa [final,RationalTape.Store.putRat,bank] using congrArg RationalTape.Tape.pos (hzb.tape 3)
  · have eq₄ : (zb.rat 4).read = u'.mem 4 0 := congrArg RationalTape.Tape.read (hzb.tape 4)
    simpa [final,RationalTape.Store.putRat,eq₄,kb.mem 4 (by decide) (by decide),ka.mem 4 (by decide) (by decide)] using h4
  · simp [final,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
  · exact hzb.tag.trans (kb.tags.trans (ka.tags.trans vt))
  · exact hzb.output.trans (kb.out.trans (ka.out.trans vo))
  · intro i hi
    have a : (zb.rat 1).cell i = u'.mem 1 i := congrArg (fun t ↦ t.cell i) (hzb.tape 1)
    have p : (zb.rat 2).cell i = u'.mem 2 i := congrArg (fun t ↦ t.cell i) (hzb.tape 2)
    exact ⟨a.trans ((congrFun (kb.mem 1 (by decide) (by decide)) i).trans (A i hi)),p.trans (P i hi)⟩

end Query

/-! ### Compositional indexed computations

The following interface lets domain-specific routines take a graph, an edge,
or several tables as typed arguments. A map carries the charged, uniform
implementation in every input context. Thus bounded searches and iterations
can be composed without assigning global names to their temporary registers. -/

namespace Calc

open TapeData.Uniform
open RationalSolve.Uniform (Rate)

structure Shape where
  carrier : ℕ → Type
  available {α : Type} (G : Context α) (f : (x : α) → carrier (G.par x).rows) : Prop
  index {α G f} (h : @available α G f) (d : Axis) (ix : ℕ) :
    available (indexed G d ix) (fun t ↦ f t.x)
  point {α G f} (h : @available α G f) (a b : Axis) (ri rj : ℕ) :
    available (pointed G a b ri rj) (fun t ↦ f t.x)
  stage {α G f} (h : @available α G f) (d : Axis) {a b : Axis}
    (S : (x : α) → ℕ → Grid (G.par x) a b) (acc idx : ℕ) :
    available (stageCtx G d S acc idx) (fun t ↦ f t.x)

abbrev rational : Shape := ⟨fun _ ↦ ℚ,fun G f ↦ Scalar G f,fun h ↦ h.indexed,fun h ↦ h.point,fun {_ _ _} h d {_ _} S acc idx ↦ h.stage d S acc idx⟩
abbrev natural : Shape := ⟨fun _ ↦ ℕ,fun G f ↦ Scalar G (fun x ↦ (f x : ℚ)),fun h ↦ h.indexed,
  fun h ↦ h.point,fun {_ _ _} h d {_ _} S acc idx ↦ h.stage d S acc idx⟩
abbrev predicate : Shape := ⟨fun _ ↦ Prop,fun G p ↦ Tests G p,fun h ↦ h.indexed,fun h ↦ h.point,fun {_ _ _} h d {_ _} S acc idx ↦ h.stage d S acc idx⟩
abbrev table : Shape := ⟨fun n ↦ Matrix (Fin n) (Fin n) ℚ,fun G a ↦ Computes (a := .row) (b := .row) G a,
  fun h ↦ h.indexed,fun h ↦ h.point,fun {_ _ _} h d {_ _} S acc idx ↦ h.stage d S acc idx⟩

abbrev prod (X Y : Shape) : Shape where
  carrier n := X.carrier n × Y.carrier n
  available G f := X.available G (fun x ↦ (f x).1) ∧ Y.available G (fun x ↦ (f x).2)
  index h d i := ⟨X.index h.1 d i,Y.index h.2 d i⟩
  point h a b i j := ⟨X.point h.1 a b i j,Y.point h.2 a b i j⟩
  stage {_ _ _} h d {_ _} S a i := ⟨X.stage h.1 d S a i,Y.stage h.2 d S a i⟩

infixr:30 " ×ₚ " => prod

structure Map (X Y : Shape) where
  get {n : ℕ} : X.carrier n → Y.carrier n
  paid {α : Type} {G : Context α} {f : (x : α) → X.carrier (G.par x).rows}
    (pos : ∀ x, 0 < (G.par x).rows) (h : X.available G f) : Y.available G (fun x ↦ get (f x))

abbrev Rat (X : Shape) := Map X rational
abbrev NatVal (X : Shape) := Map X natural
abbrev Test (X : Shape) := Map X predicate
abbrev Table (X : Shape) := Map X table

def Map.id (X : Shape) : Map X X := ⟨fun x ↦ x,fun _ h ↦ h⟩
def Map.comp {X Y Z} (f : Map Y Z) (g : Map X Y) : Map X Z :=
  ⟨fun x ↦ f.get (g.get x),fun pos h ↦ f.paid pos (g.paid pos h)⟩

infixr:85 " ⊚ " => Map.comp

def fst {X Y} : Map (X ×ₚ Y) X := ⟨Prod.fst,fun _ h ↦ h.1⟩
def snd {X Y} : Map (X ×ₚ Y) Y := ⟨Prod.snd,fun _ h ↦ h.2⟩
def pair {X Y Z} (f : Map X Y) (g : Map X Z) : Map X (Y ×ₚ Z) :=
  ⟨fun x ↦ (f.get x,g.get x),fun pos h ↦ ⟨f.paid pos h,g.paid pos h⟩⟩

def Map.cast {X Y} (a : Map X Y) (f : {n : ℕ} → X.carrier n → Y.carrier n)
    (eq : ∀ {n} (x : X.carrier n), a.get x = f x) : Map X Y :=
  ⟨f,fun pos h ↦ by simpa only [← eq] using a.paid pos h⟩

def num {X} (n : ℕ) : NatVal X := ⟨fun _ ↦ n,fun {α G _} _ _ ↦ Query.natural_scalar G n⟩
def dim {X} : NatVal X := ⟨fun {n} _ ↦ n,fun {α G _} _ _ ↦ scalar_dim G .row⟩
def rat {X} (f : NatVal X) : Rat X := ⟨fun x ↦ (f.get x : ℚ),fun pos h ↦ f.paid pos h⟩
noncomputable def truth {X} (p : Test X) : Rat X :=
  ⟨fun x ↦ TapeData.Uniform.indicator (p.get x),fun pos h ↦ p.paid pos h⟩
def nz {X} (a : Rat X) : Test X := ⟨fun x ↦ a.get x ≠ 0,fun pos h ↦ Query.tests_nonzero (a.paid pos h)⟩

def plus {X} (a b : Rat X) : Rat X := ⟨fun x ↦ a.get x+b.get x,fun pos h ↦ scalar_add (a.paid pos h) (b.paid pos h)⟩
def minus {X} (a b : Rat X) : Rat X := ⟨fun x ↦ a.get x-b.get x,fun pos h ↦ scalar_sub (a.paid pos h) (b.paid pos h)⟩
def times {X} (a b : Rat X) : Rat X := ⟨fun x ↦ a.get x*b.get x,fun pos h ↦ scalar_mul (a.paid pos h) (b.paid pos h)⟩
def add {X} (a b : NatVal X) : NatVal X := ⟨fun x ↦ a.get x+b.get x,fun pos h ↦ by
  simpa only [Nat.cast_add] using scalar_add (a.paid pos h) (b.paid pos h)⟩
def mul {X} (a b : NatVal X) : NatVal X := ⟨fun x ↦ a.get x*b.get x,fun pos h ↦ by
  simpa only [Nat.cast_mul] using scalar_mul (a.paid pos h) (b.paid pos h)⟩

def eq {X} (a b : Rat X) : Test X := ⟨fun x ↦ a.get x=b.get x,fun pos h ↦ tests_eq (a.paid pos h) (b.paid pos h)⟩
def lt {X} (a b : Rat X) : Test X := ⟨fun x ↦ a.get x<b.get x,fun pos h ↦ tests_lt (a.paid pos h) (b.paid pos h)⟩
def same {X} (a b : NatVal X) : Test X := ⟨fun x ↦ a.get x=b.get x,fun pos h ↦ by
  simpa using tests_eq (a.paid pos h) (b.paid pos h)⟩
def less {X} (a b : NatVal X) : Test X := ⟨fun x ↦ a.get x<b.get x,fun pos h ↦ by
  simpa using tests_lt (a.paid pos h) (b.paid pos h)⟩
def both {X} (a b : Test X) : Test X := ⟨fun x ↦ a.get x ∧ b.get x,fun pos h ↦ tests_and (a.paid pos h) (b.paid pos h)⟩
def either {X} (a b : Test X) : Test X := ⟨fun x ↦ a.get x ∨ b.get x,fun pos h ↦ tests_or (a.paid pos h) (b.paid pos h)⟩
def neg {X} (a : Test X) : Test X := ⟨fun x ↦ ¬ a.get x,fun pos h ↦ tests_not (a.paid pos h)⟩
open scoped Classical in
noncomputable def choose {X} (p : Test X) (a b : Rat X) : Rat X := ⟨fun x ↦ if p.get x then a.get x else b.get x,
  fun pos h ↦ Query.scalar_choose (p.paid pos h) (a.paid pos h) (b.paid pos h)⟩
open scoped Classical in
noncomputable def cond {X} (p : Test X) (a b : NatVal X) : NatVal X := ⟨fun x ↦ if p.get x then a.get x else b.get x,
  fun pos h ↦ by simpa only [Nat.cast_ite] using Query.scalar_choose (p.paid pos h) (a.paid pos h) (b.paid pos h)⟩

noncomputable def count {X} (p : Test (X ×ₚ natural)) : NatVal X :=
  ⟨fun {n} x ↦ TapeData.Uniform.count (fun i : Fin n ↦ p.get (x,i.val)),fun {α G f} pos h ↦ by
    apply computes_count .row
    intro idx
    exact p.paid (fun t ↦ pos t.x) ⟨X.index h .row idx,index_scalar G .row idx⟩⟩

def any {X} (p : Test (X ×ₚ natural)) : Test X :=
  ⟨fun {n} x ↦ ∃ i : Fin n, p.get (x,i.val),fun {α G f} pos h ↦ by
    apply tests_exists .row
    intro idx
    exact p.paid (fun t ↦ pos t.x) ⟨X.index h .row idx,index_scalar G .row idx⟩⟩

def every {X} (p : Test (X ×ₚ natural)) : Test X :=
  (neg (any (neg p))).cast (fun {n} x ↦ ∀ i : Fin n, p.get (x,i.val)) (by intro n x; simp [neg,any])

/-- Minimum satisfying index, with the dimension as the absent value. -/
noncomputable def first {X} (p : Test (X ×ₚ natural)) : NatVal X :=
  count (neg (any (both (neg (less (snd ⊚ fst) snd)) (p ⊚ pair (fst ⊚ fst) snd))))

private theorem first_valid {X} {p : Test (X ×ₚ natural)} {n} {x : X.carrier n} {i : Fin n}
    (hi : p.get (x,i.val)) (least : ∀ j : Fin n, p.get (x,j.val) → i ≤ j) :
    (first p).get x = i.val := by
  classical
  change TapeData.Uniform.count (fun a : Fin n ↦ ¬ ∃ j : Fin n, ¬ a.val < j.val ∧ p.get (x,j.val)) = _
  have hp (a : Fin n) : (¬ ∃ j : Fin n, ¬ a.val < j.val ∧ p.get (x,j.val)) ↔ a.val < i.val := by
    constructor
    · intro h; by_contra! no; exact h ⟨i,by omega,hi⟩
    · rintro h ⟨j,hj,hy⟩; have := least j hy; change i.val ≤ j.val at this; omega
  simpa only [TapeData.Uniform.count,hp,min_eq_right i.isLt.le] using
    (Fin.card_filter_val_lt (n := n) (m := i.val))

noncomputable def grid {X} (cell : Rat (X ×ₚ (natural ×ₚ natural))) : Table X :=
  ⟨fun {n} x ↦ .of fun i j ↦ cell.get (x,i.val,j.val),fun {α G f} pos h ↦ by
    apply computes_grid
    intro ri rj
    exact cell.paid (fun t ↦ pos t.x) ⟨X.point h .row .row ri rj,
      point_i G .row .row ri rj,point_j G .row .row ri rj⟩⟩

noncomputable def atCell {X} (a : Table X) (i j : NatVal X) : Rat X :=
  ⟨fun x ↦ Query.lookup (a.get x) (i.get x : ℚ) (j.get x : ℚ),fun pos h ↦
    Query.lookup_scalar pos (a.paid pos h) (i.paid pos h) (j.paid pos h)⟩

noncomputable def paths {X} (edge : Test (X ×ₚ (natural ×ₚ natural))) : Table X :=
  ⟨fun {n} x ↦ Query.mask (Relation.ReflTransGen (fun u v : Fin n ↦ edge.get (x,u.val,v.val))),fun {α G f} pos h ↦ by
    apply Query.closure_computes
    apply computes_grid
    intro ri rj
    exact edge.paid (fun t ↦ pos t.x) ⟨X.point h .row .row ri rj,point_i G .row .row ri rj,
      point_j G .row .row ri rj⟩⟩

/-- A padded graph interface. Edge and vertex IDs in its live range agree
with the original finite IDs. Array locations outside that range are unused. -/
structure Network (X : Shape) where
  verts : NatVal X
  edges : NatVal X
  tail : NatVal (X ×ₚ natural)
  head : NatVal (X ×ₚ natural)

def Network.pull {X Y} (D : Network X) (f : Map Y X) : Network Y :=
  ⟨D.verts ⊚ f,D.edges ⊚ f,D.tail ⊚ pair (f ⊚ fst) snd,D.head ⊚ pair (f ⊚ fst) snd⟩

structure Network.Presents {X n} (D : Network X) (x : X.carrier n) (G : Graph v e) : Prop where
  vertices : v ≤ n
  arcs : e ≤ n
  vSize : D.verts.get x = v
  eSize : D.edges.get x = e
  source : ∀ i : Fin e, D.tail.get (x,i.val) = (G.tail i).val
  target : ∀ i : Fin e, D.head.get (x,i.val) = (G.head i).val

private theorem Network.Presents.pull {X Y n} {D : Network X} (f : Map Y X) {x : Y.carrier n} {G : Graph v e}
    (h : D.Presents (f.get x) G) : (D.pull f).Presents x G :=
  ⟨h.vertices,h.arcs,h.vSize,h.eSize,h.source,h.target⟩

private def pad {m n} (le : m ≤ n) (i : Fin m) : Fin n := ⟨i.val,i.isLt.trans_le le⟩

private def Network.adj {X} (D : Network X) (keep : Test (X ×ₚ natural)) :
    Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst ⊚ fst
  let i := snd
  let u := fst ⊚ snd ⊚ fst
  let w := snd ⊚ snd ⊚ fst
  let p := pair x i
  let a := D.tail ⊚ p
  let b := D.head ⊚ p
  any (both (less i (D.edges ⊚ x)) (both (keep ⊚ p)
    (either (both (same a u) (same b w)) (both (same a w) (same b u)))))

private def AdjacentAt (G : Graph v e) (S : Set (Fin e)) (u w : ℕ) : Prop :=
  ∃ i ∈ S, sameEnds (G.tail i).val (G.head i).val u w

private theorem adj_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    {keep : Test (X ×ₚ natural)} {S : Set (Fin e)} (kept : ∀ i : Fin e, keep.get (x,i.val) ↔ i ∈ S) (u w) :
    (D.adj keep).get (x,u,w) ↔ AdjacentAt G S u w := by
  change (∃ i : Fin n, i.val < D.edges.get x ∧ keep.get (x,i.val) ∧
    sameEnds (D.tail.get (x,i.val)) (D.head.get (x,i.val)) u w) ↔ _
  rw [h.eSize]
  constructor
  · rintro ⟨i,hi,hi',he⟩
    let k : Fin e := ⟨i.val,hi⟩
    exact ⟨k,(kept k).mp hi',h.source k ▸ h.target k ▸ he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨pad h.arcs i,i.isLt,(kept i).mpr hi,by simpa [pad,h.source i,h.target i] using he⟩

private theorem walk_iff {n} {G : Graph v e} (le : v ≤ n) (S : Set (Fin e)) (a b : Fin v) :
    Relation.ReflTransGen (fun u w : Fin n ↦ AdjacentAt G S u.val w.val) (pad le a) (pad le b) ↔
      G.joined S a b := by
  let retract (i : Fin n) : Fin v := if h : i.val < v then ⟨i.val,h⟩ else a
  have fix (i : Fin v) : retract (pad le i) = i := by simp [retract,pad,i.isLt]
  have ret {i : Fin v} {j : Fin n} (eq : i.val = j.val) : retract j = i := by
    rw [← (show pad le i = j from Fin.ext eq),fix]
  constructor
  · intro h
    have pull {u w : Fin n} (r : Relation.ReflTransGen (fun u w : Fin n ↦ AdjacentAt G S u.val w.val) u w) :
        G.joined S (retract u) (retract w) := by
      induction r with
      | refl => exact .refl _
      | tail _ arc ih =>
        apply Relation.EqvGen.trans _ _ _ ih
        obtain ⟨i,hi,⟨hu,hw⟩ | ⟨hw,hu⟩⟩ := arc
        · rw [ret hu,ret hw]; exact .rel _ _ ⟨i,hi,rfl,rfl⟩
        · rw [ret hu,ret hw]; exact .symm _ _ (.rel _ _ ⟨i,hi,rfl,rfl⟩)
    simpa only [fix] using pull h
  · intro h
    clear ret fix retract
    letI : Std.Symm (fun u w : Fin n ↦ AdjacentAt G S u.val w.val) :=
      ⟨fun _ _ ⟨i,hi,he⟩ ↦ ⟨i,hi,he.elim Or.inr Or.inl⟩⟩
    induction h with
    | rel _ _ hr => obtain ⟨i,hi,rfl,rfl⟩ := hr; exact .single ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    | refl => exact .refl
    | symm _ _ _ ih => exact Std.Symm.symm _ _ ih
    | trans _ _ _ _ _ ih ij => exact ih.trans ij

private noncomputable def Network.reach {X} (D : Network X) (keep : Test (X ×ₚ natural)) :=
  paths (D.adj keep)

private theorem reach_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    {keep : Test (X ×ₚ natural)} {S : Set (Fin e)} (kept : ∀ i : Fin e, keep.get (x,i.val) ↔ i ∈ S) (u w : Fin v) :
    Query.lookup ((D.reach keep).get x) (u.val : ℚ) (w.val : ℚ) ≠ 0 ↔ G.joined S u w := by
  have eq := Query.lookup_at ((D.reach keep).get x) (pad h.vertices u) (pad h.vertices w)
  rw [show (u.val : ℚ) = ((pad h.vertices u).val : ℚ) from rfl,
    show (w.val : ℚ) = ((pad h.vertices w).val : ℚ) from rfl,eq]
  change TapeData.Uniform.indicator (Relation.ReflTransGen
      (fun a b : Fin n ↦ (D.adj keep).get (x,a.val,b.val)) _ _) ≠ 0 ↔ _
  have rel : (fun a b : Fin n ↦ (D.adj keep).get (x,a.val,b.val)) =
      (fun a b : Fin n ↦ AdjacentAt G S a.val b.val) :=
    funext₂ (fun a b ↦ propext (adj_spec h kept a.val b.val))
  simp [rel,TapeData.Uniform.indicator,walk_iff]

private noncomputable def Network.connected {X} (D : Network X) (keep : Test (X ×ₚ natural)) : Test X :=
  every (either (neg (less snd (D.edges ⊚ fst))) (nz (atCell (D.reach keep ⊚ fst) D.tail D.head)))

private theorem connected_spec {X n D x G} (h : @Network.Presents v e X n D x G) (con : G.Connected)
    {keep : Test (X ×ₚ natural)} {S : Set (Fin e)} (kept : ∀ i : Fin e, keep.get (x,i.val) ↔ i ∈ S) :
    (D.connected keep).get x ↔ ∀ a b, G.joined S a b := by
  change (∀ i : Fin n, ¬ i.val < D.edges.get x ∨
    Query.lookup ((D.reach keep).get x) (D.tail.get (x,i.val) : ℚ) (D.head.get (x,i.val) : ℚ) ≠ 0) ↔ _
  rw [h.eSize]
  constructor
  · intro test a b
    have arc (i : Fin e) : G.joined S (G.tail i) (G.head i) := by
      apply (reach_spec h kept ..).mp
      rw [← h.source,← h.target]
      exact (test (pad h.arcs i)).resolve_left (not_not.mpr i.isLt)
    have go := con a b
    induction go with
    | rel _ _ he => obtain ⟨i,_,rfl,rfl⟩ := he; exact arc i
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
  · intro all i
    by_cases hi : i.val < e
    · let j : Fin e := ⟨i.val,hi⟩
      apply Or.inr
      change Query.lookup _ (D.tail.get (x,j.val) : ℚ) (D.head.get (x,j.val) : ℚ) ≠ 0
      rw [h.source,h.target]
      exact (reach_spec h kept ..).mpr (all ..)
    · exact .inl hi

private noncomputable def Network.live {X} (D : Network X) : Test (X ×ₚ natural) :=
  (D.pull fst).connected (neg (same snd (snd ⊚ fst)))

private theorem live_spec {X n D x G} (h : @Network.Presents v e X n D x G) (con : G.Connected) (i : Fin e) :
    D.live.get (x,i.val) ↔ Canonical.live G i := by
  unfold Network.live Canonical.live
  apply connected_spec (x := (x,i.val)) (D := D.pull (fst (Y := natural))) (h.pull fst) con
    (keep := neg (same snd (snd ⊚ fst))) (S := ({i} : Set (Fin e))ᶜ)
  intro j
  change (¬ j.val = i.val) ↔ j ∉ ({i} : Set (Fin e))
  simp [Fin.ext_iff]

private noncomputable def Network.parallel {X} (D : Network X) : Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst
  let a := fst ⊚ snd
  let b := snd ⊚ snd
  let drop : Test _ := neg (either (same snd (a ⊚ fst)) (same snd (b ⊚ fst)))
  both (D.live ⊚ pair x a) (both (D.live ⊚ pair x b)
    (either (same a b) (neg ((D.pull x).connected drop))))

private theorem parallel_spec {X n D x G} (h : @Network.Presents v e X n D x G) (con : G.Connected) (i j : Fin e) :
    D.parallel.get (x,i.val,j.val) ↔ Canonical.parallel G i j := by
  let drop : Test ((X ×ₚ (natural ×ₚ natural)) ×ₚ natural) :=
    neg (either (same snd (fst ⊚ snd ⊚ fst)) (same snd (snd ⊚ snd ⊚ fst)))
  have pairCon := connected_spec (h.pull (x := (x,i.val,j.val)) fst) con (keep := drop)
    (S := ({i,j} : Set (Fin e))ᶜ) (by
      intro k
      change (¬ (k.val = i.val ∨ k.val = j.val)) ↔ _
      simp [Fin.ext_iff])
  change (D.live.get (x,i.val) ∧ D.live.get (x,j.val) ∧
    (i.val = j.val ∨ ¬ ((D.pull fst).connected drop).get (x,i.val,j.val))) ↔ _
  rw [live_spec h con,live_spec h con,pairCon]
  simp [Canonical.parallel,Fin.ext_iff]

private noncomputable def Network.rep {X} (D : Network X) : NatVal (X ×ₚ natural) :=
  let x := fst ⊚ fst
  let i := snd ⊚ fst
  let j := snd
  let ok := both (less j (D.edges ⊚ x)) (D.parallel ⊚ pair x (pair i j))
  cond D.live (first ok) snd

private theorem rep_spec {X n D x G} (h : @Network.Presents v e X n D x G) (con : G.Connected) (i : Fin e) :
    D.rep.get (x,i.val) = (Canonical.rep G i).val := by
  classical
  by_cases hi : Canonical.live G i
  · have live := (live_spec h con i).mpr hi
    simp only [Network.rep,cond,live,if_true]
    apply first_valid (i := pad h.arcs (Canonical.rep G i))
    · exact ⟨h.eSize ▸ (Canonical.rep G i).isLt,(parallel_spec h con ..).mpr (Canonical.rep_related hi)⟩
    · intro j hj
      obtain ⟨inRange,par⟩ := hj
      change j.val < D.edges.get x at inRange
      let k : Fin e := ⟨j.val,h.eSize ▸ inRange⟩
      exact Canonical.rep_le ((parallel_spec h con i k).mp par)
  · have live := mt (live_spec h con i).mp hi
    simp [Network.rep,cond,live,Canonical.rep,hi,snd]

/-- A predicate on the padded ordinals can enumerate any finite type by its
distinct keys. Counting smaller keys computes the project's dense numbering. -/
structure Enumeration (X : Shape) where
  member : Test (X ×ₚ natural)

structure Enumeration.Indexes {X n} (E : Enumeration X) (x : X.carrier n) {α : Type} (key : α → ℕ) : Prop where
  inj : Function.Injective key
  room : ∀ a, key a < n
  full : ∀ i : Fin n, E.member.get (x,i.val) ↔ ∃ a, key a = i.val

private noncomputable def Enumeration.rank {X} (E : Enumeration X) : NatVal (X ×ₚ natural) :=
  count (both (E.member ⊚ pair (fst ⊚ fst) snd) (less snd (snd ⊚ fst)))

private noncomputable def Enumeration.size {X} (E : Enumeration X) : NatVal X := count E.member

private noncomputable def Enumeration.pick {X} (E : Enumeration X) : NatVal (X ×ₚ natural) :=
  let p := pair (fst ⊚ fst) snd
  first (both (E.member ⊚ p) (same (E.rank ⊚ p) (snd ⊚ fst)))

private theorem count_set {n} (p : Fin n → Prop) :
    TapeData.Uniform.count p = ({a | p a} : Set (Fin n)).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg Finset.card
  ext i
  simp

private theorem Enumeration.Indexes.card {X n E x α key} [Finite α]
    (h : @Enumeration.Indexes X n E x α key) (P : ℕ → Prop) :
    TapeData.Uniform.count (fun i : Fin n ↦ E.member.get (x,i.val) ∧ P i.val) =
      ({a | P (key a)} : Set α).ncard := by
  let f (a : α) : Fin n := ⟨key a,h.room a⟩
  have hf : Function.Injective f := fun _ _ eq ↦ h.inj (congrArg Fin.val eq)
  rw [count_set,← Set.ncard_image_of_injective _ hf]
  congr 1
  ext i
  constructor
  · rintro ⟨mem,hp⟩
    obtain ⟨a,eq⟩ := (h.full i).mp mem
    exact ⟨a,show P (key a) by rwa [eq],Fin.ext eq⟩
  · rintro ⟨a,hp,rfl⟩; exact ⟨(h.full _).mpr ⟨a,rfl⟩,hp⟩

private theorem Enumeration.Indexes.size {X n E x α key} [Finite α]
    (h : @Enumeration.Indexes X n E x α key) : E.size.get x = Nat.card α := by
  simpa [Enumeration.size,count] using h.card (fun _ ↦ True)

private theorem Enumeration.Indexes.rank {X n E x α key} [Finite α]
    (h : @Enumeration.Indexes X n E x α key) (a : α) :
    E.rank.get (x,key a) = (dense key h.inj a).val := h.card (· < key a)

private theorem Enumeration.Indexes.pick {X n E x α key} [Finite α]
    (h : @Enumeration.Indexes X n E x α key) (j : Fin (Nat.card α)) :
    E.pick.get (x,j.val) = key ((dense key h.inj).symm j) := by
  let a := (dense key h.inj).symm j
  let i : Fin n := ⟨key a,h.room a⟩
  have rank : E.rank.get (x,key a) = j.val := (h.rank a).trans (congrArg Fin.val ((dense key h.inj).apply_symm_apply j))
  apply first_valid (i := i)
  · exact ⟨(h.full i).mpr ⟨a,rfl⟩,rank⟩
  · intro k hk
    obtain ⟨m,r⟩ := hk
    obtain ⟨b,eq⟩ := (h.full k).mp m
    change E.rank.get (x,k.val) = j.val at r
    rw [← eq,h.rank] at r
    have ab : b = a := (dense key h.inj).injective (Fin.ext (r.trans (rank.symm.trans (h.rank a))))
    exact le_of_eq (Fin.ext ((congrArg key ab).symm.trans eq))

private noncomputable def Network.kept {X} (D : Network X) : Enumeration X :=
  ⟨both (less snd (D.edges ⊚ fst)) (both D.live (same D.rep snd))⟩

private theorem kept_indexes {X n D x G} (h : @Network.Presents v e X n D x G)
    {M} (hm : Canonical.Model G M) :
    D.kept.Indexes x (fun i : Canonical.representatives G ↦ i.val.val) := by
  refine ⟨Fin.val_injective.comp Subtype.val_injective,fun i ↦ i.val.isLt.trans_le h.arcs,?_⟩
  intro i
  change (i.val < D.edges.get x ∧ D.live.get (x,i.val) ∧ D.rep.get (x,i.val) = i.val) ↔ _
  rw [h.eSize]
  constructor
  · rintro ⟨hi,live,eq⟩
    let j : Fin e := ⟨i.val,hi⟩
    have jl := (live_spec h hm.connected j).mp live
    have jr : Canonical.rep G j = j := Fin.ext ((rep_spec h hm.connected j).symm.trans eq)
    exact ⟨⟨j,j,jl,jr⟩,rfl⟩
  · rintro ⟨j,eq⟩
    rw [← eq]
    obtain ⟨hl,hr⟩ := hm.fixed j.property
    exact ⟨j.val.isLt,(live_spec h hm.connected _).mpr hl,(rep_spec h hm.connected _).trans (congrArg Fin.val hr)⟩

private noncomputable def Network.root {X} (D : Network X) (keep : Test (X ×ₚ natural)) : NatVal (X ×ₚ natural) :=
  first (both (less snd (D.verts ⊚ fst ⊚ fst)) (nz (atCell (D.reach keep ⊚ fst ⊚ fst) (snd ⊚ fst) snd)))

private theorem root_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    {keep : Test (X ×ₚ natural)} {S : Set (Fin e)} (kept : ∀ i : Fin e, keep.get (x,i.val) ↔ i ∈ S) (u : Fin v) :
    (D.root keep).get (x,u.val) = (componentFirst G S (component G S u)).val := by
  let a := componentFirst G S (component G S u)
  apply first_valid (i := pad h.vertices a)
  · refine ⟨h.vSize ▸ a.isLt,(reach_spec h kept u a).mpr ?_⟩
    exact Quot.eqvGen_exact (componentFirst_spec G S _).symm
  · intro j hj
    obtain ⟨jv,jr⟩ := hj
    change j.val < D.verts.get x at jv
    let w : Fin v := ⟨j.val,h.vSize ▸ jv⟩
    have conn := (reach_spec h kept u w).mp jr
    exact first_le _ _ (show w ∈ {t | component G S t = component G S u} from (Quot.eqvGen_sound conn).symm)

private noncomputable def Network.roots {X} (D : Network X) (keep : Test (X ×ₚ natural)) : Enumeration X :=
  ⟨both (less snd (D.verts ⊚ fst)) (same (D.root keep) snd)⟩

private theorem roots_indexes {X n D x G} (h : @Network.Presents v e X n D x G)
    {keep : Test (X ×ₚ natural)} {S : Set (Fin e)} (kept : ∀ i : Fin e, keep.get (x,i.val) ↔ i ∈ S) :
    (D.roots keep).Indexes x (fun q ↦ (componentFirst G S q).val) := by
  refine ⟨Fin.val_injective.comp (Function.LeftInverse.injective (componentFirst_spec G S)),
    fun q ↦ (componentFirst G S q).isLt.trans_le h.vertices,?_⟩
  intro j
  change (j.val < D.verts.get x ∧ (D.root keep).get (x,j.val) = j.val) ↔ _
  rw [h.vSize]
  constructor
  · rintro ⟨hv,eq⟩
    let w : Fin v := ⟨j.val,hv⟩
    exact ⟨component G S w,(root_spec h kept w).symm.trans eq⟩
  · rintro ⟨q,eq⟩
    rw [← eq,root_spec h kept,componentFirst_spec]
    exact ⟨(componentFirst G S q).isLt,rfl⟩

private theorem Enumeration.Indexes.bound {X n E x α key} [Finite α]
    (h : @Enumeration.Indexes X n E x α key) : Nat.card α ≤ n := by
  classical
  letI := Fintype.ofFinite α
  let f (a : α) : Fin n := ⟨key a,h.room a⟩
  have inj : Function.Injective f := fun _ _ eq ↦ h.inj (congrArg Fin.val eq)
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f inj

private noncomputable def Network.removed {X} (D : Network X) := neg D.kept.member

private theorem removed_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    {M} (hm : Canonical.Model G M) (i : Fin e) :
    D.removed.get (x,i.val) ↔ i ∈ (Canonical.representatives G)ᶜ := by
  have eq := (kept_indexes h hm).full (pad h.arcs i)
  change (¬ D.kept.member.get (x,i.val)) ↔ i ∉ Canonical.representatives G
  apply not_congr
  refine eq.trans ⟨?_,fun hi ↦ ⟨⟨i,hi⟩,rfl⟩⟩
  rintro ⟨j,eq⟩
  exact (show j.val = i from Fin.ext eq) ▸ j.property

private noncomputable def Network.vertexNumber {X} (D : Network X) : NatVal (X ×ₚ natural) :=
  (D.roots D.removed).rank ⊚ pair fst (D.root D.removed)

private theorem vertexNumber_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    {M} (hm : Canonical.Model G M) (u : Fin v) :
    D.vertexNumber.get (x,u.val) =
    (componentNumber G (Canonical.representatives G)ᶜ (component G (Canonical.representatives G)ᶜ u)).val := by
  let S := (Canonical.representatives G)ᶜ
  have K := removed_spec h hm
  change (D.roots D.removed).rank.get (x,(D.root D.removed).get (x,u.val)) = _
  rw [root_spec h K]
  exact (roots_indexes h K).rank (component G S u)

private noncomputable def Network.coreGraph {X} (D : Network X) : Network X :=
  let orig := pair fst D.kept.pick
  ⟨(D.roots D.removed).size,D.kept.size,D.vertexNumber ⊚ pair fst (D.tail ⊚ orig),
    D.vertexNumber ⊚ pair fst (D.head ⊚ orig)⟩

private theorem coreGraph_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    {M} (hm : Canonical.Model G M) :
    D.coreGraph.Presents x (quotientGraph G (Canonical.representatives G)) := by
  let S := Canonical.representatives G
  have V := roots_indexes h (removed_spec h hm)
  have E := kept_indexes h hm
  refine ⟨V.bound,E.bound,V.size,E.size,?_,?_⟩
  · intro j
    change D.vertexNumber.get (x,D.tail.get (x,D.kept.pick.get (x,j.val))) = _
    rw [E.pick j,h.source]; apply vertexNumber_spec h hm
  · intro j
    change D.vertexNumber.get (x,D.head.get (x,D.kept.pick.get (x,j.val))) = _
    rw [E.pick j,h.target]; apply vertexNumber_spec h hm

private noncomputable def Network.classCode {X} (D : Network X) : NatVal (X ×ₚ natural) :=
  cond D.live (add (D.kept.rank ⊚ pair fst D.rep) (num 1)) (num 0)

private def classValue {e} (j : Option (Fin e)) : ℕ := (j.map (fun k ↦ k.val+1)).getD 0

private theorem classCode_spec {X n D x b G} (h : @Network.Presents v b.edges X n D x G)
    {M} (hm : Canonical.Model G M) (i : Fin b.edges) :
    D.classCode.get (x,i.val) = classValue ((Canonical.core b G).cls i) := by
  classical
  by_cases hl : Canonical.live G i
  · let j : Canonical.representatives G := ⟨Canonical.rep G i,i,hl,rfl⟩
    change (if D.live.get (x,i.val) then D.kept.rank.get (x,D.rep.get (x,i.val)) + 1 else 0) = _
    rw [if_pos ((live_spec h hm.connected _).mpr hl),rep_spec h hm.connected]
    exact (congrArg (· + 1) ((kept_indexes h hm).rank j)).trans
      (by simp [classValue,Canonical.core,contractedCore,Canonical.cls,hl,sortedIndex,j])
  · have no := mt (live_spec h hm.connected i).mp hl
    simp [Network.classCode,cond,no,Canonical.core,contractedCore,Canonical.cls,hl,classValue,num]

private noncomputable def Network.reverseSign {X} (D : Network X) : Test (X ×ₚ natural) :=
  let keep := neg (either (same snd (snd ⊚ fst)) (same snd (D.rep ⊚ fst)))
  both D.live (both (neg (same snd D.rep)) (nz (atCell ((D.pull fst).reach keep) D.head
    (D.head ⊚ pair fst D.rep))))

private theorem reverseSign_spec {X n D x G} (h : @Network.Presents v e X n D x G)
    (con : G.Connected) (i : Fin e) :
    D.reverseSign.get (x,i.val) ↔ Canonical.rev G i = true := by
  classical
  let keep : Test ((X ×ₚ natural) ×ₚ natural) :=
    neg (either (same snd (snd ⊚ fst)) (same snd (D.rep ⊚ fst)))
  let j := Canonical.rep G i
  have R := reach_spec (D := D.pull (fst (Y := natural))) (x := (x,i.val)) (h.pull fst) (keep := keep)
    (S := ({i,j} : Set (Fin e))ᶜ) (by
      intro k
      change (¬ (k.val = i.val ∨ k.val = D.rep.get (x,i.val))) ↔ _
      rw [rep_spec h con]
      simp [j,Fin.ext_iff]) (G.head i) (G.head j)
  change (D.live.get (x,i.val) ∧ ¬ i.val = D.rep.get (x,i.val) ∧
    Query.lookup (((D.pull fst).reach keep).get (x,i.val)) (D.head.get (x,i.val) : ℚ)
      (D.head.get (x,D.rep.get (x,i.val)) : ℚ) ≠ 0) ↔ _
  rw [live_spec h con,rep_spec h con,h.target,h.target,R]
  simp [Canonical.rev,Canonical.side,j,Fin.ext_iff]

/-- Count ordinals strictly smaller than the rational field. This reads
in-range natural fields exactly and costs one bounded scan. -/
private noncomputable def ordinal {X} (a : Rat X) : NatVal X :=
  ⟨fun {n} x ↦ Query.rank n (a.get x),fun pos h ↦ Query.rank_scalar (a.paid pos h)⟩

private theorem ordinal_spec {X n} {a : Rat X} {x : X.carrier n} {k : ℕ}
    (hk : k < n) (he : a.get x = (k : ℚ)) : (ordinal a).get x = k := by
  change Query.rank n (a.get x) = k
  rw [he]; exact Query.rank_index (⟨k,hk⟩ : Fin n)

private noncomputable def complementBit {X} (a b : Test X) : Test X :=
  either (both a (neg b)) (both (neg a) b)

private noncomputable def Network.coreSign {X} (D : Network X) (sign : Test (X ×ₚ natural)) :
    Test (X ×ₚ natural) := complementBit D.reverseSign sign

private theorem coreSign_spec {X n D x b G} (h : @Network.Presents v b.edges X n D x G)
    (con : G.Connected) {sign : Test (X ×ₚ natural)} (sg : ∀ i : Fin b.edges, sign.get (x,i.val) ↔ b.neg i = true)
    (i : Fin b.edges) : (D.coreSign sign).get (x,i.val) ↔ (Canonical.core b G).neg i = true := by
  change (D.reverseSign.get (x,i.val) ∧ ¬ sign.get (x,i.val) ∨
    ¬ D.reverseSign.get (x,i.val) ∧ sign.get (x,i.val)) ↔ (Canonical.rev G i ^^ b.neg i) = true
  rw [reverseSign_spec h con,sg]
  cases Canonical.rev G i <;> cases b.neg i <;> decide

private noncomputable def clipped {X} (palette : Table X) (T : Table X) : Table X :=
  ⟨fun x ↦ .of fun i j ↦ Query.limit (palette.get x) (T.get x i j),fun {α G f} pos h ↦ by
    apply computes_grid
    intro ri rj
    apply Query.limit_computes ((palette.paid pos h).point .row .row ri rj)
    exact computes_entry ((T.paid pos h).point .row .row ri rj) (point_i G .row .row ri rj) (point_j G .row .row ri rj)⟩

private noncomputable def stages {X} (palette base : Table X) (update : Table (X ×ₚ (natural ×ₚ table)))
    {n} (x : X.carrier n) : ℕ → table.carrier n
  | 0 => (clipped palette base).get x
  | k+1 =>
    let a := stages palette base update x k
    .of fun i j ↦ Query.limit (palette.get x) (update.get (x,k,a) i j)

set_option maxHeartbeats 2000000 in
private noncomputable def iterate {X} (palette base : Table X) (update : Table (X ×ₚ (natural ×ₚ table))) : Table X :=
  ⟨fun {n} x ↦ stages palette base update x n,fun {α G f} pos h ↦ by
    let S : (x : α) → ℕ → Grid (G.par x) .row .row := fun x ↦ stages palette base update (f x)
    obtain ⟨sz,hsize⟩ := (palette.paid pos h).1
    have size (x k i j) : RationalTape.ratSize (S x k i j) ≤ width (sz+Rate.arg+2) (G.par x).space := by
      have maxval := Query.limit_size (hsize x)
      have hn := (G.par x).dim_size .row
      change (G.par x).rows.size ≤ (G.par x).space at hn
      cases k <;> apply (maxval _).trans <;> simp only [width_add,width_num,width,Params.dim] <;> omega
    change Computes (a := .row) (b := .row) G (fun x ↦ S x (G.par x).rows)
    apply computes_iterate (a := .row) (b := .row) (G := G) .row S ⟨sz+Rate.arg+2,fun x k _ i j ↦ size x k i j⟩
    · exact (clipped palette base).paid pos h
    · intro acc idx
      let H := stageCtx G .row S acc idx
      have mem := stage_value G .row S acc idx ⟨sz+Rate.arg+2,fun t i j ↦ size t.x t.i.val i j⟩
      have avail := X.stage h .row S acc idx
      let args : (t : Cursor G .row) → (X ×ₚ (natural ×ₚ table)).carrier (H.par t).rows :=
        fun t ↦ (f t.x,t.i.val,S t.x t.i.val)
      have hargs : (X ×ₚ (natural ×ₚ table)).available H args := ⟨avail,stage_index G .row S acc idx,mem⟩
      have hu := update.paid (G := H) (f := args) (fun t ↦ pos t.x) hargs
      have hp := (palette.paid (G := G) (f := f) pos h).stage .row S acc idx
      apply computes_grid
      intro ri rj
      let J := pointed H .row .row ri rj
      have v := computes_entry (G := J) (a := .row) (b := .row)
        (i := fun t ↦ t.i) (j := fun t ↦ t.j) (hu.point .row .row ri rj) (point_i H .row .row ri rj) (point_j H .row .row ri rj)
      exact Query.limit_computes (G := J) (hp.point .row .row ri rj) v⟩

private abbrev Raw := table ×ₚ natural
private noncomputable def rawInput (xs : List ℚ) : Raw.carrier (Query.span xs) :=
  ((Query.input xs).mem 0,xs.length)

private theorem raw_paid (idx : ℕ) :
    (Raw ×ₚ natural).available (indexed Query.context .row idx) (fun t ↦ (rawInput t.x,t.i.val)) := by
  have h := Query.input_known.indexed .row idx
  exact ⟨⟨h.read 0,h.reg 0⟩,index_scalar Query.context .row idx⟩

private noncomputable def column (c : Rat (Raw ×ₚ natural)) (xs : List ℚ) (i : ℕ) :=
  c.get (rawInput xs,i)

private theorem column_paid (c : Rat (Raw ×ₚ natural)) (idx : ℕ) :
    Scalar (indexed Query.context .row idx) (fun t ↦ column c t.x t.i.val) :=
  @Map.paid _ _ c _ (indexed Query.context .row idx) (fun t ↦ (rawInput t.x,t.i.val))
    (fun t ↦ Query.span_pos t.x) (raw_paid idx)

/-- Read an absolute cell of the raw input, with zero padding. -/
private noncomputable def rawRead : Rat (Raw ×ₚ natural) := atCell (fst ⊚ fst) (num 0) snd

private theorem rawRead_spec (xs : List ℚ) {i} (hi : i < Query.span xs) :
    rawRead.get (rawInput xs,i) = xs[i]?.getD 0 := by
  let z : Fin (Query.span xs) := ⟨0,Query.span_pos xs⟩
  let j : Fin (Query.span xs) := ⟨i,hi⟩
  simp only [rawRead,rawInput,atCell,fst,snd,Map.comp,num,Nat.cast_zero]
  have eq := Query.lookup_at ((Query.input xs).mem 0) z j
  simp only [z,j,Nat.cast_zero] at eq
  rw [eq]
  change xs[0 * Query.span xs + i]?.getD 0 = _
  rw [Nat.zero_mul,Nat.zero_add]

private noncomputable def locationBase {X} (start : NatVal X) : Table X :=
  grid (rat (start ⊚ fst))

private noncomputable def locationUpdate {X} (next : NatVal (X ×ₚ natural)) : Table (X ×ₚ (natural ×ₚ table)) :=
  let x := fst ⊚ fst
  let k := fst ⊚ snd ⊚ fst
  let old := snd ⊚ snd ⊚ fst
  let row := fst ⊚ snd
  let prev := ordinal (atCell old k (num 0))
  grid (choose (same row (add k (num 1))) (rat (next ⊚ pair x prev)) (atCell old row (num 0)))

/-- Row j stores the j-th successor of start. Only valid in-range steps of the
chain enter the correctness assumption. It is immaterial what the
self-delimiting record reader does after the last valid record. -/
private noncomputable def locations {X} (start : NatVal X) (next : NatVal (X ×ₚ natural)) : Table X :=
  iterate (grid (rat (num 0))) (locationBase start) (locationUpdate next)

private theorem locations_spec {X n} (x : X.carrier n) (start : NatVal X) (next : NatVal (X ×ₚ natural))
    {l : ℕ} (seq : ℕ → ℕ) (room : ∀ j ≤ l, seq j < n) (head : start.get x = seq 0)
    (step : ∀ j < l, next.get (x,seq j) = seq (j+1)) (j : Fin n) (hj : j.val ≤ l) (col : Fin n) :
    (locations start next).get x j col = (seq j.val : ℚ) := by
  let pal : Table X := grid (rat (num 0))
  let S := stages pal (locationBase start) (locationUpdate next) x
  have h (k) (i : Fin n) (it : i.val ≤ k) (il : i.val ≤ l) (c : Fin n) : S k i c = (seq i.val : ℚ) := by
    induction k generalizing i c with
    | zero =>
      have z : i.val = 0 := by omega
      change Query.limit _ (start.get x : ℚ) = _
      rw [head,z]
      exact Query.limit_index _ (⟨_,room 0 (Nat.zero_le _)⟩ : Fin n)
    | succ k ih =>
      change Query.limit (pal.get x) ((locationUpdate next).get (x,k,S k) i c) = _
      simp only [locationUpdate,grid,Matrix.of_apply,choose,same,fst,snd,Map.comp,add,num,rat,ordinal,atCell,pair,Nat.cast_zero]
      let zero : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
      by_cases eq : i.val = k+1
      · rw [if_pos eq]
        let t : Fin n := ⟨k,by omega⟩
        have bound : k ≤ l := by omega
        have prev : Query.lookup (S k) (k : ℚ) (0 : ℚ) = (seq k : ℚ) :=
          (Query.lookup_at (S k) t zero).trans (ih t le_rfl bound zero)
        rw [prev,show Query.rank n (seq k : ℚ) = seq k from Query.rank_index (⟨_,room k bound⟩ : Fin n),step k (by omega),← eq]
        exact Query.limit_index _ (⟨_,room i.val il⟩ : Fin n)
      · rw [if_neg eq,show (0 : ℚ) = (zero.val : ℚ) from rfl,Query.lookup_at,ih i (by omega) il zero]
        exact Query.limit_index _ (⟨_,room i.val il⟩ : Fin n)
  exact h n j j.isLt.le hj col

private noncomputable def location {X} (start : NatVal X) (next : NatVal (X ×ₚ natural)) : NatVal (X ×ₚ natural) :=
  ordinal (atCell (locations start next ⊚ fst) snd (num 0))

private theorem location_spec {X n} (x : X.carrier n) (start : NatVal X) (next : NatVal (X ×ₚ natural))
    {l : ℕ} (seq : ℕ → ℕ) (room : ∀ j ≤ l, seq j < n) (head : start.get x = seq 0)
    (step : ∀ j < l, next.get (x,seq j) = seq (j+1)) {j : ℕ} (hi : j < n) (hj : j ≤ l) :
    (location start next).get (x,j) = seq j := by
  apply ordinal_spec (room j hj)
  let a : Fin n := ⟨j,hi⟩
  let b : Fin n := ⟨0,Nat.zero_lt_of_lt hi⟩
  exact (Query.lookup_at ((locations start next).get x) a b).trans (locations_spec x start next seq room head step a hj b)

/-- Exact segment of a raw record, with its absolute start offset. -/
private def Segment (xs : List ℚ) (p : ℕ) (ys : List ℚ) : Prop :=
  ∃ left right : List ℚ, xs = left ++ ys ++ right ∧ left.length = p

private theorem Segment.left {xs p ys zs} (h : Segment xs p (ys++zs)) : Segment xs p ys := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l,zs++r,by simp,rfl⟩

private theorem Segment.right {xs p ys zs} (h : Segment xs p (ys++zs)) : Segment xs (p+ys.length) zs := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l++ys,r,by simp,by simp⟩

private def listPos {α β} (code : α → List β) (p : ℕ) (xs : List α) (j : ℕ) :=
  p+((xs.take j).flatMap code).length

private theorem listPos_bound {α β} (code : α → List β) (p : ℕ) (xs : List α) (j : ℕ) :
    listPos code p xs j ≤ p+(xs.flatMap code).length := by
  have eq := congrArg (fun l ↦ (l.flatMap code).length) (List.take_append_drop j xs)
  simp only [List.flatMap_append,List.length_append] at eq
  dsimp [listPos]; omega

private theorem listPos_step {α β} (code : α → List β) (p : ℕ) (xs : List α) {j} (hj : j < xs.length) :
    listPos code p xs (j+1) = listPos code p xs j + (code xs[j]).length := by
  unfold listPos
  rw [List.take_succ_eq_append_getElem hj,List.flatMap_append,List.length_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.add_assoc]

private theorem Segment.flat {α} {xs p} {l : List α} {code : α → List ℚ} (h : Segment xs p (l.flatMap code))
    (j : Fin l.length) : Segment xs (listPos code p l j.val) (code l[j.val]) := by
  have decomp := congrArg (List.flatMap code) (List.take_append_drop (j.val+1) l).symm
  rw [List.take_succ_eq_append_getElem j.isLt] at decomp
  simp only [List.flatMap_append,List.flatMap_singleton] at decomp
  rw [decomp,List.append_assoc] at h
  exact h.right.left

abbrev Reader (X : Shape) := Rat (X ×ₚ natural)

private structure Block {X n} (D : Reader X) (x : X.carrier n) (p : ℕ) (xs : List ℚ) : Prop where
  room : p+xs.length < n
  read : ∀ i : Fin xs.length, D.get (x,p+i.val) = xs[i.val]

private theorem Block.left {X n D x p xs ys} (h : @Block X n D x p (xs++ys)) : Block D x p xs := by
  have hlen := h.room; rw [List.length_append] at hlen
  refine ⟨by omega,fun i ↦ ?_⟩
  have eq := h.read ⟨i.val,by simp; omega⟩
  simpa [List.getElem_append_left i.isLt] using eq

private theorem Block.right {X n D x p xs ys} (h : @Block X n D x p (xs++ys)) : Block D x (p+xs.length) ys := by
  refine ⟨by simpa [Nat.add_assoc] using h.room,fun i ↦ ?_⟩
  have eq := h.read ⟨xs.length+i.val,by simp [i.isLt]⟩
  simpa [List.getElem_append_right,Nat.add_assoc] using eq

private theorem Block.cons {X n D x p q xs} (h : @Block X n D x p (q::xs)) : D.get (x,p) = q := by
  simpa using h.read ⟨0,by simp⟩

private theorem Block.rest {X n D x p q xs} (h : @Block X n D x p (q::xs)) : Block D x (p+1) xs :=
  Block.right (xs := [q]) h

private theorem Block.array {X n D x p k} (f : Fin k → ℚ) (h : @Block X n D x p (List.ofFn f)) (i : Fin k) :
    D.get (x,p+i.val) = f i := by
  simpa using h.read ⟨i.val,by simpa using i.isLt⟩

private theorem Block.flat {X n D x p α} {l : List α} {code : α → List ℚ} (h : @Block X n D x p (l.flatMap code))
    (i : Fin l.length) : Block D x (listPos code p l i.val) (code l[i.val]) := by
  have decomp := congrArg (List.flatMap code) (List.take_append_drop (i.val+1) l).symm
  rw [List.take_succ_eq_append_getElem i.isLt] at decomp
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at decomp
  rw [decomp,List.append_assoc] at h
  exact h.right.left

private theorem rawBlock (xs : List ℚ) : Block rawRead (rawInput xs) 0 xs := by
  have room : xs.length < Query.span xs := by unfold Query.span; ring_nf; omega
  refine ⟨by omega,fun i ↦ ?_⟩
  simpa [i.isLt] using rawRead_spec xs (i.isLt.trans room)

private def displayTag {e} : Display e → ℕ
  | .graphic .. => 0
  | .cographic .. => 1
  | .matrix .. => 2

private def displayDim {e} : Display e → ℕ
  | .graphic v _ | .cographic v _ | .matrix v _ => v

private def payload {e} : Display e → List ℚ
  | .graphic _ G | .cographic _ G => IntegerTape.idArray G.tail ++ IntegerTape.idArray G.head
  | .matrix _ A => RationalSolve.rowMajor (A.map (fun z ↦ (z : ℚ)))

private def bits (a : Bool) : ℚ := if a then 1 else 0

private theorem record_eq (b : Bag) : b.encode =
    [(b.id : ℚ),(b.edges : ℚ)] ++ List.ofFn (fun i ↦ (b.label i : ℚ)) ++
    List.ofFn (fun i ↦ bits (b.neg i)) ++ ([(displayTag b.rep : ℚ),(displayDim b.rep : ℚ)] ++ payload b.rep) := by
  cases h : b.rep <;> simp [Bag.encode,h,displayTag,displayDim,payload,bits,List.append_assoc]

private theorem record_length (b : Bag) : b.encode.length = 4+2*b.edges+
    (if displayTag b.rep = 2 then displayDim b.rep*b.edges else 2*b.edges) := by
  cases h : b.rep <;> simp [record_eq,h,displayTag,displayDim,payload,IntegerTape.idArray] <;> omega

private structure BagCells {X n} (D : Reader X) (x : X.carrier n) (p : ℕ) (b : Bag) : Prop where
  space : p+b.encode.length < n
  id : D.get (x,p) = (b.id : ℚ)
  edges : D.get (x,p+1) = (b.edges : ℚ)
  label : ∀ i : Fin b.edges, D.get (x,p+2+i.val) = (b.label i : ℚ)
  sign : ∀ i : Fin b.edges, D.get (x,p+2+b.edges+i.val) = bits (b.neg i)
  tag : D.get (x,p+2+2*b.edges) = (displayTag b.rep : ℚ)
  dim : D.get (x,p+3+2*b.edges) = (displayDim b.rep : ℚ)
  body : Block D x (p+4+2*b.edges) (payload b.rep)

private theorem Block.bag {X n D x p b} (h : @Block X n D x p (Bag.encode b)) : BagCells D x p b := by
  have room := h.room
  rw [record_eq] at h
  have H := h.left.left.left
  have L := h.left.left.right
  have S := h.left.right
  have B := h.right
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn] at L S B
  have pos : p + (0+1+1+b.edges+b.edges) = p+2+2*b.edges := by omega
  rw [pos] at B
  refine ⟨room,H.cons,H.rest.cons,L.array _,?_,B.cons,?_,?_⟩
  · simpa only [← Nat.add_assoc] using S.array _
  · simpa only [show p+2+2*b.edges+1 = p+3+2*b.edges by omega] using B.rest.cons
  · have t := B.rest.rest
    change Block D x (p+2+2*b.edges+1+1) (payload b.rep) at t
    rwa [show p+2+2*b.edges+1+1 = p+4+2*b.edges by omega] at t

private noncomputable def shifted {X} (D : Reader X) (off : NatVal (X ×ₚ natural)) : Reader X :=
  D ⊚ pair fst (add snd off)

private noncomputable def edgeCount {X} (D : Reader X) := ordinal (shifted D (num 1))

private noncomputable def tagValue {X} (D : Reader X) := shifted D (add (num 2) (mul (num 2) (edgeCount D)))

private noncomputable def dimValue {X} (D : Reader X) := shifted D (add (num 3) (mul (num 2) (edgeCount D)))

private noncomputable def bagNext {X} (D : Reader X) : NatVal (X ×ₚ natural) :=
  let e := rat (edgeCount D)
  let two := rat (num 2)
  let extra := choose (eq (tagValue D) two) (times (dimValue D) e) (times two e)
  ordinal (plus (plus (rat snd) (rat (num 4))) (plus (times two e) extra))

private theorem BagCells.edge {X n D x p b} (h : @BagCells X n D x p b) : (edgeCount D).get (x,p) = b.edges :=
  ordinal_spec (by have := h.space; have := (Playback.bag_length b).1; omega) h.edges

private theorem BagCells.display {X n D x p b} (h : @BagCells X n D x p b) :
    (tagValue D).get (x,p) = (displayTag b.rep : ℚ) ∧ (dimValue D).get (x,p) = (displayDim b.rep : ℚ) := by
  change D.get (x,p+(2+2*(edgeCount D).get (x,p))) = _ ∧ D.get (x,p+(3+2*(edgeCount D).get (x,p))) = _
  simpa only [h.edge,← Nat.add_assoc] using And.intro h.tag h.dim

private theorem BagCells.next {X n D x p b} (h : @BagCells X n D x p b) : (bagNext D).get (x,p) = p+b.encode.length := by
  apply ordinal_spec h.space
  simp only [plus,rat,snd,num,times,choose,eq,one_mul,Nat.cast_ofNat] at ⊢
  simp only [h.edge,h.display.1,h.display.2,record_length,Nat.cast_inj,Nat.cast_ite,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases ht : displayTag b.rep = 2
  · simp only [ht,Nat.cast_ofNat,ite_true]; ring
  · have hq : (displayTag b.rep : ℚ) ≠ 2 := by exact_mod_cast ht
    simp only [ht,hq,ite_false]; ring

private structure LinkCells {X n} (D : Reader X) (x : X.carrier n) (p : ℕ) (l : Link) : Prop where
  space : p+l.encode.length < n
  id : D.get (x,p) = (l.id : ℚ)
  left : D.get (x,p+1) = (l.left : ℚ)
  right : D.get (x,p+2) = (l.right : ℚ)
  size : D.get (x,p+3) = (l.keys.length : ℚ)
  keys : ∀ i : Fin l.keys.length, D.get (x,p+4+i.val) = (l.keys[i.val] : ℚ)

private theorem Block.link {X n D x p l} (h : @Block X n D x p (Link.encode l)) : LinkCells D x p l := by
  have K := h.right
  refine ⟨h.room,h.cons,h.rest.cons,h.rest.rest.cons,h.rest.rest.rest.cons,fun i ↦ ?_⟩
  simpa [Link.encode] using K.read ⟨i.val,by simp [i.isLt]⟩

private noncomputable def linkNext {X} (D : Reader X) : NatVal (X ×ₚ natural) :=
  add (add snd (num 4)) (ordinal (shifted D (num 3)))

private theorem LinkCells.next {X n D x p l} (h : @LinkCells X n D x p l) :
    (linkNext D).get (x,p) = p+l.encode.length := by
  have space := h.space
  simp [Link.encode] at space ⊢
  change p+4+(ordinal (shifted D (num 3))).get (x,p) = _
  rw [ordinal_spec (a := shifted D (num 3)) (x := (x,p)) (by omega : l.keys.length < n) h.size]
  omega

private structure TreeCells {X n} (D : Reader X) (x : X.carrier n) (k : ℕ) (T : SumTree) : Prop where
  header : Block D x 0 [(k:ℚ),(T.bags.length:ℚ),(T.links.length:ℚ)]
  bags : Block D x 3 (T.bags.flatMap Bag.encode)
  links : Block D x (3+(T.bags.flatMap Bag.encode).length) (T.links.flatMap Link.encode)

private theorem Block.tree {X n D x k T} (h : @Block X n D x 0 (SumTree.encode T k)) : TreeCells D x k T :=
  ⟨h.left.left,h.left.right,by
    have t := h.right
    change Block D x (0 + ([(k : ℚ),(T.bags.length : ℚ),(T.links.length : ℚ)] ++ T.bags.flatMap Bag.encode).length) _ at t
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at t
    exact t⟩

private noncomputable def readConst {X} (D : Reader X) (p : ℕ) : Rat X := D ⊚ pair (.id _) (num p)
private noncomputable def bagCount {X} (D : Reader X) : NatVal X := ordinal (readConst D 1)
private noncomputable def linkCount {X} (D : Reader X) : NatVal X := ordinal (readConst D 2)
private noncomputable def bagPlace {X} (D : Reader X) := location (num 3) (bagNext D)
private noncomputable def linkStart {X} (D : Reader X) : NatVal X := bagPlace D ⊚ pair (.id _) (bagCount D)
private noncomputable def linkPlace {X} (D : Reader X) := location (linkStart D) (linkNext D)

private theorem TreeCells.bagRoom {X n D x k T} (h : @TreeCells X n D x k T) : T.bags.length < n := by
  have space := h.bags.room
  have len := (Playback.bags_length T.bags).1
  omega

private theorem TreeCells.linkRoom {X n D x k T} (h : @TreeCells X n D x k T) : T.links.length < n := by
  have space := h.links.room
  have len := Playback.links_length T.links
  omega

private theorem TreeCells.counts {X n D x k T} (h : @TreeCells X n D x k T) :
    (readConst D 0).get x = (k:ℚ) ∧ (bagCount D).get x = T.bags.length ∧ (linkCount D).get x = T.links.length :=
  ⟨h.header.cons,ordinal_spec h.bagRoom h.header.rest.cons,ordinal_spec h.linkRoom h.header.rest.rest.cons⟩

private theorem TreeCells.bagPos {X n D x k T} (h : @TreeCells X n D x k T) {j} (hj : j ≤ T.bags.length) :
    (bagPlace D).get (x,j) = listPos Bag.encode 3 T.bags j := by
  apply location_spec x (num 3) (bagNext D) _ (l := T.bags.length) _ _ _ (lt_of_le_of_lt hj h.bagRoom) hj
  · exact fun i _ ↦ (listPos_bound _ _ _ _).trans_lt h.bags.room
  · simp [num,listPos]
  · intro a ha
    rw [listPos_step Bag.encode 3 T.bags ha]; exact (h.bags.flat ⟨a,ha⟩).bag.next

private theorem TreeCells.linkBegin {X n D x k T} (h : @TreeCells X n D x k T) :
    (linkStart D).get x = 3+(T.bags.flatMap Bag.encode).length := by
  change (bagPlace D).get (x,(bagCount D).get x) = _
  rw [h.counts.2.1,h.bagPos le_rfl]; simp [listPos]

private theorem TreeCells.linkPos {X n D x k T} (h : @TreeCells X n D x k T) {j} (hj : j ≤ T.links.length) :
    (linkPlace D).get (x,j) = listPos Link.encode (3+(T.bags.flatMap Bag.encode).length) T.links j := by
  let p := 3+(T.bags.flatMap Bag.encode).length
  apply location_spec x (linkStart D) (linkNext D) _ (l := T.links.length) _ _ _ (lt_of_le_of_lt hj h.linkRoom) hj
  · exact fun i _ ↦ (listPos_bound _ _ _ _).trans_lt h.links.room
  · simpa [listPos] using h.linkBegin
  · intro a ha
    rw [listPos_step Link.encode p T.links ha]; exact (h.links.flat ⟨a,ha⟩).link.next

private theorem connected_vertex_bound {G : Graph v e} (h : G.Connected) : v ≤ 2*e+1 := by
  by_cases hv : v = 0
  · omega
  let z : Fin v := ⟨0,Nat.pos_of_ne_zero hv⟩
  let f : Option (Fin e ⊕ Fin e) → Fin v := fun t ↦ t.elim z (Sum.elim G.tail G.head)
  have onto : Function.Surjective f := by
    intro w
    by_contra missing
    have none (t) : f t ≠ w := fun eq ↦ missing ⟨t,eq⟩
    have unhit {a b} (walk : G.joined univ a b) : a = w ↔ b = w := by
      induction walk with
      | rel a b he =>
        obtain ⟨i,_,rfl,rfl⟩ := he
        exact iff_of_false (none (some (.inl i))) (none (some (.inr i)))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ij => exact ih.trans ij
    exact none .none ((unhit (h z w)).mpr rfl)
  have le := Nat.card_le_card_of_surjective f onto
  simpa [Nat.card_eq_fintype_card,two_mul] using le

/-- A bag pointer and a local occurrence address the graph encoded in that
bag. The graph vertex count is explicitly retained. Connectivity bounds this
count even when the input header itself uses an unrestricted rational cell. -/
private noncomputable def offsetCell {X} (D : Reader X) (q : NatVal ((X ×ₚ natural) ×ₚ natural)) :
    Rat ((X ×ₚ natural) ×ₚ natural) :=
  D ⊚ pair (fst ⊚ fst) (add (snd ⊚ fst) q)

private noncomputable def slotLabel {X} (D : Reader X) := offsetCell D (add (num 2) snd)
private noncomputable def slotSign {X} (D : Reader X) :=
  nz (offsetCell D (add (add (num 2) (edgeCount D ⊚ fst)) snd))

private noncomputable def bagGraph {X} (D : Reader X) : Network (X ×ₚ natural) :=
  let e := edgeCount D ⊚ fst
  let a := add (num 4) (mul (num 2) e)
  ⟨ordinal (dimValue D),edgeCount D,ordinal (offsetCell D (add a snd)),ordinal (offsetCell D (add (add a e) snd))⟩

private theorem BagCells.label_spec {X n D x p b} (h : @BagCells X n D x p b) (i : Fin b.edges) :
    (slotLabel D).get ((x,p),i.val) = (b.label i : ℚ) := by
  change D.get (x,p+(2+i.val)) = _; simpa only [Nat.add_assoc] using h.label i

private theorem BagCells.sign_spec {X n D x p b} (h : @BagCells X n D x p b) (i : Fin b.edges) :
    (slotSign D).get ((x,p),i.val) ↔ b.neg i = true := by
  change D.get (x,p+(2+(edgeCount D).get (x,p)+i.val)) ≠ 0 ↔ _
  rw [h.edge,← Nat.add_assoc,← Nat.add_assoc,h.sign]
  cases b.neg i <;> simp [bits]

private theorem BagCells.network {X n D x p b} (h : @BagCells X n D x p b) {G : Graph v b.edges}
    (he : b.rep = .graphic v G ∨ b.rep = .cographic v G) (hc : G.Connected) :
    (bagGraph D).Presents (x,p) G := by
  have hh : payload b.rep = IntegerTape.idArray G.tail ++ IntegerTape.idArray G.head := by rcases he with ha|ha <;> simp [ha,payload]
  have vd : displayDim b.rep = v := by rcases he with ha|ha <;> simp [ha,displayDim]
  have el : b.edges < n := by have := h.space; have := (Playback.bag_length b).1; omega
  have vl : v < n := by have := h.space; have := (Playback.bag_length b).1; have := connected_vertex_bound hc; omega
  have body := h.body
  rw [hh] at body
  refine ⟨vl.le,el.le,ordinal_spec vl (vd ▸ h.display.2),h.edge,?_,?_⟩
  · intro i
    apply ordinal_spec ((G.tail i).isLt.trans vl)
    change D.get (x,p+(4+2*(edgeCount D).get (x,p)+i.val)) = _
    rw [h.edge,← Nat.add_assoc,← Nat.add_assoc]; exact body.left.array _ i
  · intro i
    apply ordinal_spec ((G.head i).isLt.trans vl)
    change D.get (x,p+(4+2*(edgeCount D).get (x,p)+(edgeCount D).get (x,p)+i.val)) = _
    rw [h.edge,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    simpa [IntegerTape.idArray] using body.right.array (fun k ↦ ((G.head k).val : ℚ)) i

private structure SignedCore {X : Shape} (D : Network X) (cls : NatVal (X ×ₚ natural))
    (sign : Test (X ×ₚ natural)) {n} (x : X.carrier n) {b : Bag} (K : Core b) : Prop where
  graph : D.Presents x K.graph
  code : ∀ i : Fin b.edges, cls.get (x,i.val) = classValue (K.cls i)
  signs : ∀ i : Fin b.edges, sign.get (x,i.val) ↔ K.neg i = true

/-! Ordered collections used for the tree, slots, links and encoded records.
Their selectors refer to current list positions. The numerical value of an
original bag ID, link ID or label is never used as a loop bound. -/

private noncomputable def sub {X} (a b : NatVal X) : NatVal X :=
  ⟨fun x ↦ a.get x-b.get x,fun {α G f} pos h ↦ by
    classical
    have t := Query.scalar_choose ((less a b).paid pos h) ((rat (num 0)).paid pos h)
      ((minus (rat a) (rat b)).paid pos h)
    apply scalar_congr t
    intro y
    simp only [less,num,rat,minus,Nat.cast_zero]
    by_cases ht : a.get (f y) < b.get (f y)
    · simp [ht,Nat.sub_eq_zero_of_le ht.le]
    · simp [ht,Nat.cast_sub (Nat.le_of_not_gt ht)]⟩

private noncomputable def minimum {X} (a b : NatVal X) : NatVal X :=
  (cond (less a b) a b).cast (fun x ↦ min (a.get x) (b.get x)) (by
    intro n x
    by_cases h : a.get x < b.get x
    · simp [cond,less,h,min_eq_left h.le]
    · simp [cond,less,h,min_eq_right (Nat.le_of_not_gt h)])

private noncomputable def partialSum {n : ℕ} (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, min n (f i)

private noncomputable def sumNat {X} (a : NatVal (X ×ₚ natural)) : NatVal X :=
  ⟨fun {n} x ↦ partialSum (n := n) (fun i ↦ a.get (x,i)) n,fun {α G f} pos h ↦ by
    let s (x : α) (k : ℕ) := partialSum (n := (G.par x).rows) (fun i ↦ a.get (f x,i)) k
    let S : (x : α) → ℕ → Grid (G.par x) .unit .unit := fun x k ↦ TapeData.Uniform.scalar (s x k : ℚ)
    let sz := Rate.arg+Rate.arg+2
    have bound (x : α) (k : ℕ) (hk : k ≤ (G.par x).rows) : RationalTape.ratSize (s x k : ℚ) ≤ width sz (G.par x).space := by
      let n := (G.par x).rows
      have le : s x k ≤ k*n := by
        calc
          _ ≤ ∑ _ ∈ Finset.range k, n := Finset.sum_le_sum (fun _ _ ↦ min_le_left ..)
          _ = _ := by simp
      have len : (s x k).size ≤ (n*n).size := Nat.size_le_size (le.trans (Nat.mul_le_mul_right n hk))
      have mul := Nat.size_mul_le n n
      have room : n.size ≤ (G.par x).space := (G.par x).dim_size .row
      rw [TapeData.natSize]; simp only [sz,width_add,width_num,width]; omega
    change Scalar G (fun x ↦ (s x (G.par x).rows : ℚ))
    apply computes_iterate (G := G) (a := .unit) (b := .unit) .row S ⟨sz,fun x k hk _ _ ↦ bound x k hk⟩
    · simpa only [S,s,partialSum,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,RationalTape.Literal.value] using scalar_const G .zero
    · intro acc idx
      let H := stageCtx G .row S acc idx
      have mem := stage_value G .row S acc idx ⟨sz,fun t _ _ ↦ bound t.x t.i.val t.i.isLt.le⟩
      have val := (minimum dim a).paid (G := H) (f := fun t ↦ (f t.x,t.i.val)) (fun t ↦ pos t.x)
        ⟨X.stage h .row S acc idx,stage_index G .row S acc idx⟩
      apply scalar_congr (scalar_add (G := H) (f := fun t ↦ (s t.x t.i.val : ℚ)) mem val)
      intro t
      simp only [minimum,Map.cast,dim,s,partialSum,Finset.sum_range_succ,Nat.cast_add]; rfl⟩

private structure Vec (X Y : Shape) where
  len : NatVal X
  item : Map (X ×ₚ natural) Y

private def Vec.pull {X Y Z} (v : Vec X Y) (f : Map Z X) : Vec Z Y :=
  ⟨v.len ⊚ f,v.item ⊚ pair (f ⊚ fst) snd⟩

private def Vec.map {X Y Z} (v : Vec X Y) (f : Map ((X ×ₚ natural) ×ₚ Y) Z) : Vec X Z :=
  ⟨v.len,f ⊚ pair (.id _) v.item⟩

private structure Vec.Shows {X Y n} (v : Vec X Y) (x : X.carrier n) {α : Type}
    (R : Y.carrier n → α → Prop) (xs : List α) : Prop where
  room : xs.length < n
  length : v.len.get x = xs.length
  at_ : ∀ i : Fin xs.length, R (v.item.get (x,i.val)) xs[i.val]

private theorem Vec.Shows.pull {X Y Z n v x α R xs} (f : Map Z X)
    (h : @Vec.Shows X Y n v (f.get x) α R xs) : (v.pull f).Shows x R xs := ⟨h.room,h.length,h.at_⟩

private structure Mux (Y : Shape) where
  branch {X} (p : Test X) (a b : Map X Y) : Map X Y
  yes {X n} (p : Test X) (a b : Map X Y) (x : X.carrier n) : p.get x → (branch p a b).get x = a.get x
  no {X n} (p : Test X) (a b : Map X Y) (x : X.carrier n) : ¬ p.get x → (branch p a b).get x = b.get x

private noncomputable def ratMux : Mux rational :=
  ⟨choose,fun _ _ _ _ h ↦ if_pos h,fun _ _ _ _ h ↦ if_neg h⟩
private noncomputable def natMux : Mux natural :=
  ⟨cond,fun _ _ _ _ h ↦ if_pos h,fun _ _ _ _ h ↦ if_neg h⟩
private noncomputable def prodMux {Y Z} (a : Mux Y) (b : Mux Z) : Mux (Y ×ₚ Z) :=
  ⟨fun p u v ↦ pair (a.branch p (fst ⊚ u) (fst ⊚ v)) (b.branch p (snd ⊚ u) (snd ⊚ v)),
    fun p u v x h ↦ Prod.ext (a.yes p _ _ x h) (b.yes p _ _ x h),
    fun p u v x h ↦ Prod.ext (a.no p _ _ x h) (b.no p _ _ x h)⟩

private noncomputable def Vec.append {X Y} (m : Mux Y) (a b : Vec X Y) : Vec X Y :=
  ⟨add a.len b.len,m.branch (less snd (a.len ⊚ fst)) a.item (b.item ⊚ pair fst (sub snd (a.len ⊚ fst)))⟩

private theorem Vec.Shows.append {X Y n a b x α R xs ys} (m : Mux Y)
    (ha : @Vec.Shows X Y n a x α R xs) (hb : b.Shows x R ys) (room : xs.length+ys.length < n) :
    (a.append m b).Shows x R (xs++ys) := by
  refine ⟨by simpa,by simp [Vec.append,add,ha.length,hb.length],fun j ↦ ?_⟩
  let test : Test (X ×ₚ natural) := less snd (a.len ⊚ fst)
  let right := b.item ⊚ pair fst (sub snd (a.len ⊚ fst))
  change R ((m.branch test a.item right).get (x,j.val)) _
  by_cases hj : j.val < xs.length
  · rw [List.getElem_append_left hj,m.yes test a.item right (x,j.val) (show j.val < a.len.get x by rwa [ha.length])]
    exact ha.at_ ⟨j.val,hj⟩
  · have off : j.val-xs.length < ys.length := by have := j.isLt; simp at this; omega
    rw [List.getElem_append_right (Nat.le_of_not_gt hj),m.no test a.item right (x,j.val) (show ¬ j.val < a.len.get x by rwa [ha.length])]
    change R (b.item.get (x,j.val-a.len.get x)) _
    exact (congrArg (fun k ↦ b.item.get (x,j.val-k)) ha.length).symm ▸ hb.at_ ⟨_,off⟩

private theorem sumNat_spec {X n} (a : NatVal (X ×ₚ natural)) (x : X.carrier n) {k : ℕ}
    (hk : k ≤ n) (f : ℕ → ℕ) (inside : ∀ i < k, a.get (x,i) = f i ∧ f i ≤ n)
    (outside : ∀ i < n, k ≤ i → a.get (x,i) = 0) :
    (sumNat a).get x = ∑ i ∈ Finset.range k, f i := by
  change (∑ i ∈ Finset.range n, min n (a.get (x,i))) = _
  rw [← Finset.sum_subset (s₁ := Finset.range k) (Finset.range_mono hk) (fun i hin hnk ↦ by
    simp only [Finset.mem_range,not_lt] at hin hnk
    rw [outside i hin hnk,Nat.min_zero])]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨eq,bd⟩ := inside i (Finset.mem_range.mp hi)
  rw [eq,min_eq_right bd]

private noncomputable def chunkPrefix {X} (len : NatVal X) (sizes : NatVal (X ×ₚ natural)) :
    NatVal (X ×ₚ natural) :=
  let i := snd
  let x := fst ⊚ fst
  sumNat (cond (both (less i (snd ⊚ fst)) (less i (len ⊚ x))) (sizes ⊚ pair x i) (num 0))

private def before {α} (ss : List (List α)) (i : ℕ) : ℕ := ((ss.take i).flatten).length

private theorem before_succ {α} (ss : List (List α)) {i} (hi : i < ss.length) :
    before ss (i+1) = before ss i + ss[i].length := by
  unfold before; rw [List.take_succ_eq_append_getElem hi,List.flatten_append,List.length_append]; simp

private theorem before_mono {α} (ss : List (List α)) : Monotone (before ss) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < ss.length
  · rw [before_succ ss hi]; omega
  · simp [before,List.take_of_length_le (Nat.le_of_not_gt hi),List.take_of_length_le (show ss.length ≤ i+1 by omega)]

private theorem chunkPrefix_spec {X n α} (x : X.carrier n) (len : NatVal X) (sizes : NatVal (X ×ₚ natural))
    (ss : List (List α)) (hl : len.get x = ss.length) (room : ss.length < n)
    (sizesOk : ∀ i : Fin ss.length, sizes.get (x,i.val) = ss[i.val].length ∧ ss[i.val].length ≤ n)
    {j : ℕ} (hj : j ≤ ss.length) : (chunkPrefix len sizes).get (x,j) = before ss j := by
  let f (i : ℕ) := (ss[i]?.getD []).length
  trans ∑ i ∈ Finset.range j, f i
  · apply sumNat_spec _ _ (hj.trans room.le)
    · intro i hi
      have he : i < ss.length := hi.trans_le hj
      have hh := sizesOk ⟨i,he⟩
      simp only [cond,both,less,snd,fst,Map.comp,pair,hl,hi,he,and_self,ite_true,f,List.getElem?_eq_getElem he,
        Option.getD_some]
      exact hh
    · intro i _ hi
      simp [cond,both,less,snd,fst,Map.comp,num,Nat.not_lt_of_ge hi]
  · induction j with
    | zero => simp [before]
    | succ j ih =>
      have jl : j < ss.length := by omega
      rw [Finset.sum_range_succ,before_succ ss jl,ih jl.le]
      simp [f,jl]

private noncomputable def chunkFor {X} (len : NatVal X) (sizes : NatVal (X ×ₚ natural)) :
    NatVal (X ×ₚ natural) :=
  let x := fst ⊚ fst
  first (both (less snd (len ⊚ x)) (less (snd ⊚ fst) (chunkPrefix len sizes ⊚ pair x (add snd (num 1)))))

private noncomputable def Vec.join {X Y} (len : NatVal X) (chunks : Vec (X ×ₚ natural) Y) : Vec X Y :=
  let j := chunkFor len chunks.len
  let p := pair fst j
  ⟨chunkPrefix len chunks.len ⊚ pair (.id _) len,chunks.item ⊚ pair p (sub snd (chunkPrefix len chunks.len ⊚ p))⟩

private theorem chunkFor_spec {X n α} (x : X.carrier n) (len : NatVal X) (sizes : NatVal (X ×ₚ natural))
    (ss : List (List α)) (hl : len.get x = ss.length) (room : ss.length < n)
    (sizesOk : ∀ i : Fin ss.length, sizes.get (x,i.val) = ss[i.val].length ∧ ss[i.val].length ≤ n)
    (j : Fin ss.length) (k : Fin ss[j.val].length) :
    (chunkFor len sizes).get (x,before ss j.val+k.val) = j.val := by
  apply first_valid (i := pad room.le j)
  · refine ⟨show j.val < len.get x by simpa only [hl] using j.isLt,?_⟩
    change before ss j.val+k.val < (chunkPrefix len sizes).get (x,j.val+1)
    rw [chunkPrefix_spec x len sizes ss hl room sizesOk j.isLt,before_succ ss j.isLt]
    omega
  · intro i hi
    obtain ⟨h,h'⟩ := hi
    change i.val < len.get x at h
    change before ss j.val+k.val < (chunkPrefix len sizes).get (x,i.val+1) at h'
    rw [hl] at h
    rw [chunkPrefix_spec x len sizes ss hl room sizesOk h] at h'
    change j.val ≤ i.val
    by_contra! lt
    have le : before ss (i.val+1) ≤ before ss j.val := before_mono ss (show i.val+1 ≤ j.val from lt)
    exact (not_lt_of_ge (le.trans (Nat.le_add_right ..))) h'

private theorem flatten_decomp {α} (ss : List (List α)) (j : Fin ss.length) :
    ss.flatten = (ss.take j.val).flatten ++ ss[j.val] ++ (ss.drop (j.val+1)).flatten := by
  have eq := congrArg List.flatten (List.take_append_drop (j.val+1) ss).symm
  rw [List.take_succ_eq_append_getElem j.isLt] at eq
  simpa only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] using eq

private theorem flatten_index {α} (ss : List (List α)) (i : Fin ss.flatten.length) :
    ∃ (j : Fin ss.length) (k : Fin ss[j.val].length), i.val = before ss j.val+k.val := by
  induction ss with
  | nil => simp at i; exact Fin.elim0 i
  | cons a ss ih =>
    by_cases h : i.val < a.length
    · exact ⟨⟨0,by simp⟩,⟨i.val,h⟩,by simp [before]⟩
    have le : i.val < a.length+ss.flatten.length := by simpa using i.isLt
    obtain ⟨j,k,eq⟩ := ih ⟨i.val-a.length,by omega⟩
    refine ⟨j.succ,k,?_⟩
    change i.val = before (a::ss) (j.val+1)+k.val
    simp only [before,List.take_succ_cons,List.flatten_cons,List.length_append] at *
    omega

private theorem Vec.join_shows {X Y n α} (x : X.carrier n) (len : NatVal X) (chunks : Vec (X ×ₚ natural) Y)
    (ss : List (List α)) (R : Y.carrier n → α → Prop) (hl : len.get x = ss.length) (room : ss.length < n)
    (inner : ∀ j : Fin ss.length, chunks.Shows (x,j.val) R ss[j.val]) (bound : ss.flatten.length < n) :
    (Vec.join len chunks).Shows x R ss.flatten := by
  have sizesOk (i : Fin ss.length) := And.intro (inner i).length (inner i).room.le
  have pref := fun {j} (hj : j ≤ ss.length) ↦ chunkPrefix_spec x len chunks.len ss hl room sizesOk hj
  refine ⟨bound,?_,fun i ↦ ?_⟩
  · change (chunkPrefix len chunks.len).get (x,len.get x) = _
    rw [hl,pref le_rfl]; simp [before]
  · obtain ⟨j,k,ix⟩ := flatten_index ss i
    let f := chunkFor len chunks.len
    have jx : f.get (x,i.val) = j.val := ix ▸ chunkFor_spec x len chunks.len ss hl room sizesOk j k
    change R (chunks.item.get ((x,f.get (x,i.val)),i.val-(chunkPrefix len chunks.len).get (x,f.get (x,i.val)))) _
    rw [jx,pref j.isLt.le,show i.val-before ss j.val = k.val by omega]
    have atElt : ss.flatten[i.val] = ss[j.val][k.val] := by
      have decomp := flatten_decomp ss j
      have eq := congrArg (fun l ↦ l[i.val]?) decomp
      apply Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans (eq.trans ?_))
      rw [ix]
      simp [before,List.getElem?_append,k.isLt]
    rw [atElt]; apply (inner j).at_ k

/-! A cut is identified by a link position. The side that contains vertex zero
is recovered by deletion reachability, so no subsets of vertices are
enumerated. -/

private structure Ports (X : Shape) where
  graph : Network X
  occ : NatVal X
  links : NatVal X
  triangle : Test (X ×ₚ natural)
  member : Test (X ×ₚ (natural ×ₚ natural))
  cls : NatVal (X ×ₚ natural)

private structure Ports.Presents {X n} (D : Ports X) (x : X.carrier n) {b : Bag} (K : Core b) (T : SumTree) : Prop where
  graph : D.graph.Presents x K.graph
  occRoom : b.edges ≤ n
  linkRoom : T.links.length ≤ n
  occ : D.occ.get x = b.edges
  links : D.links.get x = T.links.length
  tri : ∀ j : Fin T.links.length, D.triangle.get (x,j.val) ↔ T.links[j.val].incident b.id ∧ T.links[j.val].keys.length = 3
  mem : ∀ (j : Fin T.links.length) (i : Fin b.edges), D.member.get (x,j.val,i.val) ↔ b.label i ∈ T.links[j.val].labels
  cls : ∀ i : Fin b.edges, D.cls.get (x,i.val) = classValue (K.cls i)

private noncomputable def Ports.project {X} (D : Ports X) : Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst ⊚ fst
  let l := fst ⊚ snd ⊚ fst
  let j := snd ⊚ snd ⊚ fst
  let i := snd
  any (both (less i (D.occ ⊚ x)) (both (D.member ⊚ pair x (pair l i))
    (same (D.cls ⊚ pair x i) (add j (num 1)))))

private theorem Ports.Presents.project {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (l : Fin T.links.length) (j : Fin K.edges) :
    D.project.get (x,l.val,j.val) ↔ j ∈ K.projection T.links[l.val].labels := by
  change (∃ i : Fin n, i.val < D.occ.get x ∧ D.member.get (x,l.val,i.val) ∧ D.cls.get (x,i.val) = j.val+1) ↔ _
  rw [h.occ]
  have code (i : Fin b.edges) : D.cls.get (x,i.val) = j.val+1 ↔ K.cls i = some j := by
    rw [h.cls]; cases K.cls i <;> simp [classValue,Fin.ext_iff,eq_comm]
  constructor
  · rintro ⟨i,hi,hm,hc⟩
    let w : Fin b.edges := ⟨i.val,hi⟩
    exact ⟨w,(h.mem l w).mp hm,(code w).mp hc⟩
  · rintro ⟨i,hm,hc⟩
    exact ⟨pad h.occRoom i,i.isLt,(h.mem l i).mpr hm,(code i).mpr hc⟩

private noncomputable def Ports.without {X} (D : Ports X) : Test ((X ×ₚ natural) ×ₚ natural) :=
  neg (D.project ⊚ pair (fst ⊚ fst) (pair (snd ⊚ fst) snd))

private noncomputable def Ports.shore {X} (D : Ports X) : Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst
  let l := fst ⊚ snd
  let u := snd ⊚ snd
  nz (atCell (((D.graph.pull fst).reach D.without) ⊚ pair x l) (num 0) u)

private def initialSide {b} (K : Core b) (z : Fin K.verts) (l : Link) : Set (Fin K.verts) :=
  {u | K.graph.joined (K.projection l.labels)ᶜ z u}

private theorem Ports.Presents.shore {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (hk : K.models) (l : Fin T.links.length) (u : Fin K.verts) :
    D.shore.get (x,l.val,u.val) ↔ u ∈ initialSide K ⟨0,by have := hk.2.1; omega⟩ T.links[l.val] := by
  let p : Map (X ×ₚ natural) X := fst
  apply reach_spec (D := D.graph.pull p) (x := (x,l.val)) (h.graph.pull p) (keep := D.without)
    (S := (K.projection T.links[l.val].labels)ᶜ) (u := ⟨0,by have := hk.2.1; omega⟩) (w := u)
  intro i
  exact not_congr (h.project l i)

private theorem initialSide_cut {b} {K : Core b} (hk : K.models) (z : Fin K.verts) (l : Link)
    {S : Set (Fin K.verts)} (cutEq : K.projection l.labels = cut K.graph S) (size : (cut K.graph S).ncard = 3) :
    cut K.graph (initialSide K z l) = K.projection l.labels := by
  let A := initialSide K z l
  have hz : z ∈ A := .refl _
  have sub : cut K.graph A ⊆ K.projection l.labels := by
    intro i hi; by_contra hi'
    have r : K.graph.joined (K.projection l.labels)ᶜ (K.graph.tail i) (K.graph.head i) := .rel _ _ ⟨i,hi',rfl,rfl⟩
    exact hi ⟨fun hu ↦ .trans _ _ _ hu r,fun hw ↦ .trans _ _ _ hw (.symm _ _ r)⟩
  have ne : Aᶜ.Nonempty := by
    obtain ⟨i,hi⟩ := (Set.ncard_pos (cut K.graph S).toFinite).mp (by omega)
    by_contra! no
    have same (u : Fin K.verts) : z ∈ S ↔ u ∈ S := by
      apply joined_same_side (G := K.graph) (S := (cut K.graph S)ᶜ) Subset.rfl disjoint_compl_left
      have all : A = univ := by simpa using congrArg (fun U : Set (Fin K.verts) ↦ Uᶜ) no
      exact cutEq ▸ (show u ∈ A from all ▸ mem_univ _)
    exact hi ((same _).symm.trans (same _))
  have lower := Core.cut_lower hk ⟨z,hz⟩ ne
  apply Set.eq_of_subset_of_ncard_le sub
  rwa [cutEq,size]

private def within {X} (len : NatVal X) (p : Test (X ×ₚ natural)) := both (less snd (len ⊚ fst)) p
private def someBelow {X} (len : NatVal X) (p : Test (X ×ₚ natural)) := any (within len p)
private def allBelow {X} (len : NatVal X) (p : Test (X ×ₚ natural)) := neg (someBelow len (neg p))
private noncomputable def iffTest {X} (a b : Test X) : Test X := neg (complementBit a b)

private theorem someBelow_spec {X n} (len : NatVal X) (p : Test (X ×ₚ natural)) (x : X.carrier n)
    {m} (hm : m ≤ n) (hl : len.get x = m) :
    (someBelow len p).get x ↔ ∃ i : Fin m, p.get (x,i.val) := by
  change (∃ i : Fin n, i.val < len.get x ∧ p.get (x,i.val)) ↔ _
  rw [hl]
  exact ⟨fun ⟨i,hi,hp⟩ ↦ ⟨⟨i.val,hi⟩,hp⟩,fun ⟨i,hp⟩ ↦ ⟨pad hm i,i.isLt,hp⟩⟩

private theorem allBelow_spec {X n} (len : NatVal X) (p : Test (X ×ₚ natural)) (x : X.carrier n)
    {m} (hm : m ≤ n) (hl : len.get x = m) :
    (allBelow len p).get x ↔ ∀ i : Fin m, p.get (x,i.val) := by
  change (¬ (someBelow len (neg p)).get x) ↔ _
  rw [someBelow_spec _ _ _ hm hl]; simp [neg]

private theorem iffTest_spec {X n} (a b : Test X) (x : X.carrier n) : (iffTest a b).get x ↔ (a.get x ↔ b.get x) := by
  change (¬ (a.get x ∧ ¬ b.get x ∨ ¬ a.get x ∧ b.get x)) ↔ _; tauto

private theorem selected_spec {X n} (p : Test (X ×ₚ natural)) (x : X.carrier n) (ok : (any p).get x) :
    ∃ j : Fin n, (first p).get x = j.val ∧ p.get (x,j.val) := by
  let S : Set (Fin n) := {j | p.get (x,j.val)}
  have ex : S.Nonempty := ok
  let j := firstOf S ex
  have hj := first_mem S ex
  exact ⟨j,first_valid hj (fun _ ht ↦ first_le S ex ht),hj⟩

private noncomputable def Ports.star {X} (D : Ports X) : Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst ⊚ fst
  let l := fst ⊚ snd ⊚ fst
  let u := snd ⊚ snd ⊚ fst
  let i := snd
  let p := pair x i
  allBelow (D.graph.edges ⊚ fst) (iffTest (D.project ⊚ pair x (pair l i))
    (either (same (D.graph.tail ⊚ p) u) (same (D.graph.head ⊚ p) u)))

private theorem Ports.Presents.star {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (hk : K.models) (l : Fin T.links.length) (u : Fin K.verts) :
    D.star.get (x,l.val,u.val) ↔ K.projection T.links[l.val].labels = cut K.graph {u} := by
  rw [Ports.star,allBelow_spec (X := X ×ₚ (natural ×ₚ natural)) (D.graph.edges ⊚ fst) _ (x,l.val,u.val) h.graph.arcs h.graph.eSize]
  rw [Set.ext_iff]
  apply forall_congr'; intro i
  rw [iffTest_spec,singleton_crosses hk.2.2.1.1]
  change (D.project.get (x,l.val,i.val) ↔ D.graph.tail.get (x,i.val) = u.val ∨ D.graph.head.get (x,i.val) = u.val) ↔ _
  rw [h.project,h.graph.source,h.graph.target]; simp [Fin.ext_iff]

private noncomputable def Ports.centerTest {X} (D : Ports X) : Test ((X ×ₚ natural) ×ₚ natural) :=
  within (D.graph.verts ⊚ fst) (D.star ⊚ pair (fst ⊚ fst) (pair (snd ⊚ fst) snd))

private noncomputable def Ports.sameCut {X} (D : Ports X) : Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst ⊚ fst
  let l := fst ⊚ snd ⊚ fst
  let k := snd ⊚ snd ⊚ fst
  allBelow (D.graph.edges ⊚ fst) (iffTest (D.project ⊚ pair x (pair l snd)) (D.project ⊚ pair x (pair k snd)))

private theorem Ports.Presents.sameCut {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (l k : Fin T.links.length) : D.sameCut.get (x,l.val,k.val) ↔ K.projection T.links[l.val].labels = K.projection T.links[k.val].labels := by
  rw [Ports.sameCut,allBelow_spec (X := X ×ₚ (natural ×ₚ natural)) (D.graph.edges ⊚ fst) _ (x,l.val,k.val) h.graph.arcs h.graph.eSize]
  rw [Set.ext_iff]; apply forall_congr'; intro i
  rw [iffTest_spec]
  exact iff_congr (h.project l i) (h.project k i)

private noncomputable def Ports.otherMatch {X} (D : Ports X) : Test ((X ×ₚ natural) ×ₚ natural) :=
  let x := fst ⊚ fst
  let l := snd ⊚ fst
  both (neg (same l snd)) (both (D.triangle ⊚ pair x snd) (D.sameCut ⊚ pair x (pair l snd)))

private noncomputable def Ports.duplicate {X} (D : Ports X) : Test (X ×ₚ natural) :=
  someBelow (D.links ⊚ fst) D.otherMatch

private def isPort (T : SumTree) (b : Bag) (j : Fin T.links.length) : Prop :=
  T.links[j.val].incident b.id ∧ T.links[j.val].keys.length = 3

private theorem Ports.Presents.duplicate {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (l : Fin T.links.length) :
    D.duplicate.get (x,l.val) ↔ ∃ k : Fin T.links.length, l ≠ k ∧ isPort T b k ∧
      K.projection T.links[l.val].labels = K.projection T.links[k.val].labels := by
  rw [Ports.duplicate,someBelow_spec (X := X ×ₚ natural) (D.links ⊚ fst) _ (x,l.val) h.linkRoom h.links]
  apply exists_congr; intro k
  change (¬ l.val = k.val) ∧ D.triangle.get (x,k.val) ∧ D.sameCut.get (x,l.val,k.val) ↔ _
  rw [h.tri,h.sameCut]; simp only [isPort,Fin.val_inj]

private noncomputable def Ports.nontrivial {X} (D : Ports X) : Test (X ×ₚ natural) := neg (any D.centerTest)

private theorem Ports.Presents.nontrivial {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (hk : K.models) (l : Fin T.links.length) : D.nontrivial.get (x,l.val) ↔
    ¬ ∃ u, K.projection T.links[l.val].labels = cut K.graph {u} := by
  change (¬ (someBelow (X := X ×ₚ natural) (D.graph.verts ⊚ fst) (D.star ⊚ pair (fst ⊚ fst) (pair (snd ⊚ fst) snd))).get (x,l.val)) ↔ _
  rw [someBelow_spec (X := X ×ₚ natural) (D.graph.verts ⊚ fst) _ (x,l.val) h.graph.vertices h.graph.vSize]
  exact not_congr (exists_congr (fun u ↦ h.star hk l u))

private noncomputable def Ports.bad {X} (D : Ports X) : Test (X ×ₚ natural) :=
  within D.links (both D.triangle (either D.nontrivial D.duplicate))

private theorem Ports.Presents.bad {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (hk : K.models) (l : Fin T.links.length) :
    D.bad.get (x,l.val) ↔ isPort T b l ∧
      ((¬ ∃ u, K.projection T.links[l.val].labels = cut K.graph {u}) ∨ ∃ k : Fin T.links.length,
        l ≠ k ∧ isPort T b k ∧ K.projection T.links[l.val].labels = K.projection T.links[k.val].labels) := by
  change (l.val < D.links.get x ∧ D.triangle.get (x,l.val) ∧
    (D.nontrivial.get (x,l.val) ∨ D.duplicate.get (x,l.val))) ↔ _
  simp only [h.links,l.isLt,true_and,h.tri,h.nontrivial hk,h.duplicate,isPort]

private noncomputable def Ports.chosen {X} (D : Ports X) : NatVal X := first D.bad
private noncomputable def Ports.two {X} (D : Ports X) : Test X := D.nontrivial ⊚ pair (.id _) D.chosen
private noncomputable def Ports.boundary {X} (D : Ports X) : Test (X ×ₚ natural) :=
  let l := D.chosen ⊚ fst
  either (both (D.two ⊚ fst) (D.shore ⊚ pair fst (pair l snd)))
    (both (neg (D.two ⊚ fst)) (same snd (first D.centerTest ⊚ pair fst l)))

private theorem port_at {T b} (l : TriAt T b) :
    ∃ i : Fin T.links.length, T.links[i.val] = l.val ∧ isPort T b i := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp l.property.1
  exact ⟨⟨i,hi⟩,eq,show T.links[i].incident b.id ∧ T.links[i].keys.length = 3 by rw [eq]; exact l.property.2⟩

private def toPort {T b} (i : Fin T.links.length) (h : isPort T b i) : TriAt T b :=
  ⟨T.links[i.val],List.getElem_mem ..,h⟩

private theorem Ports.Presents.ready {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (no : ¬ (any D.bad).get x) : Ready (T := T) K := by
  have good (l : Fin T.links.length) (ht : isPort T b l) :
      (∃ u, K.projection T.links[l.val].labels = cut K.graph {u}) ∧
      ¬ ∃ k : Fin T.links.length, l ≠ k ∧ isPort T b k ∧ K.projection T.links[l.val].labels = K.projection T.links[k.val].labels := by
    have nb : ¬ D.bad.get (x,l.val) := fun hb ↦ no ⟨pad h.linkRoom l,hb⟩
    simpa [h.bad hk,ht] using nb
  have center (l : TriAt T b) : ∃ u, K.projection l.val.labels = cut K.graph {u} := by
    obtain ⟨i,eq,hi⟩ := port_at l; exact eq ▸ (good i hi).1
  choose f hf using center
  refine ⟨f,?_,hf⟩
  intro l k eq
  obtain ⟨i,ei,hi⟩ := port_at l
  obtain ⟨j,ej,hj⟩ := port_at k
  by_contra ne
  apply (good i hi).2
  exact ⟨j,fun he ↦ ne (Subtype.ext (ei.symm.trans (he ▸ ej))),hj,
    ei ▸ ej ▸ (hf l).trans (eq ▸ (hf k).symm)⟩

private structure CutPlan (O T : SumTree) {b : Bag} (K : Core b) where
  shore : Set (Fin K.verts)
  two : Bool
  size : (cut K.graph shore).ncard = 3
  charged : ∃ l ∈ chosenLinks (T := T) K shore, IsOld O l
  mode : (two = true ∧ 2 ≤ shore.ncard ∧ 2 ≤ shoreᶜ.ncard) ∨
    (two = false ∧ ∃ u, shore = {u} ∧ ∃ l ∈ chosenLinks (T := T) K shore,
      ∃ k ∈ chosenLinks (T := T) K shore, l.id ≠ k.id)

private noncomputable def CutPlan.site {n O T b} (B : Frame O T b) (P : CutPlan O T B.core) (hb : b ∈ T.bags)
    (ht : T.topology) (hl : T.labelling n) (har : Arity T) : Site n O T b := by
  let F := routeCut hl hb B.models B.cuts P.shore P.size
  let idx := cutOrder P.size
  have sides (p) (hp : p ∈ sideList P.two) : 2 ≤ (retained P.shore p).ncard ∧ (retained P.shore p)ᶜ.Nonempty := by
    rcases P.mode with ⟨tr,hs,hc⟩ | ⟨fa,u,one,_⟩
    · rw [tr] at hp
      rcases (by simpa [sideList] using hp : p = .left ∨ p = .right) with rfl | rfl
      · exact ⟨hs,(ncard_pos P.shoreᶜ.toFinite).mp (by omega)⟩
      · exact ⟨hc,by simpa [retained] using (ncard_pos P.shore.toFinite).mp (show 0 < P.shore.ncard by omega)⟩
    · rw [fa] at hp
      obtain rfl : p = .right := by simpa [sideList] using hp
      have count : 1+({u}ᶜ : Set (Fin B.core.verts)).ncard = B.core.verts := by simpa using ncard_add_ncard_compl ({u} : Set _)
      have := B.models.2.1
      simp only [retained,one,compl_compl,Set.singleton_nonempty,and_true]; omega
  exact ⟨hb,ht,hl,har,B,P.shore,P.size,P.two,F,idx,fun p hp ↦ makeCap B.models F idx P.size p (side_ne_mid hp)
    (sides p hp).1 (sides p hp).2,P.charged,P.mode⟩

private theorem side_large {b} {K : Core b} {S : Set (Fin K.verts)} (h : (cut K.graph S).ncard = 3)
    (hs : ¬ ∃ u, cut K.graph S = cut K.graph {u}) : 2 ≤ S.ncard ∧ 2 ≤ Sᶜ.ncard := by
  obtain ⟨i,hi⟩ := (ncard_pos (cut K.graph S).toFinite).mp (by omega)
  have h₁ := (ncard_pos S.toFinite).mpr (show S.Nonempty from ⟨_,shoreEnd_mem hi⟩)
  have h₂ := (ncard_pos Sᶜ.toFinite).mpr (show Sᶜ.Nonempty from ⟨_,shoreEnd_other (⟨i,hi⟩ : cut K.graph S)⟩)
  constructor
  · by_contra! small
    obtain ⟨u,hu⟩ := ncard_eq_one.mp (show S.ncard = 1 by omega)
    exact hs ⟨u,congrArg (cut K.graph) hu⟩
  · by_contra! small
    obtain ⟨u,hu⟩ := ncard_eq_one.mp (show Sᶜ.ncard = 1 by omega)
    exact hs ⟨u,(cut_compl ..).symm.trans (congrArg (cut K.graph) hu)⟩

private theorem Ports.Presents.plan {X n D x b O T} (B : Frame O T b) (h : @Ports.Presents X n D x b B.core T)
    (ht : T.topology) (yes : (any D.bad).get x) :
    ∃ P : CutPlan O T B.core, (D.two.get x ↔ P.two = true) ∧
      ∀ u : Fin B.core.verts, D.boundary.get (x,u.val) ↔ u ∈ P.shore := by
  let K := B.core
  obtain ⟨j,eqj,hb⟩ := selected_spec D.bad x yes
  have hj : j.val < T.links.length := by rw [← h.links]; exact hb.1
  let l : Fin T.links.length := ⟨j.val,hj⟩
  have eq : D.chosen.get x = l.val := eqj
  obtain ⟨port,choice⟩ := (h.bad B.models l).mp hb
  let t := toPort l port
  obtain ⟨C,hC,sC⟩ := B.cuts t
  have count : (K.projection T.links[l.val].labels).ncard = 3 := hC ▸ sC
  by_cases big : D.nontrivial.get (x,l.val)
  · have no := (h.nontrivial B.models l).mp big
    let z : Fin K.verts := ⟨0,by have := B.models.2.1; dsimp [K]; omega⟩
    let A := initialSide K z t.val
    have edge : cut K.graph A = K.projection t.val.labels := initialSide_cut B.models z t.val hC sC
    have size : (cut K.graph A).ncard = 3 := edge ▸ count
    have gs := side_large size (edge ▸ no)
    have old : IsOld O t.val := by_contra fun hn ↦ no (B.reserved t hn).1
    let P : CutPlan O T K := ⟨A,true,size,⟨t.val,⟨t.property.1,t.property.2.1,t.property.2.2,edge.symm⟩,old⟩,
      Or.inl ⟨rfl,gs⟩⟩
    have two : D.two.get x := by change D.nontrivial.get (x,D.chosen.get x); rwa [eq]
    refine ⟨P,iff_of_true two rfl,fun u ↦ ?_⟩
    change (D.two.get x ∧ D.shore.get (x,D.chosen.get x,u.val) ∨ ¬ D.two.get x ∧ _) ↔ _
    rw [eq]
    exact ⟨fun hh ↦ hh.elim (fun a ↦ (h.shore B.models l u).mp a.2) (fun a ↦ (a.1 two).elim),
      fun hu ↦ Or.inl ⟨two,(h.shore B.models l u).mpr hu⟩⟩
  · have has : (any D.centerTest).get (x,l.val) := not_not.mp big
    obtain ⟨v,ev,hit⟩ := selected_spec D.centerTest (x,l.val) has
    have hv : v.val < K.verts := by change v.val < B.core.verts; rw [← h.graph.vSize]; exact hit.1
    let u : Fin K.verts := ⟨v.val,hv⟩
    have star := (h.star B.models l u).mp hit.2
    obtain ⟨k,ne,pk,ep⟩ := choice.resolve_left (fun nh ↦ nh ⟨u,star⟩)
    let s := toPort k pk
    have diff : t.val.id ≠ s.val.id := by
      intro same
      have el := List.inj_on_of_nodup_map ht.2.2.1 t.property.1 s.property.1 same
      exact ne (List.nodup_iff_injective_getElem.mp (List.Nodup.of_map Link.id ht.2.2.1) el)
    have old : IsOld O t.val := by
      by_contra hn
      exact diff (congrArg (fun l : TriAt T b ↦ l.val.id) ((B.reserved t hn).2 s ep.symm).symm)
    have a : t.val ∈ chosenLinks (T := T) K {u} := ⟨t.property.1,t.property.2.1,t.property.2.2,star⟩
    have b' : s.val ∈ chosenLinks (T := T) K {u} := ⟨s.property.1,s.property.2.1,s.property.2.2,ep.symm.trans star⟩
    let P : CutPlan O T K := ⟨{u},false,star ▸ count,⟨t.val,a,old⟩,Or.inr ⟨rfl,u,rfl,t.val,a,s.val,b',diff⟩⟩
    have no : ¬ D.two.get x := by change ¬ D.nontrivial.get (x,D.chosen.get x); rwa [eq]
    refine ⟨P,iff_of_false no Bool.false_ne_true,fun w ↦ ?_⟩
    change (D.two.get x ∧ _ ∨ ¬ D.two.get x ∧ w.val = (first D.centerTest).get (x,D.chosen.get x)) ↔ w ∈ ({u}:Set _)
    simp only [no,eq,ev,false_and,not_false_eq_true,true_and,false_or,mem_singleton_iff]
    exact Fin.ext_iff (a := w) (b := u) |>.symm

/-! Uniform record construction. The encodings are combined as ordinary
lists, retaining the original order of opaque input and selected slots. -/

private def Vec.single {X Y} (a : Map X Y) : Vec X Y := ⟨num 1,a ⊚ fst⟩
private def Vec.empty {X Y} (fallback : Map X Y) : Vec X Y := ⟨num 0,fallback ⊚ fst⟩
private def Vec.entry {X Y} (v : Vec X Y) (i : NatVal X) := v.item ⊚ pair (.id _) i

private theorem Vec.single_shows {X Y n x α R y} (a : Map X Y) (room : 1 < n) (h : R (a.get x) y) :
    @Vec.Shows X Y n (Vec.single a) x α R [y] := by
  refine ⟨room,rfl,fun i ↦ ?_⟩
  have eq : i.val = 0 := Nat.eq_zero_of_le_zero (by simpa using i.isLt)
  simpa [eq,Vec.single,Map.comp,fst] using h

private theorem Vec.map_shows {X Y Z n v x α R ys} (h : @Vec.Shows X Y n v x α R ys)
    (f : Map ((X ×ₚ natural) ×ₚ Y) Z) {β} (g : α → β) (S : Z.carrier n → β → Prop)
    (hm : ∀ i : Fin ys.length, S (f.get ((x,i.val),v.item.get (x,i.val))) (g ys[i.val])) :
    (v.map f).Shows x S (ys.map g) := by
  refine ⟨by simpa using h.room,by simpa [Vec.map] using h.length,fun i ↦ ?_⟩
  simpa [Vec.map,pair,Map.id,Map.comp] using hm ⟨i.val,by simpa using i.isLt⟩

private noncomputable def Vec.select {X Y} (v : Vec X Y) (p : Test (X ×ₚ natural)) : Vec X Y :=
  Vec.join v.len ⟨cond p (num 1) (num 0),v.item ⊚ fst⟩

private theorem Vec.Shows.select {X Y n v x α R ys} (h : @Vec.Shows X Y n v x α R ys)
    (p : Test (X ×ₚ natural)) (f : α → Bool) (hp : ∀ i : Fin ys.length, p.get (x,i.val) ↔ f ys[i.val] = true)
    (room : 1 < n) : (v.select p).Shows x R (ys.filter f) := by
  let singleton (a : α) := if f a then [a] else []
  let ss := ys.map singleton
  have eql : ss.flatten = ys.filter f := by
    change (ys.map singleton).flatten = _
    clear hp h
    induction ys with
    | nil => rfl
    | cons a ys ih => cases ha : f a <;> simp [singleton,ha,ih]
  rw [← eql]
  apply Vec.join_shows (ss := ss)
  · simpa [ss] using h.length
  · simpa [ss] using h.room
  · intro j
    let i : Fin ys.length := ⟨j.val,by simpa [ss] using j.isLt⟩
    have ej : ss[j.val] = singleton ys[i.val] := List.getElem_map ..
    rw [ej]
    by_cases take : f ys[i.val] = true
    · have test := (hp i).mpr take
      simp only [singleton,take,ite_true]
      refine ⟨room,show (cond p (num 1) (num 0)).get (x,i.val) = 1 from if_pos test,?_⟩
      intro k
      have eq : k.val = 0 := by have lt : k.val < 1 := k.isLt; omega
      simp only [eq,List.getElem_cons_zero]; exact h.at_ i
    · have test := mt (hp i).mp take
      simp only [singleton,take,ite_false]
      exact ⟨Nat.zero_lt_of_lt room,if_neg test,fun k ↦ Fin.elim0 k⟩
  · rw [eql]; exact (List.length_filter_le ..).trans_lt h.room

private abbrev Record (X : Shape) := Vec X rational
private abbrev RecordShows {X n} (r : Record X) (x : X.carrier n) (ys : List ℚ) := r.Shows x (· = ·) ys

private def Raw.shows {n} (x : Raw.carrier n) (xs : List ℚ) : Prop :=
  x.2 = xs.length ∧ Block rawRead x 0 xs

private noncomputable def Record.pack {X} (r : Record X) : Map X Raw :=
  pair (grid (r.item ⊚ pair fst (snd ⊚ snd))) r.len

private theorem Record.pack_spec {X n} {r : Record X} {x : X.carrier n} {ys}
    (h : RecordShows r x ys) : Raw.shows (Record.pack r |>.get x) ys := by
  refine ⟨h.length,by simpa using h.room,fun i ↦ ?_⟩
  let z : Fin n := ⟨0,lt_of_le_of_lt (Nat.zero_le _) h.room⟩
  let j : Fin n := ⟨i.val,i.isLt.trans h.room⟩
  let w := (Record.pack r).get x
  change Query.lookup w.1 (z.val : ℚ) ((0+i.val : ℕ):ℚ) = _
  simp only [Nat.zero_add]
  exact (Query.lookup_at w.1 z j).trans (h.at_ i)

private noncomputable def rawRecord : Record Raw := ⟨snd,rawRead⟩

private theorem Raw.record {n} {x : Raw.carrier n} {xs} (h : Raw.shows x xs) : RecordShows rawRecord x xs :=
  ⟨by simpa using h.2.room,h.1,fun i ↦ by simpa [rawRecord] using h.2.read i⟩

private noncomputable def slice {X} (D : Reader X) (start len : NatVal X) : Record X :=
  ⟨len,D ⊚ pair fst (add (start ⊚ fst) snd)⟩

private noncomputable def tableMux : Mux table where
  branch p a b := grid (choose (p ⊚ fst)
    (atCell (a ⊚ fst) (fst ⊚ snd) (snd ⊚ snd)) (atCell (b ⊚ fst) (fst ⊚ snd) (snd ⊚ snd)))
  yes p a b x h := by
    ext i j
    simp only [grid,Matrix.of_apply,choose,Map.comp,fst,snd,atCell,Query.lookup_at]
    exact if_pos h
  no p a b x h := by
    ext i j
    simp only [grid,Matrix.of_apply,choose,Map.comp,fst,snd,h,if_false,atCell,Query.lookup_at]

private noncomputable def rawMux := prodMux tableMux natMux

private noncomputable def segmentRecord {X} (D : Reader X) (p : NatVal X) (next : NatVal (X ×ₚ natural)) : Map X Raw :=
  Record.pack (slice D p (sub (next ⊚ pair (.id _) p) p))

private noncomputable def gatherRecords {X} (D : Reader X) (len : NatVal X)
    (place next : NatVal (X ×ₚ natural)) : Vec X Raw :=
  let read := D ⊚ pair (fst ⊚ fst) snd
  let step := next ⊚ pair (fst ⊚ fst) snd
  ⟨len,segmentRecord read place step⟩

private theorem gather_spec {X n α} (D : Reader X) (len : NatVal X) (place next : NatVal (X ×ₚ natural))
    (x : X.carrier n) (xs : List α) (code : α → List ℚ) (room : xs.length < n) (length : len.get x = xs.length)
    (parts : ∀ i : Fin xs.length, let p := place.get (x,i.val); Block D x p (code xs[i.val]) ∧
      next.get (x,p) = p+(code xs[i.val]).length) :
    (gatherRecords D len place next).Shows x (fun w a ↦ Raw.shows w (code a)) xs := by
  refine ⟨room,length,fun i ↦ ?_⟩
  obtain ⟨ha,hb⟩ := parts i
  apply Record.pack_spec
  refine ⟨(Nat.le_add_left _ _).trans_lt ha.room,?_,fun j ↦ ?_⟩
  · change next.get (x,place.get (x,i.val)) - place.get (x,i.val) = _
    rw [hb,Nat.add_sub_cancel_left]
  · exact ha.read j

private noncomputable def bagsOf {X} (D : Reader X) := gatherRecords D (bagCount D) (bagPlace D) (bagNext D)
private noncomputable def linksOf {X} (D : Reader X) := gatherRecords D (linkCount D) (linkPlace D) (linkNext D)

private theorem TreeCells.gather {X n D x k T} (h : @TreeCells X n D x k T) :
    (bagsOf D).Shows x (fun w b ↦ Raw.shows w (Bag.encode b)) T.bags ∧
    (linksOf D).Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links := by
  constructor
  · apply gather_spec _ _ _ _ _ _ _ h.bagRoom h.counts.2.1
    intro i; rw [h.bagPos i.isLt.le]
    have hh := h.bags.flat i; exact ⟨hh,hh.bag.next⟩
  · apply gather_spec _ _ _ _ _ _ _ h.linkRoom h.counts.2.2
    intro i; rw [h.linkPos i.isLt.le]
    have hh := h.links.flat i; exact ⟨hh,hh.link.next⟩

/-! Capping the chosen shore retains the incident parent edges in their
original order. Vertex zero is the cap, and the other vertices are numbered
by increasing parent index. -/

private noncomputable def subsetEnum {X} (size : NatVal X) (inSet : Test (X ×ₚ natural)) : Enumeration X :=
  ⟨within size inSet⟩

private theorem subset_indexes {X n} (x : X.carrier n) (size : NatVal X) (p : Test (X ×ₚ natural))
    {m : ℕ} (room : m ≤ n) (len : size.get (n := n) x = m) (S : Set (Fin m)) (hp : ∀ i : Fin m, p.get (x,i.val) ↔ i ∈ S) :
    (subsetEnum size p).Indexes x (fun i : S ↦ i.val.val) := by
  refine ⟨Fin.val_injective.comp Subtype.val_injective,fun i ↦ i.val.isLt.trans_le room,?_⟩
  intro i
  change (i.val < size.get x ∧ p.get (x,i.val)) ↔ _
  rw [len]
  constructor
  · rintro ⟨hi,he⟩
    let a : Fin m := ⟨i.val,hi⟩
    exact ⟨⟨a,(hp a).mp he⟩,rfl⟩
  · rintro ⟨a,eq⟩; rw [← eq]; exact ⟨a.val.isLt,(hp a.val).mpr a.property⟩

private noncomputable def capVertices {X} (v : NatVal X) (shore : Test (X ×ₚ natural)) : Enumeration X :=
  let a := sub snd (num 1)
  ⟨either (same snd (num 0)) (both (less a (v ⊚ fst)) (shore ⊚ pair fst a))⟩

private theorem capVertices_spec {X n} (x : X.carrier n) (d : NatVal X) (P : Test (X ×ₚ natural)) {v : ℕ}
    (hv : v < n) (sz : d.get (n := n) x = v) (A : Set (Fin v)) (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A) :
    (capVertices d P).Indexes x (capKey A) := by
  refine ⟨capKey_inj A,?_,?_⟩
  · rintro (_|i)
    · exact lt_of_le_of_lt (Nat.zero_le _) hv
    · change i.val.val+1 < n; have := i.val.isLt; omega
  · intro i
    change (i.val = 0 ∨ (i.val-1 < d.get x ∧ P.get (x,i.val-1))) ↔ _
    rw [sz]
    constructor
    · rintro (z | ⟨bd,hit⟩)
      · exact ⟨none,z.symm⟩
      · by_cases z : i.val = 0
        · exact ⟨none,z.symm⟩
        · let u : Fin v := ⟨i.val-1,bd⟩
          exact ⟨some ⟨u,(ha u).mp hit⟩,show i.val-1+1=i.val by omega⟩
    · rintro ⟨(_|a),eq⟩
      · exact .inl eq.symm
      · change a.val.val+1 = i.val at eq
        rw [← eq,Nat.add_sub_cancel]; exact .inr ⟨a.val.isLt,(ha a.val).mpr a.property⟩

private noncomputable def vertexInCap {X} (v : NatVal X) (shore : Test (X ×ₚ natural)) : NatVal (X ×ₚ natural) :=
  (capVertices v shore).rank ⊚ pair fst (cond shore (add snd (num 1)) (num 0))

private theorem vertexInCap_spec {X n} (x : X.carrier n) (d : NatVal X) (P : Test (X ×ₚ natural)) {v : ℕ}
    (hv : v < n) (sz : d.get (n := n) x = v) (A : Set (Fin v)) (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A) (i : Fin v) :
    (vertexInCap d P).get (x,i.val) = (capVertex A i).val := by
  classical
  have E := capVertices_spec x d P hv sz A ha
  by_cases hi : i ∈ A
  · have hh := (ha i).mpr hi
    simp only [vertexInCap,Map.comp,pair,cond,fst,snd,hh,if_true,add,num,capVertex,dif_pos hi]
    exact E.rank (some ⟨i,hi⟩)
  · have hh := mt (ha i).mp hi
    simp only [vertexInCap,Map.comp,pair,cond,fst,snd,hh,if_false,num,capVertex,dif_neg hi]
    exact E.rank none

private noncomputable def Network.capEdges {X} (D : Network X) (P : Test (X ×ₚ natural)) : Enumeration X :=
  subsetEnum D.edges (either (P ⊚ pair fst D.tail) (P ⊚ pair fst D.head))

private theorem capEdges_spec {X n D x G} (h : @Network.Presents v e X n D x G) (P : Test (X ×ₚ natural))
    (A : Set (Fin v)) (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A) :
    (D.capEdges P).Indexes x (fun i : CapEdges G A ↦ i.val.val) := by
  apply subset_indexes x _ _ h.arcs h.eSize
  intro i
  change (P.get (x,D.tail.get (x,i.val)) ∨ P.get (x,D.head.get (x,i.val))) ↔ _
  rw [h.source,h.target,ha,ha]; rfl

private noncomputable def Network.cap {X} (D : Network X) (P : Test (X ×ₚ natural)) : Network X :=
  let old := pair fst (D.capEdges P).pick
  let q := vertexInCap D.verts P
  ⟨(capVertices D.verts P).size,(D.capEdges P).size,q ⊚ pair fst (D.tail ⊚ old),q ⊚ pair fst (D.head ⊚ old)⟩

private theorem cap_spec {X n D x G} (h : @Network.Presents v e X n D x G) (P : Test (X ×ₚ natural))
    (A : Set (Fin v)) (hv : v < n) (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A) :
    (D.cap P).Presents x (capGraph G A) := by
  have V := capVertices_spec x D.verts P hv h.vSize A ha
  have E := capEdges_spec h P A ha
  refine ⟨V.bound,E.bound,V.size,E.size,?_,?_⟩
  · intro i
    change (vertexInCap D.verts P).get (x,D.tail.get (x,(D.capEdges P).pick.get (x,i.val))) = _
    rw [E.pick i,h.source]; exact vertexInCap_spec x _ _ hv h.vSize A ha _
  · intro i
    change (vertexInCap D.verts P).get (x,D.head.get (x,(D.capEdges P).pick.get (x,i.val))) = _
    rw [E.pick i,h.target]; exact vertexInCap_spec x _ _ hv h.vSize A ha _

private noncomputable def Network.cutEdges {X} (D : Network X) (P : Test (X ×ₚ natural)) : Enumeration X :=
  subsetEnum D.edges (complementBit (P ⊚ pair fst D.tail) (P ⊚ pair fst D.head))

private theorem cutEdges_spec {X n D x G} (h : @Network.Presents v e X n D x G) (P : Test (X ×ₚ natural))
    (A : Set (Fin v)) (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A) :
    (D.cutEdges P).Indexes x (fun i : cut G A ↦ i.val.val) := by
  apply subset_indexes x _ _ h.arcs h.eSize
  intro i
  change (P.get (x,D.tail.get (x,i.val)) ∧ ¬ P.get (x,D.head.get (x,i.val)) ∨
    ¬ P.get (x,D.tail.get (x,i.val)) ∧ P.get (x,D.head.get (x,i.val))) ↔ ¬ (_ ↔ _)
  rw [h.source,h.target,ha,ha]; tauto

private def swapValue (k r i : ℕ) := if i = k then r else if i = r then k else i

private noncomputable def swapAt {X} (k r i : NatVal X) : NatVal X :=
  (cond (same i k) r (cond (same i r) k i)).cast (fun x ↦ swapValue (k.get x) (r.get x) (i.get x)) (by
    intro n x; by_cases h : i.get x = k.get x <;> by_cases h' : i.get x = r.get x <;> simp [h,h',cond,same,swapValue])

private theorem putEnd_index {α t} (f : Fin t ≃ α) (k : Fin t) (r : Option α) (a : α) :
    ((putEnd f k r).symm a).val = r.elim (f.symm a).val (fun b ↦ swapValue k.val (f.symm b).val (f.symm a).val) := by
  classical
  cases r with
  | none => rfl
  | some b =>
    change (f.symm (Equiv.swap (f k) b a)).val = swapValue k.val (f.symm b).val (f.symm a).val
    by_cases eq : a = f k
    · subst a; simp [swapValue]
    · have nk : (f.symm a).val ≠ k.val := fun e ↦ eq (f.symm_apply_eq.mp (Fin.ext e))
      by_cases ab : a = b
      · subst b; simp [swapValue,nk]
      · have nb : (f.symm a).val ≠ (f.symm b).val := fun e ↦ ab (f.symm.injective (Fin.ext e))
        simp [swapValue,nk,nb,Equiv.swap_apply_of_ne_of_ne eq ab]

/-- Requests are keys of the affected occurrences. A missing request has key
equal to the dimension, strictly larger than every live key. -/
private noncomputable def requestedRank {X} (E : Enumeration X) (a b : NatVal X) : NatVal (X ×ₚ natural) :=
  let last := sub E.size (num 1)
  let pre := cond (less (a ⊚ fst) dim)
    (swapAt (num 0) ((E.rank ⊚ pair (.id _) a) ⊚ fst) E.rank) E.rank
  let oldB := pre ⊚ pair (.id _) b
  cond (less (b ⊚ fst) dim) (swapAt (last ⊚ fst) (oldB ⊚ fst) pre) pre

private def optKey {α} (n : ℕ) (key : α → ℕ) (a : Option α) := a.elim n key

private theorem requestedRank_spec {X n E x α key} [Finite α] [Nonempty α]
    (h : @Enumeration.Indexes X n E x α key) (a b : NatVal X) (s t : Option α)
    (ha : a.get x = optKey n key s) (hb : b.get x = optKey n key t) (u : α) :
    (requestedRank E a b).get (x,key u) = ((endOrder (dense key h.inj).symm s t).symm u).val := by
  classical
  let base : Fin (Nat.card α - 1 + 1) ≃ α :=
    (finCongr (show Nat.card α - 1 + 1 = Nat.card α by have := Nat.card_pos (α := α); omega)).trans (dense key h.inj).symm
  have init (w : α) : (base.symm w).val = E.rank.get (x,key w) := (h.rank w).symm
  let pre (i : ℕ) := if a.get x < n then swapValue 0 (E.rank.get (x,a.get x)) (E.rank.get (x,i)) else E.rank.get (x,i)
  have atPre (w : α) : pre (key w) = ((putEnd base 0 s).symm w).val := by
    rw [putEnd_index]
    cases s with
    | none => simp [pre,ha,optKey,init]
    | some z => simp [pre,ha,optKey,h.room z,init]
  have out : (requestedRank E a b).get (x,key u) =
      (if b.get x < n then swapValue (E.size.get x-1) (pre (b.get x)) (pre (key u)) else pre (key u)) := by
    by_cases ia : a.get x < n <;> by_cases ib : b.get x < n <;>
      simp [requestedRank,cond,less,Map.comp,Map.id,Map.cast,swapAt,pair,snd,fst,sub,num,dim,ia,ib,pre]
  rw [out]
  change (if b.get x < n then swapValue (E.size.get x-1) (pre (b.get x)) (pre (key u)) else pre (key u)) =
    ((putEnd (putEnd base 0 s) (Fin.last _) t).symm u).val
  rw [putEnd_index,h.size]
  cases t with
  | none => simp [hb,optKey,atPre]
  | some z => simp [hb,optKey,h.room z,atPre]

private structure Chains (X : Shape) where
  core : Network X
  count : NatVal X
  cls : NatVal (X ×ₚ natural)
  tailRequest : NatVal (X ×ₚ natural)
  headRequest : NatVal (X ×ₚ natural)
  flip : Test (X ×ₚ natural)
  anchor : NatVal X

private noncomputable def Chains.fiber {X} (C : Chains X) : Enumeration (X ×ₚ natural) :=
  subsetEnum (C.count ⊚ fst) (same (C.cls ⊚ pair (fst ⊚ fst) snd) (snd ⊚ fst))

private noncomputable def Chains.position {X} (C : Chains X) : NatVal (X ×ₚ natural) :=
  let inClass := requestedRank C.fiber C.tailRequest C.headRequest
  inClass ⊚ pair (pair fst C.cls) snd

private noncomputable def Chains.classSize {X} (C : Chains X) : NatVal (X ×ₚ natural) :=
  C.fiber.size ⊚ pair fst C.cls

private structure Chains.Input {X n} (C : Chains X) (x : X.carrier n) {v e m} (G : Graph v e)
    (c : Fin m → Option (Fin e)) (a b : (j : Fin e) → Option (Fiber c (some j))) (flip : Fin m → Bool) : Prop where
  graph : C.core.Presents x G
  room : v+m < n
  edges : C.count.get x = m
  cls : ∀ i : Fin m, C.cls.get (x,i.val) = classValue (c i)
  tail : ∀ j : Fin e, C.tailRequest.get (x,j.val+1) = optKey n (fun i : Fiber c (some j) ↦ i.val.val) (a j)
  head : ∀ j : Fin e, C.headRequest.get (x,j.val+1) = optKey n (fun i : Fiber c (some j) ↦ i.val.val) (b j)
  rev : ∀ i : Fin m, C.flip.get (x,i.val) ↔ flip i = true

private theorem classValue_inj {e} : Function.Injective (@classValue e) := by
  rintro (_ | i) (_ | j) h <;> simp_all [classValue,Fin.ext_iff]

private theorem Chains.Input.fiber {m X n C x G c a b flip} (h : @Chains.Input X n C x v e m G c a b flip)
    (j : Option (Fin e)) : C.fiber.Indexes (x,classValue j) (fun i : Fiber c j ↦ i.val.val) := by
  unfold Chains.fiber
  apply subset_indexes (X := X ×ₚ natural) (x,classValue j) (C.count ⊚ fst) (same (C.cls ⊚ pair (fst ⊚ fst) snd) (snd ⊚ fst)) (by have := h.room; omega : m ≤ n) h.edges {i | c i = j}
  intro i
  change C.cls.get (x,i.val) = classValue j ↔ c i = j
  rw [h.cls,classValue_inj.eq_iff]

private noncomputable def chainOrder {m} (c : Fin m → Option (Fin e)) (hc : ∀ j, ∃ i, c i = some j)
    (a b : (j : Fin e) → Option (Fiber c (some j))) (j : Fin e) :
    Fin (Nat.card (Fiber c (some j))-1+1) ≃ Fiber c (some j) := by
  letI : Nonempty (Fiber c (some j)) := ⟨⟨(hc j).choose,(hc j).choose_spec⟩⟩
  exact endOrder (sortedIndex {i | c i = some j}).symm (a j) (b j)

private theorem Chains.Input.position {m X n C x G c a b flip} (h : @Chains.Input X n C x v e m G c a b flip)
    (hc : ∀ j, ∃ i, c i = some j) (j : Fin e) (z : Fiber c (some j)) :
    C.position.get (x,z.val.val) = ((chainOrder c hc a b j).symm z).val := by
  letI : Nonempty (Fiber c (some j)) := ⟨z⟩
  change (requestedRank C.fiber C.tailRequest C.headRequest).get ((x,C.cls.get (x,z.val.val)),z.val.val) = _
  rw [h.cls,z.property]
  exact requestedRank_spec (h.fiber (some j)) _ _ _ _ (h.tail j) (h.head j) z

private theorem Chains.Input.classSize {m X n C x G c a b flip} (h : @Chains.Input X n C x v e m G c a b flip)
    (i : Fin m) (j : Option (Fin e)) (hc : c i = j) :
    C.classSize.get (x,i.val) = Nat.card (Fiber c j) := by
  change C.fiber.size.get (x,C.cls.get (x,i.val)) = _
  rw [h.cls,hc]; exact (h.fiber j).size

private structure Chains.Layout {X n} (C : Chains X) (x : X.carrier n) {v e m} (G : Graph v e)
    (E : Expansion v e m) : Prop where
  graph : C.core.Presents x G
  room : v+m < n
  count : C.count.get x = m
  cls : ∀ i, C.cls.get (x,i.val) = classValue (E.cls i)
  pos : ∀ j k, C.position.get (x,(E.occ j k).val) = k.val
  size : ∀ j k, C.classSize.get (x,(E.occ j k).val) = E.extra j+1
  rev : ∀ i, C.flip.get (x,i.val) ↔ E.flip i = true
  anchor : C.anchor.get x = E.vertexKey (.inl E.anchor)

private theorem occ_cls {m} (E : Expansion v e m) (j k) : E.cls (E.occ j k) = some j := by
  simp [Expansion.cls,Expansion.occ]

private theorem key_reanchor {m} (E : Expansion v e m) (a : PathVertex v E.extra) (u : E.V) :
    ({E with anchor := a} : Expansion v e m).vertexKey u = E.vertexKey u := by
  rcases u with ((u|⟨j,k⟩)|k) <;> rfl

private theorem cls_reanchor {m} (E : Expansion v e m) (a : PathVertex v E.extra) (i : Fin m) :
    ({E with anchor := a} : Expansion v e m).cls i = E.cls i := by
  unfold Expansion.cls
  cases eq : E.slot i <;> rfl

private theorem Chains.Input.layout {m X n C x G c a b flip} (h : @Chains.Input X n C x v e m G c a b flip)
    (hc : ∀ j, ∃ i, c i = some j) (hd : ∀ j i, a j = some i → b j ≠ some i) (u : Fin v)
    (anchor : PathVertex v (fun j ↦ Nat.card (Fiber c (some j))-1))
    (ha : C.anchor.get x = (selectedExpansion c hc a b hd u flip).val.vertexKey (.inl anchor)) :
    C.Layout x G { (selectedExpansion c hc a b hd u flip).val with anchor := anchor } := by
  let s := selectedExpansion c hc a b hd u flip
  let E := s.val
  refine ⟨h.graph,h.room,h.edges,?_,?_,?_,?_,ha.trans (key_reanchor E anchor (.inl anchor)).symm⟩
  · intro i; rw [cls_reanchor E anchor i]
    change C.cls.get (x,i.val) = classValue (E.cls i)
    rw [show E.cls = c from s.property.1,h.cls]
  · intro j k
    let f := chainOrder c hc a b j
    have eq : E.occ j k = (f k).val := rfl
    change C.position.get (x,(E.occ j k).val) = k.val
    rw [eq,h.position hc j (f k)]
    exact congrArg Fin.val (f.symm_apply_apply k)
  · intro j k
    have cls : c (E.occ j k) = some j := s.property.1 ▸ occ_cls E j k
    change C.classSize.get (x,(E.occ j k).val) = Nat.card (Fiber c (some j)) - 1 + 1
    rw [h.classSize _ _ cls]
    letI : Nonempty (Fiber c (some j)) := ⟨⟨(hc j).choose,(hc j).choose_spec⟩⟩
    exact (Nat.sub_add_cancel (Nat.card_pos (α := Fiber c (some j)))).symm
  · intro i; exact h.rev i

private noncomputable def Chains.nodes {X} (C : Chains X) : Enumeration X :=
  let v := C.core.verts ⊚ fst
  let i := sub snd v
  let p := pair fst i
  ⟨either (less snd v) (both (less i (C.count ⊚ fst)) (either (same (C.cls ⊚ p) (num 0))
    (less (num 0) (C.position ⊚ p))))⟩

private theorem Chains.Layout.nodes {m X n C x G E} (h : @Chains.Layout X n C x v e m G E) :
    C.nodes.Indexes x E.vertexKey := by
  refine ⟨E.vertexKey_inj,?_,?_⟩
  · rintro ((u | ⟨j,k⟩) | t) <;> simp only [Expansion.vertexKey] <;> have := h.room <;> omega
  · intro u
    change (u.val < C.core.verts.get x ∨ u.val-C.core.verts.get x < C.count.get x ∧
      (C.cls.get (x,u.val-C.core.verts.get x) = 0 ∨ 0 < C.position.get (x,u.val-C.core.verts.get x))) ↔ _
    rw [h.graph.vSize,h.count]
    constructor
    · rintro (small | ⟨bound,ok⟩)
      · exact ⟨.inl (.inl ⟨_,small⟩),rfl⟩
      · by_cases sm : u.val < v
        · exact ⟨.inl (.inl ⟨_,sm⟩),rfl⟩
        let i : Fin m := ⟨u.val-v,bound⟩
        have id : v+i.val = u.val := Nat.add_sub_of_le (Nat.le_of_not_gt sm)
        change C.cls.get (x,i.val) = 0 ∨ 0 < C.position.get (x,i.val) at ok
        obtain ⟨w,hw⟩ := E.slot.symm.surjective i
        rw [← hw] at id ok
        rcases w with (⟨j,k⟩|t)
        · change C.cls.get (x,(E.occ j k).val) = 0 ∨ 0 < C.position.get (x,(E.occ j k).val) at ok
          rw [h.cls,occ_cls,h.pos] at ok
          have pos : 0 < k.val := ok.resolve_left (by simp [classValue])
          let b : Fin (E.extra j) := ⟨k.val-1,by have := k.isLt; omega⟩
          have eq : b.succ = k := Fin.ext (by change k.val-1+1=k.val; omega)
          exact ⟨.inl (.inr ⟨j,b⟩),by simpa only [Expansion.vertexKey,eq] using id⟩
        · exact ⟨.inr t,id⟩
    · rintro ⟨((a|⟨j,k⟩)|t),eq⟩ <;> rw [← eq]
      · exact .inl a.isLt
      · simp only [Expansion.vertexKey,Nat.add_sub_cancel_left]
        exact .inr ⟨(E.occ j k.succ).isLt,Or.inr ((h.pos j k.succ) ▸ k.succ_pos)⟩
      · simp only [Expansion.vertexKey,Nat.add_sub_cancel_left]
        refine .inr ⟨(E.slot.symm (.inr t)).isLt,.inl ?_⟩
        simp [h.cls,Expansion.cls,classValue]

private noncomputable def Chains.follow {X} (C : Chains X) : NatVal (X ×ₚ natural) :=
  let x := fst ⊚ fst
  let a := pair x snd
  let ok := both (same (C.cls ⊚ a) (C.cls ⊚ fst)) (same (C.position ⊚ a) (add (C.position ⊚ fst) (num 1)))
  first (within (C.count ⊚ fst) ok)

private theorem Chains.Layout.occ_unique {m X n C x G E} (h : @Chains.Layout X n C x v e m G E)
    (i : Fin m) (j : Fin e) (k : Fin (E.extra j+1)) (hc : C.cls.get (x,i.val) = j.val+1)
    (hp : C.position.get (x,i.val) = k.val) : i = E.occ j k := by
  obtain ⟨(⟨a,b⟩|t),rfl⟩ := E.slot.symm.surjective i
  · change C.cls.get (x,(E.occ a b).val) = _ at hc
    rw [h.cls,occ_cls] at hc
    have eq : a = j := Fin.ext (Nat.add_right_cancel (show a.val+1=j.val+1 from hc))
    subst a
    have hk : b = k := Fin.ext ((h.pos j b).symm.trans hp)
    subst b; rfl
  · simp [h.cls,Expansion.cls,classValue] at hc

private theorem Chains.Layout.follow {m X n C x G E} (h : @Chains.Layout X n C x v e m G E)
    (j : Fin e) (k : Fin (E.extra j)) :
    C.follow.get (x,(E.occ j k.castSucc).val) = (E.occ j k.succ).val := by
  have em : m ≤ n := by have := h.room; omega
  apply first_valid (i := pad em (E.occ j k.succ))
  · refine ⟨show (E.occ j k.succ).val < C.count.get x by rw [h.count]; exact Fin.isLt _,?_,?_⟩
    · simp only [same,Map.comp,pair,fst,snd,h.cls,occ_cls,pad]
    · change C.position.get (x,(E.occ j k.succ).val) = C.position.get (x,(E.occ j k.castSucc).val)+1
      rw [h.pos,h.pos]; rfl
  · intro a hh
    obtain ⟨bd,cc,pp⟩ := hh
    change a.val < C.count.get x at bd
    let i : Fin m := ⟨a.val,h.count ▸ bd⟩
    have he := h.occ_unique i j k.succ
      (by change C.cls.get (x,i.val) = C.cls.get (x,(E.occ j k.castSucc).val) at cc; simpa [h.cls,occ_cls,classValue] using cc)
      (by change C.position.get (x,i.val) = C.position.get (x,(E.occ j k.castSucc).val)+1 at pp; rwa [h.pos] at pp)
    exact (congrArg Fin.val he).symm.le

private noncomputable def Chains.leftKey {X} (C : Chains X) : NatVal (X ×ₚ natural) :=
  let j := pair fst (sub C.cls (num 1))
  cond (same C.cls (num 0)) (C.anchor ⊚ fst)
    (cond (same C.position (num 0)) (C.core.tail ⊚ j) (add (C.core.verts ⊚ fst) snd))

private noncomputable def Chains.rightKey {X} (C : Chains X) : NatVal (X ×ₚ natural) :=
  let j := pair fst (sub C.cls (num 1))
  cond (same C.cls (num 0)) (add (C.core.verts ⊚ fst) snd)
    (cond (same (add C.position (num 1)) C.classSize) (C.core.head ⊚ j) (add (C.core.verts ⊚ fst) C.follow))

private noncomputable def Chains.expand {X} (C : Chains X) : Network X :=
  let left := C.nodes.rank ⊚ pair fst C.leftKey
  let right := C.nodes.rank ⊚ pair fst C.rightKey
  ⟨C.nodes.size,C.count,cond C.flip right left,cond C.flip left right⟩

private theorem chainLeftKey {m} (G : Graph v e) (E : Expansion v e m) (j) (k : Fin (E.extra j+1)) :
    E.vertexKey (.inl (pathNode G E.extra j k.castSucc)) =
      if k.val = 0 then (G.tail j).val else v+(E.occ j k).val := by
  have lt : k.val ≠ E.extra j + 1 := k.isLt.ne
  by_cases z : k.val = 0
  · simp [pathNode,z,Expansion.vertexKey]
  · simp only [pathNode,Fin.val_castSucc,dif_neg z,dif_neg lt,if_neg z,Expansion.vertexKey,Expansion.occ]
    congr 3
    apply congrArg Sum.inl
    apply congrArg (Sigma.mk j)
    apply Fin.ext
    change k.val-1+1=k.val; omega

private theorem chainRightKey {m} (G : Graph v e) (E : Expansion v e m) (j) (k : Fin (E.extra j+1)) :
    E.vertexKey (.inl (pathNode G E.extra j k.succ)) =
      if h : k.val = E.extra j then (G.head j).val
      else v+(E.occ j (⟨k.val+1,by have := k.isLt; omega⟩ : Fin (E.extra j+1))).val := by
  by_cases z : k.val = E.extra j
  · simp [pathNode,z,Expansion.vertexKey]
  · have hi : k.val+1 ≠ E.extra j + 1 := by omega
    simp only [pathNode,Fin.val_succ,Nat.add_one_ne_zero,dif_neg hi,dif_neg z,dite_false,Expansion.vertexKey,Expansion.occ]
    rfl

private theorem Chains.Layout.leftKey {m X n C x G E} (h : @Chains.Layout X n C x v e m G E) (i : Fin m) :
    C.leftKey.get (x,i.val) = E.vertexKey (pathSrc G E.extra E.free E.anchor (E.slot i)) := by
  obtain ⟨(⟨j,k⟩|t),rfl⟩ := E.slot.symm.surjective i
  · rw [Equiv.apply_symm_apply]
    change C.leftKey.get (x,(E.occ j k).val) = E.vertexKey (.inl (pathNode G E.extra j k.castSucc))
    rw [chainLeftKey]
    by_cases z : k.val = 0 <;> simp [Chains.leftKey,cond,same,num,fst,snd,Map.comp,pair,sub,add,h.cls,
      occ_cls,classValue,h.pos,z,h.graph.source,h.graph.vSize]
  · simp [Chains.leftKey,cond,same,num,fst,snd,Map.comp,pair,h.cls,Expansion.cls,classValue,h.anchor,pathSrc]

private theorem Chains.Layout.rightKey {m X n C x G E} (h : @Chains.Layout X n C x v e m G E) (i : Fin m) :
    C.rightKey.get (x,i.val) = E.vertexKey (pathDst G E.extra E.free (E.slot i)) := by
  obtain ⟨(⟨j,k⟩|t),rfl⟩ := E.slot.symm.surjective i
  · rw [Equiv.apply_symm_apply]
    change C.rightKey.get (x,(E.occ j k).val) = E.vertexKey (.inl (pathNode G E.extra j k.succ))
    rw [chainRightKey]
    by_cases z : k.val = E.extra j
    · simp [Chains.rightKey,cond,same,num,fst,snd,Map.comp,pair,sub,add,h.cls,occ_cls,classValue,h.pos,h.size,z,h.graph.target]
    · let a : Fin (E.extra j) := ⟨k.val,by have := k.isLt; omega⟩
      have eq : a.castSucc = k := Fin.ext rfl
      have follow := h.follow j a
      rw [eq] at follow
      simp [Chains.rightKey,cond,same,num,fst,snd,Map.comp,pair,sub,add,h.cls,occ_cls,classValue,h.pos,h.size,z,
        follow,h.graph.vSize,a]
  · simp [Chains.rightKey,cond,same,num,fst,snd,Map.comp,pair,add,h.cls,Expansion.cls,classValue,pathDst,Expansion.vertexKey,h.graph.vSize]

private theorem Chains.Layout.expand {m X n C x G E} (h : @Chains.Layout X n C x v e m G E) :
    C.expand.Presents x (E.graph G) := by
  have V := h.nodes
  have left (i : Fin m) : C.nodes.rank.get (x,C.leftKey.get (x,i.val)) =
      (E.number (pathSrc G E.extra E.free E.anchor (E.slot i))).val := by
    rw [h.leftKey]
    exact V.rank _
  have right (i : Fin m) : C.nodes.rank.get (x,C.rightKey.get (x,i.val)) =
      (E.number (pathDst G E.extra E.free (E.slot i))).val := by
    rw [h.rightKey]; exact V.rank _
  refine ⟨V.bound,by have := h.room; omega,V.size,h.count,?_,?_⟩ <;> intro i
  · by_cases p : E.flip i = true
    · have yes := (h.rev i).mpr p
      simp only [Chains.expand,cond,Map.comp,pair,fst,yes,if_true,Expansion.graph,p]; exact right i
    · have no := mt (h.rev i).mp p
      simp only [Chains.expand,cond,Map.comp,pair,fst,no,if_false,Expansion.graph,p]; exact left i
  · by_cases p : E.flip i = true
    · have yes := (h.rev i).mpr p
      simp only [Chains.expand,cond,Map.comp,pair,fst,yes,if_true,Expansion.graph,p]; exact left i
    · have no := mt (h.rev i).mp p
      simp only [Chains.expand,cond,Map.comp,pair,fst,no,if_false,Expansion.graph,p]; exact right i

private noncomputable def records {X} : List (Record X) → Record X
  | [] => Vec.empty (rat (num 0))
  | r::rs => Vec.append ratMux r (records rs)

private theorem records_shows {X : Shape} {n : ℕ} {x : X.carrier n} {rs ss}
    (hs : List.Forall₂ (fun r s ↦ RecordShows r x s) rs ss) (room : ss.flatten.length < n) :
    RecordShows (records rs) x ss.flatten := by
  induction hs with
  | nil => exact ⟨room,rfl,fun i ↦ Fin.elim0 i⟩
  | @cons r s rs ss h _ ih =>
    rw [List.flatten_cons,List.length_append] at room
    exact h.append ratMux (ih (by omega)) room

private theorem one_cell {X n} (a : Rat X) (x : X.carrier n) {q : ℚ} (small : 1 < n) (eq : a.get x = q) :
    RecordShows (Vec.single a) x [q] := Vec.single_shows a small eq

private theorem array_cells {X n m} (len : NatVal X) (a : Reader X) (x : X.carrier n) (f : Fin m → ℚ)
    (sm : m < n) (size : len.get x = m) (items : ∀ i : Fin m, a.get (x,i.val) = f i) :
    RecordShows (⟨len,a⟩ : Record X) x (List.ofFn f) := by
  refine ⟨by simpa,by simpa,fun j ↦ ?_⟩
  simpa using items ⟨j.val,by simpa using j.isLt⟩

private theorem numericBit {X n} {p : Test X} {x : X.carrier n} {b : Bool} (hb : p.get x ↔ b = true) :
    (truth p).get x = bits b := by
  change TapeData.Uniform.indicator (p.get x) = _
  cases b with
  | false => exact if_neg (mt hb.mp Bool.false_ne_true)
  | true => exact if_pos (hb.mpr rfl)

private noncomputable def graphWords {X} (id tag : Rat X) (G : Network X)
    (label : Reader X) (sign : Test (X ×ₚ natural)) : Record X :=
  records [Vec.single id,Vec.single (rat G.edges),⟨G.edges,label⟩,⟨G.edges,truth sign⟩,
    Vec.single tag,Vec.single (rat G.verts),⟨G.edges,rat G.tail⟩,⟨G.edges,rat G.head⟩]

private theorem graphWords_spec {X n x D v} {b : Bag} {G} (net : @Network.Presents v b.edges X n D x G)
    (id tag : Rat X) (lab : Reader X) (neg : Test (X ×ₚ natural))
    (typ : (b.rep = .graphic v G ∧ tag.get x = 0) ∨ (b.rep = .cographic v G ∧ tag.get x = 1))
    (hid : id.get x = (b.id:ℚ)) (hl : ∀ i : Fin b.edges, lab.get (x,i.val) = (b.label i:ℚ))
    (hs : ∀ i : Fin b.edges, neg.get (x,i.val) ↔ b.neg i = true) (space : b.encode.length < n) :
    RecordShows (graphWords id tag D lab neg) x b.encode := by
  let rows : List (List ℚ) := [[(b.id:ℚ)],[(b.edges:ℚ)],List.ofFn (fun i ↦ (b.label i:ℚ)),
    List.ofFn (fun i ↦ bits (b.neg i)),[(displayTag b.rep:ℚ)],[(v:ℚ)],IntegerTape.idArray G.tail,IntegerTape.idArray G.head]
  have code : rows.flatten = b.encode := by
    rcases typ with ⟨he,_⟩|⟨he,_⟩ <;> simp [rows,record_eq,he,payload,displayTag,displayDim,List.append_assoc]
  have room := (Playback.bag_length b).1
  have small : 1 < n := by omega
  have eRoom : b.edges < n := by omega
  have tg : tag.get x = (displayTag b.rep : ℚ) := by rcases typ with ⟨he,ht⟩|⟨he,ht⟩ <;> simp [he,ht,displayTag]
  rw [← code]; apply records_shows (room := code ▸ space)
  exact .cons (one_cell _ _ small hid) (.cons (one_cell _ _ small (congrArg Nat.cast net.eSize))
    (.cons (array_cells _ _ x _ eRoom net.eSize hl)
    (.cons (array_cells _ _ x _ eRoom net.eSize (fun i ↦ numericBit (hs i)))
    (.cons (one_cell _ _ small tg) (.cons (one_cell _ _ small (congrArg Nat.cast net.vSize))
    (.cons (array_cells _ _ x _ eRoom net.eSize (fun i ↦ congrArg Nat.cast (net.source i)))
    (.cons (array_cells _ _ x _ eRoom net.eSize (fun i ↦ congrArg Nat.cast (net.target i))) .nil)))))))

private noncomputable def linkWords {X} (id left right : Rat X) (keys : Record X) : Record X :=
  records [Vec.single id,Vec.single left,Vec.single right,Vec.single (rat keys.len),keys]

private theorem linkWords_spec {X n} (x : X.carrier n) (id left right : Rat X) (keys : Record X) (l : Link)
    (named : id.get x = (l.id:ℚ)) (a : left.get x = (l.left:ℚ)) (b : right.get x = (l.right:ℚ))
    (hk : RecordShows keys x (l.keys.map Nat.cast)) (room : l.encode.length < n) :
    RecordShows (linkWords id left right keys) x l.encode := by
  let ss : List (List ℚ) := [[(l.id:ℚ)],[(l.left:ℚ)],[(l.right:ℚ)],[(l.keys.length:ℚ)],l.keys.map Nat.cast]
  have eq : ss.flatten = l.encode := by simp [ss,Link.encode]
  have small : 1 < n := by simp [Link.encode] at room; omega
  have len : keys.len.get x = l.keys.length := by simpa using hk.length
  rw [← eq]; apply records_shows (room := eq ▸ room)
  exact .cons (one_cell _ _ small named) (.cons (one_cell _ _ small a) (.cons (one_cell _ _ small b)
    (.cons (one_cell _ _ small (congrArg Nat.cast len)) (.cons hk .nil))))

private noncomputable def flattenRecords {X} (v : Vec X Raw) : Record X :=
  Vec.join v.len (rawRecord.pull v.item)

private theorem flattenRecords_spec {X n α} (v : Vec X Raw) (x : X.carrier n) (ys : List α) (code : α → List ℚ)
    (h : v.Shows x (fun w a ↦ Raw.shows w (code a)) ys) (room : (ys.flatMap code).length < n) :
    RecordShows (flattenRecords v) x (ys.flatMap code) := by
  change RecordShows _ x (ys.map code).flatten
  apply Vec.join_shows (ss := ys.map code)
  · simpa using h.length
  · simpa using h.room
  · intro i
    let j : Fin ys.length := ⟨i.val,by simpa using i.isLt⟩
    simpa [j] using ((Raw.record (h.at_ j)).pull v.item (x := (x,i.val)))
  · exact room

private noncomputable def treeWords {X} (labels : Rat X) (bs ls : Vec X Raw) : Record X :=
  records [Vec.single labels,Vec.single (rat bs.len),Vec.single (rat ls.len),flattenRecords bs,flattenRecords ls]

private theorem treeWords_spec {X n} (x : X.carrier n) (k : ℕ) (labels : Rat X) (bs ls : Vec X Raw) (T : SumTree)
    (lab : labels.get x = (k:ℚ)) (bags : bs.Shows x (fun w b ↦ Raw.shows w (Bag.encode b)) T.bags)
    (links : ls.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links) (room : (T.encode k).length < n) :
    RecordShows (treeWords labels bs ls) x (T.encode k) := by
  let ss : List (List ℚ) := [[(k:ℚ)],[(T.bags.length:ℚ)],[(T.links.length:ℚ)],T.bags.flatMap Bag.encode,T.links.flatMap Link.encode]
  have eq : ss.flatten = T.encode k := by simp [ss,SumTree.encode,List.append_assoc]
  have total : 3+(T.bags.flatMap Bag.encode).length+(T.links.flatMap Link.encode).length < n := by
    simpa only [SumTree.encode,List.length_append,List.length_cons,List.length_nil] using room
  have small : 1 < n := by omega
  rw [← eq]; apply records_shows (room := eq ▸ room)
  exact .cons (one_cell _ _ small lab) (.cons (one_cell _ _ small (congrArg Nat.cast bags.length))
    (.cons (one_cell _ _ small (congrArg Nat.cast links.length))
    (.cons (flattenRecords_spec _ _ _ _ bags (by omega)) (.cons (flattenRecords_spec _ _ _ _ links (by omega)) .nil))))

private def interior {v e} (G : Graph v e) (A : Set (Fin v)) (j : Fin e) := G.tail j ∈ A ∧ G.head j ∈ A

/-- A distinct nested three-cut has an edge internal to precisely its
assigned shore. This recognizes the side using only the projected edges. -/
private theorem tag_left {T b} {K : Core b} {A} (F : Rerouting (T := T) K A)
    (hs : CutInterfaces (T := T) K) (size : (cut K.graph A).ncard = 3) (l : TriAt T b) :
    F.tag l = .left ↔ ∃ j ∈ K.projection l.val.labels, interior K.graph A j := by
  classical
  let P := K.projection l.val.labels
  constructor
  · intro left
    obtain ⟨B,hb,eq⟩ := F.tag_shore l (p := .left) (by decide) left
    have ne : P ≠ cut K.graph A := fun eq ↦ by have h := (F.middle_iff l).mpr eq; simp [left] at h
    obtain ⟨S,he,sz⟩ := hs l
    have nx : ¬ P ⊆ cut K.graph A := fun sub ↦ ne (Set.eq_of_subset_of_ncard_le sub (by
      change (cut K.graph A).ncard ≤ (K.projection l.val.labels).ncard; rw [size,he,sz]))
    obtain ⟨j,hp,hc⟩ := Set.not_subset.mp nx
    change j ∈ K.projection l.val.labels at hp
    have inc := cut_within hb.subset (eq.symm ▸ hp)
    change K.graph.tail j ∈ A ∨ K.graph.head j ∈ A at inc
    change ¬ ¬ (K.graph.tail j ∈ A ↔ K.graph.head j ∈ A) at hc
    exact ⟨j,hp,inc.elim (fun t ↦ ⟨t,(not_not.mp hc).mp t⟩) (fun h ↦ ⟨(not_not.mp hc).mpr h,h⟩)⟩
  · rintro ⟨j,hp,ht,hh⟩
    cases eq : F.tag l with
    | left => rfl
    | middle =>
      exact False.elim ((show j ∈ cut K.graph A from (F.middle_iff l).mp eq ▸ hp) (iff_of_true ht hh))
    | right =>
      obtain ⟨B,hb,eb⟩ := F.tag_shore l (p := .right) (by decide) eq
      have inc := cut_within hb.subset (eb.symm ▸ hp)
      exact False.elim (inc.elim (fun hn ↦ hn ht) (fun hn ↦ hn hh))

private noncomputable def inBoth {X} (G : Network X) (P : Test (X ×ₚ natural)) : Test (X ×ₚ natural) :=
  both (P ⊚ pair fst G.tail) (P ⊚ pair fst G.head)

private noncomputable def Ports.leftLink {X} (D : Ports X) (P : Test (X ×ₚ natural)) : Test (X ×ₚ natural) :=
  let x := fst ⊚ fst
  let l := snd ⊚ fst
  someBelow (D.graph.edges ⊚ fst) (both (D.project ⊚ pair x (pair l snd)) (inBoth D.graph P ⊚ pair x snd))

private noncomputable def Ports.midLink {X} (D : Ports X) (P : Test (X ×ₚ natural)) : Test (X ×ₚ natural) :=
  let x := fst ⊚ fst
  let l := snd ⊚ fst
  allBelow (D.graph.edges ⊚ fst) (iffTest (D.project ⊚ pair x (pair l snd)) ((D.graph.cutEdges P).member ⊚ pair x snd))

private theorem Ports.Presents.leftLink {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    (F : Rerouting (T := T) K A) (cuts : CutInterfaces (T := T) K) (size : (cut K.graph A).ncard = 3)
    (l : Fin T.links.length) (port : isPort T b l) :
    (D.leftLink P).get (x,l.val) ↔ F.tag (toPort l port) = .left := by
  rw [Ports.leftLink,someBelow_spec (X := X ×ₚ natural) (D.graph.edges ⊚ fst) _ (x,l.val) h.graph.arcs h.graph.eSize,
    tag_left F cuts size]
  apply exists_congr; intro j
  change (D.project.get (x,l.val,j.val) ∧ P.get (x,D.graph.tail.get (x,j.val)) ∧ P.get (x,D.graph.head.get (x,j.val))) ↔ _
  rw [h.project,h.graph.source,h.graph.target,ha,ha]; rfl

private theorem Ports.Presents.midLink {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    (F : Rerouting (T := T) K A) (l : Fin T.links.length) (port : isPort T b l) :
    (D.midLink P).get (x,l.val) ↔ F.tag (toPort l port) = .middle := by
  rw [Ports.midLink,allBelow_spec (X := X ×ₚ natural) (D.graph.edges ⊚ fst) _ (x,l.val) h.graph.arcs h.graph.eSize,
    F.middle_iff,Set.ext_iff]
  apply forall_congr'; intro i
  rw [iffTest_spec]
  refine iff_congr (h.project l i) ?_
  have E := (cutEdges_spec h.graph P A ha).full (pad h.graph.arcs i)
  refine E.trans ⟨?_,fun hi ↦ ⟨⟨i,hi⟩,rfl⟩⟩
  rintro ⟨j,eq⟩; exact (show j.val = i from Fin.ext eq) ▸ j.property

private noncomputable def Ports.owner {X} (D : Ports X) : Test ((X ×ₚ natural) ×ₚ natural) :=
  let x := fst ⊚ fst
  let i := snd ⊚ fst
  within (D.links ⊚ fst) (both (D.triangle ⊚ pair x snd) (D.member ⊚ pair x (pair snd i)))

private theorem Ports.Presents.owner {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (i : Fin b.edges) : (any D.owner).get (x,i.val) ↔ ∃ l : TriAt T b, b.label i ∈ l.val.labels := by
  constructor
  · rintro ⟨j,bd,ht,hit⟩
    change j.val < D.links.get x at bd
    let k : Fin T.links.length := ⟨j.val,h.links ▸ bd⟩
    exact ⟨toPort k ((h.tri k).mp ht),(h.mem k i).mp hit⟩
  · rintro ⟨l,hm⟩
    obtain ⟨k,eq,ht⟩ := port_at l
    exact ⟨pad h.linkRoom k,show k.val < D.links.get x by rw [h.links]; exact k.isLt,(h.tri k).mpr ht,(h.mem k i).mpr (eq ▸ hm)⟩

private noncomputable def Ports.tagCode {X} (D : Ports X) (P : Test (X ×ₚ natural)) : NatVal (X ×ₚ natural) :=
  cond (D.midLink P) (num 1) (cond (D.leftLink P) (num 0) (num 2))

private def partNumber : Part → ℕ | .left => 0 | .middle => 1 | .right => 2

private theorem Ports.Presents.tagCode {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    (F : Rerouting (T := T) K A) (cuts : CutInterfaces (T := T) K) (size : (cut K.graph A).ncard = 3)
    (l : Fin T.links.length) (port : isPort T b l) :
    (D.tagCode P).get (x,l.val) = partNumber (F.tag (toPort l port)) := by
  have side := h.leftLink ha F cuts size l port
  have mid := h.midLink ha F l port
  cases eq : F.tag (toPort l port) <;>
    simp [Ports.tagCode,cond,num,partNumber,side,mid,eq]

private noncomputable def Ports.slotPart {X} (D : Ports X) (P : Test (X ×ₚ natural)) : NatVal (X ×ₚ natural) :=
  let i := pair fst (sub D.cls (num 1))
  let internal := both (neg (same D.cls (num 0))) (inBoth D.graph P ⊚ i)
  cond (any D.owner) (D.tagCode P ⊚ pair fst (first D.owner)) (cond internal (num 0) (num 2))

open scoped Classical in
private theorem route_unowned {T n b} (hl : T.labelling n) (hb : b ∈ T.bags) {K : Core b} (hk : K.models)
    (cuts : CutInterfaces (T := T) K) {A} (s : (cut K.graph A).ncard = 3) (a : Slot K.edges)
    (unowned : ¬ ∃ l : TriAt T b, a.key ∈ l.val.labels) :
    (routeCut hl hb hk cuts A s).assign a = if ∃ j, a.cls = some j ∧ interior K.graph A j then .left else .right := by
  classical
  simp only [routeCut,dif_neg unowned,interior]
  split <;> rename_i h <;> simp [h]

private theorem route_list {T n b} (hl : T.labelling n) (hb : b ∈ T.bags) {K : Core b} (hk : K.models)
    (cuts : CutInterfaces (T := T) K) {A} (s : (cut K.graph A).ncard = 3) (p : Part) :
    let F := routeCut hl hb hk cuts A s
    F.route.list p = (slotsOf K).filter (fun a ↦ decide (F.assign a = p)) := by
  classical cases p <;> rfl

private def zeroPtr : Map Raw (Raw ×ₚ natural) := pair (.id _) (num 0)
private noncomputable def rawId := readConst rawRead 0
private noncomputable def rawEdges : NatVal Raw := edgeCount rawRead ⊚ zeroPtr
private noncomputable def rawTag : Rat Raw := tagValue rawRead ⊚ zeroPtr
private noncomputable def rawLabel : Reader Raw := slotLabel rawRead ⊚ pair (zeroPtr ⊚ fst) snd
private noncomputable def rawSign : Test (Raw ×ₚ natural) := slotSign rawRead ⊚ pair (zeroPtr ⊚ fst) snd
private noncomputable def rawGraph : Network Raw := (bagGraph rawRead).pull zeroPtr
private noncomputable def rawArity : NatVal Raw := ordinal (readConst rawRead 3)
private noncomputable def rawKey : Reader Raw := rawRead ⊚ pair fst (add (num 4) snd)

private theorem Raw.bag {n} {w : Raw.carrier n} {b} (h : Raw.shows w (Bag.encode b)) : BagCells rawRead w 0 b := h.2.bag
private theorem Raw.link {n} {w : Raw.carrier n} {l} (h : Raw.shows w (Link.encode l)) : LinkCells rawRead w 0 l := h.2.link

private theorem Raw.arity {n} {w : Raw.carrier n} {l} (h : Raw.shows w (Link.encode l)) : rawArity.get w = l.keys.length := by
  have room := h.2.room; simp [Link.encode] at room
  exact ordinal_spec (by omega) (Raw.link h).size

private noncomputable def connectedEnd : Test (rational ×ₚ Raw) :=
  either (eq fst (readConst rawRead 1 ⊚ snd)) (eq fst (readConst rawRead 2 ⊚ snd))

private theorem connectedEnd_spec {n} {w : Raw.carrier n} {l} (h : Raw.shows w (Link.encode l)) (a : ℕ) :
    connectedEnd.get (n := n) ((a:ℚ),w) ↔ l.incident a := by
  change ((a:ℚ) = rawRead.get (w,1) ∨ (a:ℚ) = rawRead.get (w,2)) ↔ _
  rw [(Raw.link h).left,(Raw.link h).right]; simp [Link.incident]

private noncomputable def holdsKey : Test (rational ×ₚ Raw) :=
  someBelow (rawArity ⊚ snd) (eq (fst ⊚ fst) (rawKey ⊚ pair (snd ⊚ fst) snd))

private theorem holdsKey_spec {n} {w : Raw.carrier n} {l} (h : Raw.shows w (Link.encode l)) (a : ℕ) :
    holdsKey.get (n := n) ((a:ℚ),w) ↔ a ∈ l.labels := by
  have room := h.2.room; simp [Link.encode] at room
  rw [holdsKey,someBelow_spec (X := rational ×ₚ Raw) (rawArity ⊚ snd) _ ((a:ℚ),w) (by omega : l.keys.length ≤ n) (Raw.arity h)]
  constructor
  · rintro ⟨j,eq⟩
    change (a:ℚ) = rawKey.get (w,j.val) at eq
    have hit : a = l.keys[j.val] := Nat.cast_inj.mp (eq.trans ((Raw.link h).keys j))
    exact hit ▸ List.getElem_mem ..
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨j,hj⟩,(congrArg Nat.cast eq.symm).trans ((Raw.link h).keys ⟨j,hj⟩).symm⟩

private noncomputable def portTest {X} (bag : Map X Raw) (ls : Vec X Raw) : Test (X ×ₚ natural) :=
  both (connectedEnd ⊚ pair (rawId ⊚ bag ⊚ fst) ls.item) (same (rawArity ⊚ ls.item) (num 3))

private noncomputable def portsOf {X} (bag : Map X Raw) (ls : Vec X Raw) (G : Network X) (cls : NatVal (X ×ₚ natural)) : Ports X :=
  let l := ls.item ⊚ pair fst (fst ⊚ snd)
  let lab := rawLabel ⊚ pair (bag ⊚ fst) (snd ⊚ snd)
  ⟨G,rawEdges ⊚ bag,ls.len,portTest bag ls,holdsKey ⊚ pair lab l,cls⟩

private theorem portsOf_spec {X n} (x : X.carrier n) (bag : Map X Raw) (ls : Vec X Raw)
    {G : Network X} {cls : NatVal (X ×ₚ natural)} {b : Bag} {K : Core b} {T : SumTree}
    (hb : Raw.shows (bag.get x) b.encode) (hl : ls.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links)
    (hg : G.Presents x K.graph) (hc : ∀ i : Fin b.edges, cls.get (x,i.val) = classValue (K.cls i)) :
    (portsOf bag ls G cls).Presents x K T := by
  have cell := Raw.bag hb
  have space := hb.2.room
  have size := (Playback.bag_length b).1
  refine ⟨hg,by omega,hl.room.le,cell.edge,hl.length,?_,?_,hc⟩
  · intro j
    have l := hl.at_ j
    change (connectedEnd.get (rawId.get (bag.get x),ls.item.get (x,j.val)) ∧ rawArity.get (ls.item.get (x,j.val)) = 3) ↔ _
    rw [show rawId.get (bag.get x) = (b.id:ℚ) from cell.id,connectedEnd_spec l,Raw.arity l]
  · intro j i
    change holdsKey.get (rawLabel.get (bag.get x,i.val),ls.item.get (x,j.val)) ↔ _
    rw [show rawLabel.get (bag.get x,i.val) = (b.label i:ℚ) from cell.label_spec i,holdsKey_spec (hl.at_ j)]

private theorem Ports.Presents.slotPart {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    {k} (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (size : (cut K.graph A).ncard = 3) (i : Fin b.edges) :
    (D.slotPart P).get (x,i.val) = partNumber ((routeCut hl hb hk cuts A size).assign ⟨b.label i,K.cls i,K.neg i⟩) := by
  classical
  let F := routeCut hl hb hk cuts A size
  let a : Slot K.edges := ⟨b.label i,K.cls i,K.neg i⟩
  by_cases owned : (any D.owner).get (x,i.val)
  · obtain ⟨j,eq,bd,test,hit⟩ := selected_spec D.owner (x,i.val) owned
    change j.val < D.links.get x at bd
    let l : Fin T.links.length := ⟨j.val,h.links ▸ bd⟩
    have port := (h.tri l).mp test
    have mem := (h.mem l i).mp hit
    have at_ : F.assign a = F.tag (toPort l port) := F.whole _ _ mem
    change _ = partNumber (F.assign a)
    rw [at_]
    simp only [Ports.slotPart,cond,owned,if_true,Map.comp,pair,fst,eq]
    exact h.tagCode ha F cuts size l port
  · have no := mt (h.owner i).mpr owned
    rw [route_unowned hl hb hk cuts size _ no]
    cases eq : K.cls i with
    | none => simp [Ports.slotPart,cond,owned,neg,same,num,h.cls,eq,classValue,partNumber,both]
    | some j =>
      by_cases s : interior K.graph A j
      · obtain ⟨ht,hh⟩ := s
        simp [Ports.slotPart,cond,owned,neg,same,num,h.cls,eq,classValue,partNumber,inBoth,both,Map.comp,pair,
          fst,sub,h.graph.source,h.graph.target,ha,interior,ht,hh]
      · simp [Ports.slotPart,cond,owned,neg,same,num,h.cls,eq,classValue,partNumber,inBoth,both,Map.comp,pair,
          fst,sub,h.graph.source,h.graph.target,ha,interior]
        split <;> rfl

private noncomputable def predMux : Mux predicate where
  branch p a b := either (both p a) (both (neg p) b)
  yes p a b x hp := propext ⟨fun h ↦ h.elim And.right (fun h ↦ (h.1 hp).elim),fun h ↦ .inl ⟨hp,h⟩⟩
  no p a b x hp := propext ⟨fun h ↦ h.elim (fun h ↦ (hp h.1).elim) And.right,fun h ↦ .inr ⟨hp,h⟩⟩

private abbrev SlotData := rational ×ₚ (natural ×ₚ predicate)
private noncomputable def slotMux : Mux SlotData := prodMux ratMux (prodMux natMux predMux)
private def SlotData.shows {n e} (x : SlotData.carrier n) (a : Slot e) :=
  x.1 = (a.key:ℚ) ∧ x.2.1 = classValue a.cls ∧ (x.2.2 ↔ a.neg = true)

private noncomputable def slots {X} (D : Ports X) (label : Reader X) (sign : Test (X ×ₚ natural)) : Vec X SlotData :=
  ⟨D.occ,pair label (pair D.cls sign)⟩

private theorem slots_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    (label : Reader X) (sign : Test (X ×ₚ natural)) (room : b.edges < n)
    (hl : ∀ i : Fin b.edges, label.get (x,i.val) = (b.label i:ℚ)) (hs : ∀ i : Fin b.edges, sign.get (x,i.val) ↔ K.neg i = true) :
    (slots D label sign).Shows x SlotData.shows (slotsOf K) := by
  refine ⟨by simpa [slotsOf],by simp [slots,slotsOf,h.occ],fun j ↦ ?_⟩
  let i : Fin b.edges := ⟨j.val,by simpa [slotsOf] using j.isLt⟩
  simpa [slots,slotsOf,SlotData.shows,pair] using And.intro (hl i) (And.intro (h.cls i) (hs i))

private noncomputable def partSlots {X} (D : Ports X) (P : Test (X ×ₚ natural)) (old : Vec X SlotData) (p : Part) :=
  old.select (same (D.slotPart P) (num (partNumber p)))

private theorem partSlots_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    {k} (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) {old : Vec X SlotData} (ho : old.Shows x SlotData.shows (slotsOf K)) (p : Part) :
    (partSlots D P old p).Shows x SlotData.shows ((routeCut hl hb hk cuts A s).route.list p) := by
  classical
  rw [route_list]
  apply ho.select
  · intro j
    let i : Fin b.edges := ⟨j.val,by simpa [slotsOf] using j.isLt⟩
    have eq := h.slotPart ha hl hb hk cuts s i
    simp only [slotsOf,List.getElem_ofFn,decide_eq_true_eq,same,num]
    rw [eq]
    cases p <;> cases (routeCut hl hb hk cuts A s).assign ⟨b.label i,K.cls i,K.neg i⟩ <;> decide
  · have := hk.2.1; have := h.graph.vertices; omega

private noncomputable def lowerItem {X} (D : Network X) (side : Test (X ×ₚ natural)) : Map (X ×ₚ SlotData) SlotData :=
  let s := snd
  let c := fst ⊚ snd ⊚ s
  let key := pair fst (sub c (num 1))
  let E := D.capEdges side
  let valid := both (neg (same c (num 0))) (E.member ⊚ key)
  pair (fst ⊚ s) (pair (cond valid (add (E.rank ⊚ key) (num 1)) (num 0)) (snd ⊚ snd ⊚ s))

private theorem lowerItem_spec {X n x D G} (h : @Network.Presents v e X n D x G)
    {side : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin v, side.get (x,i.val) ↔ i ∈ A)
    {w : SlotData.carrier n} {a : Slot e} (hw : SlotData.shows w a) :
    SlotData.shows ((lowerItem D side).get (x,w)) (lowerSlot (CapEdges G A) a) := by
  classical
  have E := capEdges_spec h side A ha
  refine ⟨hw.1,?_,hw.2.2⟩
  cases cj : a.cls with
  | none => simp [lowerItem,lowerSlot,pair,Map.comp,fst,snd,cond,both,neg,same,num,hw.2.1,cj,classValue]
  | some j =>
    have isKept : (D.capEdges side).member.get (x,j.val) ↔ j ∈ CapEdges G A := by
      change (j.val < D.edges.get x ∧ (side.get (x,D.tail.get (x,j.val)) ∨ side.get (x,D.head.get (x,j.val)))) ↔ _
      simp only [h.eSize,j.isLt,true_and,h.source,h.target,ha]; rfl
    by_cases mem : j ∈ CapEdges G A
    · have rank := E.rank ⟨j,mem⟩
      simp only [lowerItem,lowerSlot,lowerEdge,cj,Option.bind_some,dif_pos mem,Map.comp,pair,fst,snd,cond,both,neg,
        same,num,sub,add,hw.2.1,classValue,Option.map_some,Option.getD_some,Nat.add_one_ne_zero,
        not_false_eq_true,Nat.add_sub_cancel,true_and,isKept,mem,if_true]
      exact congrArg (·+1) rank
    · have z : (lowerSlot (CapEdges G A) a).cls = none := by
        change a.cls.bind (lowerEdge _) = none
        rw [cj]
        change lowerEdge (CapEdges G A) j = none
        exact dif_neg mem
      rw [z]
      simp [lowerItem,Map.comp,pair,fst,snd,cond,both,neg,same,num,sub,add,hw.2.1,cj,classValue,isKept,mem]

private noncomputable def freshEntries {X} (G : Network X) (shore : Test (X ×ₚ natural)) (key : Reader X) : Vec X SlotData :=
  let edge := (G.cutEdges shore).pick
  let tail := G.tail ⊚ pair fst edge
  ⟨num 3,pair key (pair (add edge (num 1)) (neg (shore ⊚ pair fst tail)))⟩

private theorem freshEntries_spec {X n x D G} (h : @Network.Presents v e X n D x G)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A) (hc : (cut G A).ncard = 3)
    {key : Reader X} {name : Fin 3 → ℕ} (hk : ∀ i : Fin 3, key.get (x,i.val) = (name i:ℚ)) (room : 3 < n) :
    (freshEntries D P key).Shows x SlotData.shows (freshSlots G A (cutOrder hc) name) := by
  have E := cutEdges_spec h P A ha
  refine ⟨by simpa [freshSlots],by simp [freshEntries,num,freshSlots],fun j ↦ ?_⟩
  let i : Fin 3 := ⟨j.val,by simpa [freshSlots] using j.isLt⟩
  have pick : (D.cutEdges P).pick.get (x,i.val) = ((cutOrder hc i).val).val := E.pick (finCongr hc.symm i)
  simp only [freshSlots,List.getElem_ofFn]
  change key.get (x,i.val) = _ ∧ (D.cutEdges P).pick.get (x,i.val)+1 = _ ∧ _
  refine ⟨hk i,congrArg (·+1) pick,?_⟩
  change (¬ P.get (x,D.tail.get (x,(D.cutEdges P).pick.get (x,i.val)))) ↔ refFlip G A (cutOrder hc i) = true
  rw [pick,h.source,ha]; simp [refFlip]

private noncomputable def armEntries {X} (D : Ports X) (P : Test (X ×ₚ natural)) (old : Vec X SlotData)
    (key : Reader X) (p : Part) : Vec X SlotData :=
  let side := if p = .right then neg P else P
  let both_ := (partSlots D P old p).append slotMux (freshEntries D.graph P key)
  both_.map (lowerItem D.graph side ⊚ pair (fst ⊚ fst) snd)

private theorem armEntries_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    {k} (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) {old : Vec X SlotData} (ho : old.Shows x SlotData.shows (slotsOf K))
    (p : Part) (key : Reader X) (keys : ∀ j : Fin 3, key.get (x,j.val) = ((makeLayer T k b p).key j:ℚ))
    (room : (armSlots k (routeCut hl hb hk cuts A s) (cutOrder s) p).length < n) :
    (armEntries D P old key p).Shows x SlotData.shows (armSlots k (routeCut hl hb hk cuts A s) (cutOrder s) p) := by
  let F := routeCut hl hb hk cuts A s
  have q := partSlots_spec h ha hl hb hk cuts s ho p
  have low : 3 < n := by have := hk.2.1; have := h.graph.vertices; omega
  have fresh := freshEntries_spec h.graph ha s keys low
  have long : (F.route.list p).length + (freshSlots K.graph A (cutOrder s) (makeLayer T k b p).key).length < n := by
    simpa only [armSlots,List.length_map,List.length_append] using room
  have mix := q.append slotMux fresh long
  apply Vec.map_shows mix _ (lowerSlot (CapEdges K.graph (retained A p))) SlotData.shows
  intro i
  apply lowerItem_spec h.graph _ (mix.at_ i)
  intro u
  cases p <;> simp [retained,neg,ha]

private noncomputable def always {X : Shape} : Test X := same (num 0) (num 0)
private def never {X : Shape} : Test X := neg (same (num 0) (num 0))

private structure CoreView (X : Shape) where
  graph : Network X
  cls : NatVal (X ×ₚ natural)
  sign : Test (X ×ₚ natural)

private abbrev CoreView.Shows {X n} (C : CoreView X) (x : X.carrier n) {b : Bag} (K : Core b) :=
  SignedCore C.graph C.cls C.sign x K

private def CoreView.pull {X Y} (C : CoreView X) (f : Map Y X) : CoreView Y :=
  ⟨C.graph.pull f,C.cls ⊚ pair (f ⊚ fst) snd,C.sign ⊚ pair (f ⊚ fst) snd⟩

private theorem core_pull {X Y n C x b K} (f : Map Y X) (h : @CoreView.Shows X n C (f.get x) b K) :
    (C.pull f).Shows x K := ⟨h.graph.pull f,h.code,h.signs⟩

private noncomputable def CoreView.cells {X} (C : CoreView X) : Rat (X ×ₚ (natural ×ₚ natural)) :=
  let row := fst ⊚ snd
  let j := snd ⊚ snd
  let p := pair fst j
  choose (same row (num 0)) (choose (same j (num 0)) (rat (C.graph.verts ⊚ fst)) (rat (C.graph.edges ⊚ fst)))
    (choose (same row (num 1)) (rat (C.graph.tail ⊚ p))
    (choose (same row (num 2)) (rat (C.graph.head ⊚ p))
    (choose (same row (num 3)) (rat (C.cls ⊚ p)) (truth (C.sign ⊚ p)))))

private noncomputable def CoreView.pack {X} (C : CoreView X) : Table X := grid C.cells

private noncomputable def field {X} (M : Table X) (r : ℕ) : Reader X := atCell (M ⊚ fst) (num r) snd
private noncomputable def CoreView.fromTable {X} (M : Table X) : CoreView X :=
  ⟨⟨ordinal (atCell M (num 0) (num 0)),ordinal (atCell M (num 0) (num 1)),ordinal (field M 1),ordinal (field M 2)⟩,
    ordinal (field M 3),nz (field M 4)⟩

private theorem lookup_packed {X n} (C : CoreView X) (x : X.carrier n) {i j} (a : i < n) (b : j < n) :
    Query.lookup (C.pack.get x) (i:ℚ) (j:ℚ) = C.cells.get (x,i,j) := Query.lookup_at _ ⟨i,a⟩ ⟨j,b⟩

private theorem ordinal_le {X n} {a : Rat X} {x : X.carrier n} {k : ℕ} (hk : k ≤ n) (eq : a.get x = (k:ℚ)) :
    (ordinal a).get x = k := by
  rcases hk.lt_or_eq with h | he
  · exact ordinal_spec h eq
  · subst k
    change Query.rank n (a.get x) = n
    rw [eq]
    simpa only [Query.rank,TapeData.Uniform.count,Nat.cast_lt,min_self] using (Fin.card_filter_val_lt (n := n) (m := n))

private theorem core_saved {X n C x b K} (h : @CoreView.Shows X n C x b K) (size : 4 < n) (room : b.edges ≤ n) :
    (CoreView.fromTable C.pack).Shows x K := by
  have tab (r j : ℕ) (hr : r < n) (hj : j < n) :
      (field C.pack r).get (x,j) = C.cells.get (x,r,j) := lookup_packed C x hr hj
  have V : (atCell C.pack (num 0) (num 0)).get x = (K.verts:ℚ) := by
    trans C.cells.get (x,0,0)
    · exact lookup_packed C x (i := 0) (j := 0) (by omega) (by omega)
    · simp [CoreView.cells,choose,same,num,rat,Map.comp,pair,fst,snd,h.graph.vSize]
  have E : (atCell C.pack (num 0) (num 1)).get x = (K.edges:ℚ) := by
    trans C.cells.get (x,0,1)
    · exact lookup_packed C x (i := 0) (j := 1) (by omega) (by omega)
    · simp [CoreView.cells,choose,same,num,rat,Map.comp,pair,fst,snd,h.graph.eSize]
  refine ⟨⟨h.graph.vertices,h.graph.arcs,ordinal_le h.graph.vertices V,ordinal_le h.graph.arcs E,?_,?_⟩,?_,?_⟩
  · intro i
    apply ordinal_spec ((K.graph.tail i).isLt.trans_le h.graph.vertices)
    rw [tab 1 i.val (by omega) (i.isLt.trans_le h.graph.arcs)]
    simp [CoreView.cells,choose,same,num,rat,Map.comp,pair,fst,snd,h.graph.source]
  · intro i
    apply ordinal_spec ((K.graph.head i).isLt.trans_le h.graph.vertices)
    rw [tab 2 i.val (by omega) (i.isLt.trans_le h.graph.arcs)]
    simp [CoreView.cells,choose,same,num,rat,Map.comp,pair,fst,snd,h.graph.target]
  · intro i
    have cl : classValue (K.cls i) ≤ n := by
      cases K.cls i with
      | none => exact Nat.zero_le _
      | some j => exact j.isLt.trans_le h.graph.arcs
    apply ordinal_le cl
    rw [tab 3 i.val (by omega) (i.isLt.trans_le room)]
    simp [CoreView.cells,choose,same,num,rat,Map.comp,pair,fst,snd,h.code]
  · intro i
    change (field C.pack 4).get (x,i.val) ≠ 0 ↔ _
    rw [tab 4 i.val (by omega) (i.isLt.trans_le room)]
    simp [CoreView.cells,choose,same,num,truth,Map.comp,pair,fst,snd,TapeData.Uniform.indicator,h.signs]

private noncomputable def underlyingCore : CoreView Raw :=
  ⟨rawGraph.coreGraph,rawGraph.classCode,rawGraph.coreSign rawSign⟩

private theorem raw_core {n} {x : Raw.carrier n} {b : Bag} (h : Raw.shows x b.encode) {G : Graph v b.edges}
    (he : b.rep = .cographic v G) (hc : G.Connected) {M} (hr : b.represents M) :
    underlyingCore.Shows x (Canonical.core b G) := by
  have raw := Raw.bag h
  have ng : rawGraph.Presents x G := (raw.network (Or.inr he) hc).pull zeroPtr
  have model : Canonical.Model G M := ⟨hc,hr.1,by simpa [Bag.represents,he] using hr.2⟩
  exact ⟨coreGraph_spec ng model,classCode_spec ng model,coreSign_spec ng hc raw.sign_spec⟩

private noncomputable def slotChains {X} (G : Network X) (S : Vec X SlotData) : Chains X :=
  ⟨G,S.len,fst ⊚ snd ⊚ S.item,dim,dim,snd ⊚ snd ⊚ S.item,num 0⟩

private noncomputable def realizedWords {X} (G : Network X) (S : Vec X SlotData) (id : Rat X) : Record X :=
  graphWords id (rat (num 1)) (slotChains G S).expand (fst ⊚ S.item) never

private noncomputable def realizedCore {X} (G : Network X) (S : Vec X SlotData) : CoreView X :=
  ⟨G,fst ⊚ snd ⊚ S.item,snd ⊚ snd ⊚ S.item⟩

private theorem realized_spec {X n x D G} (h : @Network.Presents v e X n D x G)
    (hv : 4 ≤ v) (hs : SimpleGraphDisplay G) (hc : VertexConnected G) (xs : List (Slot e)) (full : HasClasses xs)
    (id : ℕ) {I : Rat X} (hid : I.get x = (id:ℚ)) (S : Vec X SlotData) (entries : S.Shows x SlotData.shows xs)
    (room : v+xs.length < n) (space : (realize hv hs hc xs full id).bag.encode.length < n) :
    let F := realize hv hs hc xs full id
    RecordShows (realizedWords D S I) x F.bag.encode ∧ (realizedCore D S).Shows x F.core := by
  classical
  let c (i : Fin xs.length) := xs[i.val].cls
  let flip (i : Fin xs.length) := xs[i.val].neg
  let u : Fin v := ⟨0,by omega⟩
  have all (j : Fin e) : ∃ i, c i = some j := by
    obtain ⟨a,mem,he⟩ := full j
    obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp mem; exact ⟨⟨i,b⟩,he⟩
  let nr (j : Fin e) : Option (Fiber c (some j)) := none
  let E := (selectedExpansion c all nr nr (by simp [nr]) u flip).val
  let C := slotChains D S
  have H : C.Input x G c nr nr flip := ⟨h,room,entries.length,fun i ↦ (entries.at_ i).2.1,
    fun _ ↦ rfl,fun _ ↦ rfl,fun i ↦ (entries.at_ i).2.2⟩
  have H' := H.layout all (by simp [nr]) u (.inl u) rfl
  have net : C.expand.Presents x (E.graph G) := H'.expand
  let b := E.bag G id (fun i ↦ xs[i.val].key) (fun _ ↦ false)
  have out : RecordShows (realizedWords D S I) x b.encode := graphWords_spec net I (rat (num 1)) _ never
    (Or.inr ⟨rfl,rfl⟩) hid (fun i ↦ (entries.at_ i).1) (fun _ ↦ by simp [never,neg,same,num,b,Expansion.bag]) space
  have ec : E.cls = c := (selectedExpansion c all nr nr (by simp [nr]) u flip).property.1
  have ef : E.flip = flip := (selectedExpansion c all nr nr (by simp [nr]) u flip).property.2.1
  refine ⟨out,⟨h,?_,?_⟩⟩
  · intro i
    change (S.item.get (x,i.val)).2.1 = classValue (E.cls i)
    rw [ec]; exact (entries.at_ i).2.1
  · intro i
    change (S.item.get (x,i.val)).2.2 ↔ (E.flip i ^^ false) = true
    rw [ef,Bool.xor_false]; exact (entries.at_ i).2.2

private noncomputable def Vec.branch {X Y} (m : Mux Y) (p : Test X) (a b : Vec X Y) : Vec X Y :=
  ⟨cond p a.len b.len,m.branch (p ⊚ fst) a.item b.item⟩

private theorem Vec.branch_yes {X Y n α} (x : X.carrier n) (R : Y.carrier n → α → Prop) {ls}
    (m : Mux Y) (p : Test X) (a b : Vec X Y) (hit : p.get x) (h : a.Shows x R ls) :
    (Vec.branch m p a b).Shows x R ls := by
  refine ⟨h.room,(if_pos hit).trans h.length,fun i ↦ ?_⟩
  exact (m.yes (p ⊚ fst) a.item b.item (x,i.val) hit) ▸ h.at_ i

private theorem Vec.branch_no {X Y n α} (x : X.carrier n) (R : Y.carrier n → α → Prop) {ls}
    (m : Mux Y) (p : Test X) (a b : Vec X Y) (hit : ¬ p.get x) (h : b.Shows x R ls) :
    (Vec.branch m p a b).Shows x R ls := by
  refine ⟨h.room,(if_neg hit).trans h.length,fun i ↦ ?_⟩
  exact (m.no (p ⊚ fst) a.item b.item (x,i.val) hit) ▸ h.at_ i

private def BundleShows {n} (x : SlotData.carrier n) (a : BundleSlot) :=
  x.1 = (a.key:ℚ) ∧ x.2.1 = a.lane.val ∧ (x.2.2 ↔ a.neg = true)

private noncomputable def asBundle {X} (G : Network X) (P : Test (X ×ₚ natural)) : Map (X ×ₚ SlotData) SlotData :=
  let s := snd
  let c := fst ⊚ snd ⊚ s
  let key := pair fst (sub c (num 1))
  let cut := G.cutEdges P
  let valid := both (neg (same c (num 0))) (cut.member ⊚ key)
  let sign := snd ⊚ snd ⊚ s
  let flip := neg (P ⊚ pair fst (G.tail ⊚ key))
  pair (fst ⊚ s) (pair (cond valid (cut.rank ⊚ key) (num 0)) (predMux.branch valid (complementBit flip sign) sign))

private theorem asBundle_spec {X n x D G} (h : @Network.Presents v e X n D x G)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin v, P.get (x,i.val) ↔ i ∈ A)
    (size : (cut G A).ncard = 3) {a : Slot e} {w : SlotData.carrier n} (hw : SlotData.shows w a) :
    BundleShows ((asBundle D P).get (x,w)) (bundleOld G A (cutOrder size) a) := by
  classical
  have E := cutEdges_spec h P A ha
  have hit (j : Fin e) : (D.cutEdges P).member.get (x,j.val) ↔ j ∈ cut G A := by
    refine (E.full (pad h.arcs j)).trans ⟨?_,fun hj ↦ ⟨⟨j,hj⟩,rfl⟩⟩
    rintro ⟨k,eq⟩; exact (show k.val=j from Fin.ext eq) ▸ k.property
  by_cases found : ∃ j : cut G A, a.cls = some j.val
  · let j := found.choose
    have hc : a.cls = some j.val := found.choose_spec
    have f : (¬ P.get (x,(G.tail j.val).val)) ↔ refFlip G A j.val = true := by rw [ha]; simp [refFlip]
    have rank : (D.cutEdges P).rank.get (x,j.val.val) = ((cutOrder size).symm j).val := E.rank j
    rw [bundleOld_with _ a j hc]
    refine ⟨hw.1,?_,?_⟩
    · simpa [asBundle,Map.comp,pair,fst,snd,cond,same,num,sub,both,neg,hw.2.1,hc,classValue,hit,j.property] using rank
    · simp only [asBundle,Map.comp,pair,fst,snd,cond,neg,same,num,sub,both,hw.2.1,hc,classValue,
        Option.map_some,Option.getD_some,Nat.add_one_ne_zero,not_false_eq_true,Nat.add_sub_cancel,
        true_and,hit,j.property,if_true,predMux,either,complementBit,h.source,hw.2.2,false_and,or_false]
      rw [f]; cases refFlip G A j.val <;> cases a.neg <;> decide
  · cases hc : a.cls with
    | none =>
      simp [bundleOld,found,BundleShows,asBundle,Map.comp,pair,fst,snd,cond,neg,same,num,sub,both,hw.1,hw.2.1,
        hc,classValue,predMux,either,hw.2.2]
    | some j =>
      have out : j ∉ cut G A := fun hj ↦ found ⟨⟨j,hj⟩,hc⟩
      simp [bundleOld,found,BundleShows,asBundle,Map.comp,pair,fst,snd,cond,neg,same,num,sub,both,hw.1,hw.2.1,
        hc,classValue,predMux,either,hw.2.2,hit,out]

private noncomputable def bundleNew {X} (key : Reader X) : Vec X SlotData :=
  ⟨num 3,pair key (pair snd always)⟩

private theorem bundleNew_spec {X n} (x : X.carrier n) (key : Reader X) (name : Fin 3 → ℕ)
    (hk : ∀ i : Fin 3, key.get (x,i.val) = (name i:ℚ)) (room : 3 < n) :
    (bundleNew key).Shows x BundleShows (bundleFresh name) := by
  refine ⟨by simpa [bundleFresh],by simp [bundleNew,num,bundleFresh],fun j ↦ ?_⟩
  let i : Fin 3 := ⟨j.val,by simpa [bundleFresh] using j.isLt⟩
  simp only [bundleFresh,List.getElem_ofFn]
  exact ⟨hk i,rfl,iff_of_true rfl rfl⟩

private noncomputable def ringBags {X} (S : Vec X SlotData) : Network X :=
  let lane := fst ⊚ snd ⊚ S.item
  ⟨num 3,S.len,lane,cond (same lane (num 2)) (num 0) (add lane (num 1))⟩

private theorem ringBags_spec {X n} (x : X.carrier n) (S : Vec X SlotData) (ss : List BundleSlot)
    (h : S.Shows x BundleShows ss) (room : 3 < n) :
    (ringBags S).Presents x (bundleGraph (fun i : Fin ss.length ↦ ss[i.val].lane)) := by
  refine ⟨room.le,h.room.le,rfl,h.length,fun i ↦ (h.at_ i).2.1,fun i ↦ ?_⟩
  let j := ss[i.val].lane
  have lane : (S.item.get (x,i.val)).2.1 = j.val := (h.at_ i).2.1
  simp only [ringBags,cond,same,Map.comp,fst,snd,num,add,lane]
  change (if j.val = 2 then 0 else j.val+1) = (j+1).val
  exact (show ∀ z : Fin 3, (if z.val = 2 then 0 else z.val+1) = (z+1).val by decide) j

private noncomputable def bundleWords {X} (id : Rat X) (S : Vec X SlotData) : Record X :=
  graphWords id (rat (num 0)) (ringBags S) (fst ⊚ S.item) (snd ⊚ snd ⊚ S.item)

private theorem bundleWords_spec {X n} (x : X.carrier n) (id : Rat X) (z : ℕ) (hId : id.get x = (z:ℚ))
    (S : Vec X SlotData) (ss : List BundleSlot) (h : S.Shows x BundleShows ss) (room : 3 < n)
    (space : (bundleBag z ss).encode.length < n) : RecordShows (bundleWords id S) x (bundleBag z ss).encode :=
  graphWords_spec (ringBags_spec x S ss h room) _ _ _ _ (Or.inl ⟨rfl,rfl⟩) hId (fun i ↦ (h.at_ i).1)
    (fun i ↦ (h.at_ i).2.2) space

private noncomputable def bundleEntries {X} (D : Ports X) (P : Test (X ×ₚ natural)) (old : Vec X SlotData)
    (two : Test X) (key : Part → Reader X) : Vec X SlotData :=
  let mid := (partSlots D P old .middle).map (asBundle D.graph P ⊚ pair (fst ⊚ fst) snd)
  let r := bundleNew (key .right)
  mid.append slotMux (Vec.branch slotMux two ((bundleNew (key .left)).append slotMux r) r)

private theorem bundleEntries_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T)
    {P : Test (X ×ₚ natural)} {A} (ha : ∀ i : Fin K.verts, P.get (x,i.val) ↔ i ∈ A)
    {k} (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) {old : Vec X SlotData} (ho : old.Shows x SlotData.shows (slotsOf K))
    (two : Test X) (t : Bool) (ht : two.get x ↔ t = true) (key : Part → Reader X)
    (keys : ∀ p (j : Fin 3), (key p).get (x,j.val) = ((makeLayer T k b p).key j:ℚ))
    (space : let F := routeCut hl hb hk cuts A s; (bundleRec F.route.middle (cutOrder s) (sideLayers T k b t)).length < n) :
    (bundleEntries D P old two key).Shows x BundleShows
      (bundleRec (routeCut hl hb hk cuts A s).route.middle (cutOrder s) (sideLayers T k b t)) := by
  let F := routeCut hl hb hk cuts A s
  have mid := partSlots_spec h ha hl hb hk cuts s ho .middle
  have room : 3 < n := by have := hk.2.1; have := h.graph.vertices; omega
  have fresh p := bundleNew_spec x (key p) _ (keys p) room
  have mapped := Vec.map_shows mid (asBundle D.graph P ⊚ pair (fst ⊚ fst) snd) (bundleOld K.graph A (cutOrder s))
    BundleShows (fun i ↦ asBundle_spec h.graph ha s (mid.at_ i))
  cases t with
  | false =>
    have no := mt ht.mp Bool.false_ne_true
    simp only [bundleRec,sideLayers,sideList,Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_append,List.length_map,bundleFresh,List.length_ofFn] at space
    exact mapped.append slotMux (Vec.branch_no x BundleShows _ _ _ _ no (fresh .right)) (by simpa [Routing.list,sideLayers,sideList,bundleFresh] using space)
  | true =>
    have yes := ht.mpr rfl
    simp only [bundleRec,sideLayers,sideList,ite_true,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,List.length_map,bundleFresh,List.length_ofFn] at space
    have both := (fresh .left).append slotMux (fresh .right) (by simp [bundleFresh]; omega)
    exact mapped.append slotMux (Vec.branch_yes x BundleShows _ _ _ _ yes both) (by simpa [Routing.list,sideLayers,sideList,bundleFresh] using space)

private abbrev BagItem := Raw ×ₚ (table ×ₚ natural)

private structure Scene (X : Shape) where
  phys : Rat X
  bags : Vec X BagItem
  links : Vec X Raw

private def Scene.rawBags {X} (S : Scene X) := S.bags.map (fst ⊚ snd)

private def Scene.Reads {X n} (S : Scene X) (x : X.carrier n) (k : ℕ) (T : SumTree) : Prop :=
  S.phys.get x = (k:ℚ) ∧ S.rawBags.Shows x (fun w b ↦ Raw.shows w (Bag.encode b)) T.bags ∧
    S.links.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links

private noncomputable def rawLabels : Record Raw := ⟨rawEdges,rawLabel⟩

private theorem rawLabels_spec {n w b} (h : @Raw.shows n w (Bag.encode b)) :
    rawLabels.Shows w (fun r (a : ℕ) ↦ r = (a:ℚ)) (bagRecord b) := by
  have cells := Raw.bag h
  have size := (Playback.bag_length b).1
  have bound := cells.space
  refine ⟨by simp [bagRecord]; omega,?_,fun i ↦ ?_⟩
  · rw [show (bagRecord b).length = b.edges by simp [bagRecord]]; exact cells.edge
  · let j : Fin b.edges := ⟨i.val,by simpa [bagRecord] using i.isLt⟩
    exact (cells.label_spec j).trans (congrArg Nat.cast (by simp [bagRecord,j]))

private noncomputable def Scene.allLabels {X} (S : Scene X) : Record X :=
  Vec.join S.bags.len (rawLabels.pull S.rawBags.item)

private theorem allLabels_spec {X n S x k T} (h : @Scene.Reads X n S x k T) (room : T.occurrences < n) :
    S.allLabels.Shows x (fun r (a : ℕ) ↦ r = (a:ℚ)) (T.bags.flatMap bagRecord) := by
  apply Vec.join_shows (ss := T.bags.map bagRecord)
  · simpa only [List.length_map,Scene.rawBags,Vec.map] using h.2.1.length
  · simpa only [List.length_map] using h.2.1.room
  · intro i
    let j : Fin T.bags.length := ⟨i.val,by simpa using i.isLt⟩
    rw [List.getElem_map]; exact (rawLabels_spec (h.2.1.at_ j)).pull S.rawBags.item (x := (x,i.val))
  · simpa [List.length_flatten,List.map_map,Function.comp_def,bagRecord,SumTree.occurrences] using room

private noncomputable def blockStart {X} (base : Rat X) : Reader X :=
  plus (base ⊚ fst) (rat (mul (num 6) snd))

private noncomputable def freeIndex {X} (v : Record X) (base : Rat X) : Test (X ×ₚ natural) :=
  let val := v.item ⊚ pair (fst ⊚ fst) snd
  let lo := blockStart base ⊚ fst
  allBelow (v.len ⊚ fst) (either (lt val lo) (neg (lt val (plus lo (rat (num 6))))))

private noncomputable def vacantStart {X} (v : Record X) (base : Rat X) : Rat X :=
  blockStart base ⊚ pair (.id _) (first (freeIndex v base))

private theorem vacantStart_spec {X n α} {x : X.carrier n} (v : Record X) (ys : List α) (f : α → ℕ)
    (h : v.Shows x (fun r a ↦ r = (f a:ℚ)) ys) (base : Rat X) {z : ℕ} (hz : base.get x = (z:ℚ)) :
    (vacantStart v base).get x = (nextBlock (ys.map f) z:ℚ) := by
  let p := freeIndex v base
  have spec (i : ℕ) : p.get (x,i) ↔ Vacant (ys.map f) z i := by
    rw [show p = freeIndex v base from rfl,freeIndex,
      allBelow_spec (X := X ×ₚ natural) (v.len ⊚ fst) _ (x,i) h.room.le h.length]
    have one (j : Fin ys.length) :
        (v.item.get (x,j.val) < (blockStart base).get (x,i) ∨ ¬ v.item.get (x,j.val) < (blockStart base).get (x,i)+6) ↔
        f ys[j.val] < z+6*i ∨ z+6*i+6 ≤ f ys[j.val] := by
      simp only [h.at_ j,blockStart,plus,Map.comp,fst,hz,rat,mul,num,snd,not_lt]
      norm_cast
    constructor
    · intro all a mem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb; exact (one ⟨j,hj⟩).mp (all ⟨j,hj⟩)
    · intro all j; apply (one j).mpr; exact all _ (List.mem_map_of_mem (List.getElem_mem ..))
  let k := blockIndex (ys.map f) z
  have room : k < n := (block_bound ..).trans_lt (by simpa using h.room)
  have pick := first_valid (i := ⟨k,room⟩) ((spec k).mpr (block_clear (ys.map f) z)) (fun j hj ↦ block_first ((spec j.val).mp hj))
  simp only [vacantStart,Map.comp,pair,Map.id,show (first (freeIndex v base)).get x = k from pick,
    blockStart,plus,fst,hz,rat,mul,num,snd,nextBlock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,k]

private structure Fresh (X : Shape) where
  bag : Rat X
  link : Rat X
  key : Rat X

private noncomputable def Scene.fresh {X} (S : Scene X) : Fresh X :=
  ⟨vacantStart (S.rawBags.map (rawId ⊚ snd)) (rat (num 0)),vacantStart (S.links.map (rawId ⊚ snd)) (rat (num 0)),
    vacantStart S.allLabels S.phys⟩

private def Fresh.Shows {X n} (F : Fresh X) (x : X.carrier n) (k : ℕ) (T : SumTree) :=
  F.bag.get x = (nextBag T:ℚ) ∧ F.link.get x = (nextLink T:ℚ) ∧ F.key.get x = (nextKey T k:ℚ)

private theorem fresh_spec {X n S x k T} (h : @Scene.Reads X n S x k T) (room : T.occurrences < n) : S.fresh.Shows x k T := by
  have labels := vacantStart_spec _ _ id (allLabels_spec h room) S.phys h.1
  simp only [List.map_id_fun,id_eq] at labels
  refine ⟨vacantStart_spec (S.rawBags.map (rawId ⊚ snd)) T.bags Bag.id
    ⟨h.2.1.room,h.2.1.length,fun i ↦ (Raw.bag (h.2.1.at_ i)).id⟩ _ rfl,?_,labels⟩
  exact vacantStart_spec (S.links.map (rawId ⊚ snd)) T.links Link.id
    ⟨h.2.2.room,h.2.2.length,fun i ↦ (Raw.link (h.2.2.at_ i)).id⟩ _ rfl

private noncomputable def Fresh.name {X} (F : Fresh X) (id : Rat X) : Part → Rat X
  | .left => F.bag | .middle => id | .right => plus F.bag (rat (num 1))
private noncomputable def Fresh.keys {X} (F : Fresh X) (p : Part) : Reader X :=
  plus (F.key ⊚ fst) (rat (add (num (3*sideNum p)) snd))
private noncomputable def Fresh.arc {X} (F : Fresh X) (p : Part) : Rat X := plus F.link (rat (num (sideNum p)))

private theorem Fresh.name_spec {X n F x k T} (h : @Fresh.Shows X n F x k T) {id : Rat X} {b : Bag}
    (hid : id.get x = (b.id:ℚ)) (p : Part) : (F.name id p).get x = (newBagId T b p:ℚ) := by
  cases p <;> simp [Fresh.name,newBagId,h.1,hid,plus,rat,num]
private theorem Fresh.keys_spec {X n F x k T} (h : @Fresh.Shows X n F x k T) (b : Bag) (p : Part) (i : Fin 3) :
    (F.keys p).get (x,i.val) = ((makeLayer T k b p).key i:ℚ) := by
  simp [Fresh.keys,plus,rat,add,num,Map.comp,fst,snd,makeLayer,h.2.2,add_assoc]
private theorem Fresh.arc_spec {X n F x k T} (h : @Fresh.Shows X n F x k T) (b : Bag) (p : Part) :
    (F.arc p).get x = ((makeLayer T k b p).link.id:ℚ) := by simp [Fresh.arc,plus,rat,num,makeLayer,h.2.1]

private noncomputable def emptyTable {X : Shape} : Table X := grid (rat (num 0))
private noncomputable def itemMux : Mux BagItem := prodMux rawMux (prodMux tableMux natMux)
private noncomputable def storedCore : CoreView table := CoreView.fromTable (.id _)

private def Stored {n} (w : table.carrier n) {b} (K : Core b) := storedCore.Shows w K

private theorem store_core {X n C x b K} (h : @CoreView.Shows X n C x b K) (space : 4 < n) (occ : b.edges ≤ n) :
    Stored (C.pack.get x) K := by
  let H := core_saved h space occ
  exact ⟨⟨H.graph.vertices,H.graph.arcs,H.graph.vSize,H.graph.eSize,H.graph.source,H.graph.target⟩,H.code,H.signs⟩

private def ItemState {n} (O T : SumTree) (w : BagItem.carrier n) (b : Bag) : Prop :=
  Raw.shows w.1 b.encode ∧
    ((w.2.2 = 0 ∧ Immobile O T b) ∨ (w.2.2 = 1 ∧ ∃ F : ActiveBag O T b, Stored w.2.1 F.frame.core) ∨
     (w.2.2 = 2 ∧ FinalCog O T b) ∨ (w.2.2 = 3 ∧ StrongMiddle T b))

private structure Scene.Shows {X n} (S : Scene X) (x : X.carrier n) (k : ℕ) (O T : SumTree) : Prop where
  phys : S.phys.get x = (k:ℚ)
  bags : S.bags.Shows x (ItemState O T) T.bags
  links : S.links.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links

private theorem Scene.Shows.reads {X n S x k O T} (h : @Scene.Shows X n S x k O T) : S.Reads x k T :=
  ⟨h.phys,⟨h.bags.room,h.bags.length,fun i ↦ (h.bags.at_ i).1⟩,h.links⟩

private noncomputable def mark {X} (bag : Map X Raw) (ls : Vec X Raw) : Test X :=
  both (eq (rawTag ⊚ bag) (rat (num 1))) (someBelow ls.len (portTest bag ls))

private theorem mark_spec {X n} (x : X.carrier n) {b : Bag} {T : SumTree} (bag : Map X Raw) (ls : Vec X Raw)
    (hb : Raw.shows (bag.get x) (Bag.encode b))
    (hl : ls.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links) :
    (mark bag ls).get x ↔ T.marked b := by
  have id : rawId.get (bag.get x) = (b.id:ℚ) := (Raw.bag hb).id
  have tag : rawTag.get (bag.get x) = (displayTag b.rep:ℚ) := (Raw.bag hb).display.1
  have co : rawTag.get (bag.get x) = (1:ℚ) ↔ b.isCographic := by
    rw [tag]; cases h : b.rep <;> simp [displayTag,Bag.isCographic,h]
  change (_ ∧ (someBelow ls.len (portTest bag ls)).get x) ↔ _
  rw [someBelow_spec _ _ x hl.room.le hl.length]
  apply and_congr co
  have test (i : Fin T.links.length) : (portTest bag ls).get (x,i.val) ↔
      T.links[i.val].incident b.id ∧ T.links[i.val].keys.length = 3 := by
    change (connectedEnd.get (rawId.get (bag.get x),ls.item.get (x,i.val)) ∧ rawArity.get (ls.item.get (x,i.val)) = 3) ↔ _
    rw [id,connectedEnd_spec (hl.at_ i),Raw.arity (hl.at_ i)]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨_,List.getElem_mem ..,(test i).mp hi⟩
  · rintro ⟨l,hm,hi⟩; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j,hj⟩,(test ⟨j,hj⟩).mpr hi⟩

private noncomputable def initialScene {X} (D : Reader X) : Scene X :=
  let ls := linksOf D
  let bag := (bagsOf D).item
  let flag := mark bag (ls.pull fst)
  ⟨readConst D 0,⟨(bagsOf D).len,pair bag (pair (tableMux.branch flag (underlyingCore.pack ⊚ bag) emptyTable)
    (cond flag (num 1) (num 0)))⟩,ls⟩

private theorem initialScene_spec {X n D x k T} (h : @TreeCells X n D x k T) (space : 4 < n)
    (hp : T.proper k) (prom : T.inputPromise) : (initialScene D).Shows x k T T := by
  obtain ⟨bags,links⟩ := h.gather
  refine ⟨h.header.cons,⟨bags.room,bags.length,fun i ↦ ?_⟩,links⟩
  let b := T.bags[i.val]
  let bag := (bagsOf D).item
  let ls := (linksOf D).pull (fst : Map (X ×ₚ natural) X)
  let flag := mark bag ls
  let xi : (X ×ₚ natural).carrier n := (x,i.val)
  have raw : Raw.shows (bag.get xi) b.encode := bags.at_ i
  have eq := mark_spec xi bag ls raw (links.pull fst (x := xi))
  have hb : b ∈ T.bags := List.getElem_mem ..
  refine ⟨raw,?_⟩
  by_cases pos : T.marked b
  · have yes : flag.get xi := eq.mpr pos
    obtain ⟨v,G,he,hcon,_,M,rep,good⟩ := prom b hb pos
    let K := Canonical.core b G
    obtain ⟨F,ef⟩ := initial_frame_exact hp prom hb pos (Canonical.core_models he hcon rep good)
    have small (sm : b.edges ≤ 6) : ∃ l : TriAt T b, ¬ IsOld T l.val := by
      obtain ⟨_,l,hl,hi,ha⟩ := pos
      obtain ⟨_,_,pr⟩ := hp.2.2.1 b hb
      have ends := pr l hl hi; simp only [ProperEnd,ha] at ends; omega
    let A : ActiveBag T T b := ⟨F,pos,small⟩
    refine Or.inr (.inl ⟨if_pos yes,A,?_⟩)
    change Stored ((tableMux.branch flag (underlyingCore.pack ⊚ bag) emptyTable).get xi) F.core
    rw [tableMux.yes _ _ _ _ yes,ef]
    have cap := raw.2.room; have := (Playback.bag_length b).1
    exact store_core (raw_core raw he hcon rep) space (by omega)
  · have no := mt eq.mp pos
    exact .inl ⟨if_neg no,hb,pos,hp.2.2.1 b hb,pos⟩

private structure SplitData (X : Shape) where
  bag : Map X Raw
  core : CoreView X
  links : Vec X Raw
  fresh : Fresh X

private noncomputable def SplitData.ports {X} (J : SplitData X) := portsOf J.bag J.links J.core.graph J.core.cls
private noncomputable def SplitData.old {X} (J : SplitData X) :=
  slots J.ports (rawLabel ⊚ pair (J.bag ⊚ fst) snd) J.core.sign
private noncomputable def SplitData.name {X} (J : SplitData X) := J.fresh.name (rawId ⊚ J.bag)
private noncomputable def SplitData.middle {X} (J : SplitData X) : Map X BagItem :=
  let D := J.ports
  let W := bundleWords (rawId ⊚ J.bag) (bundleEntries D D.boundary J.old D.two J.fresh.keys)
  pair W.pack (pair emptyTable (num 3))
private noncomputable def SplitData.arm {X} (J : SplitData X) (p : Part) : Map X BagItem :=
  let D := J.ports
  let P := D.boundary
  let G := D.graph.cap (if p = .right then neg P else P)
  let entries := armEntries D P J.old (J.fresh.keys p) p
  pair (realizedWords G entries (J.name p)).pack (pair (realizedCore G entries).pack (num 1))
private noncomputable def SplitData.layer {X} (J : SplitData X) (p : Part) : Map X Raw :=
  (linkWords (J.fresh.arc p) (J.name p) (rawId ⊚ J.bag) ⟨num 3,J.fresh.keys p⟩).pack

private structure SplitData.Input {X n} (J : SplitData X) (x : X.carrier n) (k : ℕ) (T : SumTree)
    {b : Bag} (K : Core b) : Prop where
  raw : Raw.shows (J.bag.get x) b.encode
  core : J.core.Shows x K
  links : J.links.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) T.links
  fresh : J.fresh.Shows x k T

private theorem SplitData.Input.ports {X n J x k T b K} (h : @SplitData.Input X n J x k T b K) :
    J.ports.Presents x K T := portsOf_spec x _ _ h.raw h.links h.core.graph h.core.code
private theorem SplitData.Input.old {X n J x k T b K} (h : @SplitData.Input X n J x k T b K) :
    J.old.Shows x SlotData.shows (slotsOf K) := by
  have bd := h.raw.2.room; have := (Playback.bag_length b).1
  exact slots_spec h.ports _ _ (by omega) (Raw.bag h.raw).label_spec h.core.signs

private theorem SplitData.Input.layer {X n J x k T b K} (h : @SplitData.Input X n J x k T b K)
    (p : Part) (room : 7 < n) :
    Raw.shows ((J.layer p).get x) (makeLayer T k b p).link.encode := by
  let L := makeLayer T k b p
  have id : (rawId ⊚ J.bag).get x = (b.id:ℚ) := (Raw.bag h.raw).id
  apply Record.pack_spec
  apply linkWords_spec _ _ _ _ _ L.link (Fresh.arc_spec h.fresh b p) (Fresh.name_spec h.fresh id p) id
  · refine ⟨by simp [L,makeLayer]; omega,by simp [L,makeLayer,num],fun j ↦ ?_⟩
    let i : Fin 3 := ⟨j.val,by simpa [L,makeLayer] using j.isLt⟩
    rw [List.getElem_map]
    change (J.fresh.keys p).get (x,j.val) = ((List.ofFn (makeLayer T k b p).key)[j.val]:ℚ)
    rw [List.getElem_ofFn]; exact Fresh.keys_spec h.fresh b p i
  · simpa [L,makeLayer,Link.encode] using room

private theorem core_edges_le {b : Bag} {K : Core b} (h : K.models) : K.edges ≤ b.edges := by
  let f (j : Fin K.edges) := (h.2.2.2.2.1 j).choose
  have hi : Function.Injective f := by
    intro i j eq
    have a : K.cls (f i) = some i := (h.2.2.2.2.1 i).choose_spec
    have d : K.cls (f j) = some j := (h.2.2.2.2.1 j).choose_spec
    rw [eq,d] at a; exact Option.some.inj a.symm
  simpa using Fintype.card_le_of_injective _ hi

private theorem core_vertices_le {b : Bag} {K : Core b} (h : K.models) : K.verts ≤ 2*b.edges+1 := by
  have hc : K.graph.Connected := by
    intro u v
    simpa [surviving] using h.2.2.2.1 ∅ (by simp) u (by simp) v (by simp)
  have := connected_vertex_bound hc; have := core_edges_le h; omega

private theorem arm_evaluated {X n J x k T b K} (h : @SplitData.Input X n J x k T b K)
    {A} (ha : ∀ i : Fin K.verts, J.ports.boundary.get (x,i.val) ↔ i ∈ A)
    (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) (p : Part) (hp : p ≠ .middle)
    (h₁ : 2 ≤ (retained A p).ncard) (h₂ : (retained A p)ᶜ.Nonempty)
    (space : let C := makeCap (n := k) hk (routeCut hl hb hk cuts A s) (cutOrder s) s p hp h₁ h₂
      C.bag.encode.length < n) :
    let C := makeCap (n := k) hk (routeCut hl hb hk cuts A s) (cutOrder s) s p hp h₁ h₂
    Raw.shows ((J.arm p).get x).1 C.bag.encode ∧ Stored ((J.arm p).get x).2.1 C.core := by
  let F := routeCut hl hb hk cuts A s
  let C := makeCap (n := k) hk F (cutOrder s) s p hp h₁ h₂
  let xs := armSlots k F (cutOrder s) p
  have numOcc : C.bag.edges = xs.length := by simpa only [Fintype.card_fin] using Fintype.card_congr C.ordering
  have inputLen := (Playback.bag_length b).1
  have inputRoom := h.raw.2.room
  have vRoom : K.verts < n := by have := core_vertices_le hk; omega
  let side := if p = .right then neg J.ports.boundary else J.ports.boundary
  have sideOK (u : Fin K.verts) : side.get (x,u.val) ↔ u ∈ retained A p := by cases p <;> simp [side,retained,neg,ha]
  have g := cap_spec h.core.graph side (retained A p) vRoom sideOK
  have counts := (Playback.bag_length C.bag).1
  change C.bag.encode.length < n at space
  have cographic : C.bag.encode.length = 4 + 4*C.bag.edges := by
    obtain ⟨w,H,he,_⟩ := C.display; simp [record_eq,he,payload,IntegerTape.idArray]; omega
  have vBound := core_vertices_le C.models
  rw [C.vertices_eq] at vBound
  have enough : Nat.card (CapVertices (retained A p))+xs.length < n := by omega
  have entries := armEntries_spec h.ports ha hl hb hk cuts s h.old p _ (Fresh.keys_spec h.fresh b p)
    (show xs.length < n by omega)
  have id : (rawId ⊚ J.bag).get x = (b.id:ℚ) := (Raw.bag h.raw).id
  have cutSize : (cut K.graph (retained A p)).ncard = 3 := by cases p <;> simp [retained,cut_compl,s]
  obtain ⟨hv,hs,hc⟩ := cap_geometry hk.2.1 hk.2.2.1 hk.2.2.2.1 cutSize h₁ h₂
  have full : HasClasses xs := by
    cases p with
    | left => exact F.route.has_left (slotsOf_all hk) (cutOrder s) _
    | right => exact F.route.has_right (slotsOf_all hk) (cutOrder s) _
    | middle => contradiction
  have checked := realized_spec g hv hs hc xs full _ (Fresh.name_spec h.fresh id p) _ entries enough space
  have occ : C.bag.edges ≤ n := by omega
  exact ⟨Record.pack_spec checked.1,store_core checked.2 (by omega) occ⟩

private noncomputable def matchLabel {X} (bag : Map X Raw) : Test ((X ×ₚ rational) ×ₚ natural) :=
  within (rawEdges ⊚ bag ⊚ fst) (eq (snd ⊚ fst) (rawLabel ⊚ pair (bag ⊚ fst ⊚ fst) snd))

private noncomputable def lookupSlot {X} (bag : Map X Raw) (part : NatVal (X ×ₚ natural)) : NatVal (X ×ₚ rational) :=
  let test := matchLabel bag
  cond (any test) (part ⊚ pair fst (first test)) (num 1)

private theorem lookupSlot_spec {X n} (x : X.carrier n) (bag : Map X Raw) {b : Bag} (raw : Raw.shows (bag.get x) b.encode)
    (part : NatVal (X ×ₚ natural)) (target : ℕ → ℕ) (val : ∀ i : Fin b.edges, part.get (x,i.val) = target (b.label i))
    (outside : ∀ a ∉ b.labels, target a = 1) (a : ℕ) :
    (lookupSlot bag part).get (x,(a:ℚ)) = target a := by
  let xp : (X ×ₚ rational).carrier n := (x,(a:ℚ))
  let test := matchLabel bag
  let routed := part ⊚ pair fst (first test)
  have cells := Raw.bag raw
  have ok (j : Fin n) : test.get (xp,j.val) ↔ ∃ i : Fin b.edges, j.val = i.val ∧ b.label i = a := by
    change (j.val < rawEdges.get (bag.get x) ∧ (a:ℚ) = rawLabel.get (bag.get x,j.val)) ↔ _
    rw [show rawEdges.get (bag.get x) = b.edges from cells.edge]
    constructor
    · rintro ⟨hi,eq⟩
      let i : Fin b.edges := ⟨j.val,hi⟩
      exact ⟨i,rfl,Nat.cast_inj.mp ((cells.label_spec i).symm.trans eq.symm)⟩
    · rintro ⟨i,e,eq⟩; exact ⟨e ▸ i.isLt,e ▸ eq ▸ (cells.label_spec i).symm⟩
  by_cases has : (any test).get xp
  · obtain ⟨j,ej,hit⟩ := selected_spec test xp has
    obtain ⟨i,ei,eq⟩ := (ok j).mp hit
    have select : (lookupSlot bag part).get xp = part.get (x,(first test).get xp) :=
      natMux.yes (any test) routed (num 1) xp has
    exact select.trans ((congrArg (fun t : ℕ ↦ part.get (n := n) (x,t)) (ej.trans ei)).trans ((val i).trans (congrArg target eq)))
  · have no : a ∉ b.labels := by
      rintro ⟨i,ei⟩
      have bd := raw.2.room; have := (Playback.bag_length b).1
      exact has ⟨pad (by omega : b.edges ≤ n) i,(ok _).mpr ⟨i,rfl,ei⟩⟩
    exact (natMux.no (any test) routed (num 1) xp has).trans (outside a no).symm

private noncomputable def SplitData.owner {X} (J : SplitData X) : NatVal (X ×ₚ rational) :=
  lookupSlot J.bag (J.ports.slotPart J.ports.boundary)

private theorem SplitData.Input.owner {X n J x k T b K} (h : @SplitData.Input X n J x k T b K)
    {A} (ha : ∀ i : Fin K.verts, J.ports.boundary.get (x,i.val) ↔ i ∈ A)
    (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) (a : ℕ) :
    J.owner.get (x,(a:ℚ)) = partNumber ((routeCut hl hb hk cuts A s).keyPart a) := by
  let F := routeCut hl hb hk cuts A s
  apply lookupSlot_spec x J.bag h.raw (J.ports.slotPart J.ports.boundary) (fun z ↦ partNumber (F.keyPart z)) _ _ a
  · intro i
    have eq := F.keyPart_slot (hl.1 b hb).1 ⟨b.label i,K.cls i,K.neg i⟩ (slotsOf_mem.mpr ⟨i,rfl⟩)
    exact (h.ports.slotPart ha hl hb hk cuts s i).trans (congrArg partNumber eq.symm)
  · intro z no; have mid : F.keyPart z = .middle := dif_neg no
    exact congrArg partNumber mid

private noncomputable def SplitData.dest {X} (J : SplitData X) : Rat (X ×ₚ Raw) :=
  let i := J.owner ⊚ pair fst (readConst rawRead 4 ⊚ snd)
  let p := cond (same (rawArity ⊚ snd) (num 0)) (num 1) i
  choose (same p (num 1)) (J.name .middle ⊚ fst)
    (choose (same p (num 0)) (J.name .left ⊚ fst) (J.name .right ⊚ fst))

set_option maxHeartbeats 2000000 in
private theorem SplitData.Input.dest {X n J x k T b K} (h : @SplitData.Input X n J x k T b K)
    {A} (ha : ∀ i : Fin K.verts, J.ports.boundary.get (x,i.val) ↔ i ∈ A)
    (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) {l : Link} {w : Raw.carrier n} (hw : Raw.shows w l.encode) :
    J.dest.get (x,w) = (newBagId T b ((routeCut hl hb hk cuts A s).attachPart l):ℚ) := by
  let F := routeCut hl hb hk cuts A s
  let read := (readConst rawRead 4).get w
  have key : (if rawArity.get w = 0 then 1 else J.owner.get (x,read)) = partNumber (F.attachPart l) := by
    rw [Raw.arity hw]
    cases eq : l.keys with
    | nil => simp [Rerouting.attachPart,eq,partNumber]
    | cons z zs =>
      have i : 0 < l.keys.length := by simp [eq]
      have firstKey : read = (z:ℚ) := by
        have at_ := (Raw.link hw).keys ⟨0,i⟩
        simpa [read,readConst,Map.comp,pair,Map.id,num,eq] using at_
      simpa [Rerouting.attachPart,eq,firstKey] using h.owner ha hl hb hk cuts s z
  have named p : (J.name p).get x = (newBagId T b p:ℚ) := Fresh.name_spec h.fresh (Raw.bag h.raw).id p
  let part : NatVal (X ×ₚ Raw) := cond (same (rawArity ⊚ snd) (num 0)) (num 1)
    (J.owner ⊚ pair fst (readConst rawRead 4 ⊚ snd))
  have value : part.get (x,w) = partNumber (F.attachPart l) := by
    by_cases e : rawArity.get w = 0 <;> simpa [part,cond,same,num,Map.comp,snd,fst,pair,read,e] using key
  change (choose (same part (num 1)) (J.name .middle ⊚ fst)
    (choose (same part (num 0)) (J.name .left ⊚ fst) (J.name .right ⊚ fst))).get (x,w) = (newBagId T b (F.attachPart l):ℚ)
  simp only [choose,same,num,value,Map.comp,fst]
  cases F.attachPart l <;> simp [partNumber,named]

private noncomputable def moved {X} (old dest : Rat X) (L : Map X Raw) : Map X Raw :=
  let endpoint (i : ℕ) := readConst rawRead i ⊚ L
  let move (i : ℕ) := choose (eq (endpoint i) old) dest (endpoint i)
  (linkWords (endpoint 0) (move 1) (move 2) ⟨rawArity ⊚ L,rawKey ⊚ pair (L ⊚ fst) snd⟩).pack

private theorem moved_spec {X n} (x : X.carrier n) (old dest : Rat X) (L : Map X Raw) {a d : ℕ} {l : Link}
    (ho : old.get x = (a:ℚ)) (hd : dest.get x = (d:ℚ)) (hr : Raw.shows (L.get x) l.encode) :
    Raw.shows ((moved old dest L).get x) (moveLink a d l).encode := by
  have cells := Raw.link hr
  have move (r : Rat X) (z : ℕ) (hz : r.get x = (z:ℚ)) :
      (choose (eq r old) dest r).get x = (moveEnd a d z:ℚ) := by
    simp [choose,Calc.eq,moveEnd,hz,ho,hd]
  apply Record.pack_spec
  apply linkWords_spec x (readConst rawRead 0 ⊚ L) _ _ _ (moveLink a d l) cells.id
    (move (readConst rawRead 1 ⊚ L) _ cells.left) (move (readConst rawRead 2 ⊚ L) _ cells.right)
  · have bd := hr.2.room; simp [Link.encode] at bd
    refine ⟨by simp [moveLink]; omega,by simpa only [moveLink,List.length_map,Map.comp] using Raw.arity hr,fun j ↦ ?_⟩
    let i : Fin l.keys.length := ⟨j.val,by simpa [moveLink] using j.isLt⟩
    rw [List.getElem_map]; exact cells.keys i
  · simpa [moveLink,Link.encode] using hr.2.room

private noncomputable def SplitData.shifted {X} (J : SplitData X) : Vec X Raw :=
  J.links.map ((moved (rawId ⊚ J.bag ⊚ fst) J.dest snd) ⊚ pair (fst ⊚ fst) snd)

set_option maxHeartbeats 2000000 in
private theorem SplitData.Input.shifted {X n J x k T b K} (h : @SplitData.Input X n J x k T b K)
    {A} (ha : ∀ i : Fin K.verts, J.ports.boundary.get (x,i.val) ↔ i ∈ A)
    (hl : T.labelling k) (hb : b ∈ T.bags) (hk : K.models) (cuts : CutInterfaces (T := T) K)
    (s : (cut K.graph A).ncard = 3) :
    J.shifted.Shows x (fun w l ↦ Raw.shows w (Link.encode l))
      (T.links.map (fun l ↦ moveLink b.id (newBagId T b ((routeCut hl hb hk cuts A s).attachPart l)) l)) := by
  apply Vec.map_shows h.links
  intro i
  let w := J.links.item.get (x,i.val)
  exact moved_spec (X := X ×ₚ Raw) (x,w) _ _ snd (Raw.bag h.raw).id
    (h.dest ha hl hb hk cuts s (h.links.at_ i)) (h.links.at_ i)

private theorem ItemState.copy {n O T U b} {w : BagItem.carrier n} (h : ItemState O T w b)
    (H : Copies T U b) (rev : Copies U T b) (ht : U.topology) : ItemState O U w b := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨flag,fix⟩ | ⟨flag,F,save⟩ | ⟨flag,final⟩ | ⟨flag,middle⟩
  · exact .inl ⟨flag,fix.copy H⟩
  · obtain ⟨B,eq⟩ := F.frame.copy_exact H ht
    have tri (l : TriAt T b) : ∃ t : TriAt U b, t.val.id = l.val.id := by
      obtain ⟨t,id,_⟩ := rev.tri l; exact ⟨t,id.symm⟩
    obtain ⟨co,l,hl,hi,ha⟩ := F.marked
    obtain ⟨t,_⟩ := tri ⟨l,hl,hi,ha⟩
    let active : ActiveBag O U b := ⟨B,⟨co,t.val,t.property⟩,fun small ↦ by
      obtain ⟨r,no⟩ := F.small small; obtain ⟨j,ej⟩ := tri r
      exact ⟨j,fun old ↦ no (show r.val.id ∈ O.links.map Link.id from ej ▸ old)⟩⟩
    exact .inr (.inl ⟨flag,active,show Stored w.2.1 B.core from eq ▸ save⟩)
  · exact .inr (.inr (.inl ⟨flag,final.copy H rev⟩))
  · exact .inr (.inr (.inr ⟨flag,middle.copy H⟩))

private theorem Site.reverse_copies {k O T b} (S : Site k O T b) {c} (hc : c ∈ T.bags) (ne : c ≠ b) :
    Copies S.tree T c := fun l hl hi ↦ ⟨S.shift l,(S.links _).mpr (.inr ⟨l,hl,rfl⟩),
      (S.kept_end hc ne hl).mpr hi,rfl,rfl⟩

private theorem Vec.Shows.weaken {X Y n v x α R ys} (h : @Vec.Shows X Y n v x α R ys)
    {Q : Y.carrier n → α → Prop} (step : ∀ w a, a ∈ ys → R w a → Q w a) : v.Shows x Q ys :=
  ⟨h.room,h.length,fun i ↦ step _ _ (List.getElem_mem ..) (h.at_ i)⟩

private noncomputable def eraseId {X Y} (v : Vec X Y) (read : Map Y rational) (id : Rat X) : Vec X Y :=
  v.select (neg (eq (read ⊚ v.item) (id ⊚ fst)))

private theorem eraseId_spec {X Y n v x α R ys} (h : @Vec.Shows X Y n v x α R ys)
    (read : Map Y rational) (id : Rat X) (f : α → ℕ) (a : α) (ha : a ∈ ys)
    (hn : (ys.map f).Nodup) (name : id.get x = (f a:ℚ))
    (names : ∀ i : Fin ys.length, read.get (v.item.get (x,i.val)) = (f ys[i.val]:ℚ)) (room : 1 < n) :
    open scoped Classical in (eraseId v read id).Shows x R (ys.erase a) := by
  classical
  rw [(List.Nodup.of_map f hn).erase_eq_filter]
  apply h.select _ _ _ room
  intro i
  change (¬ read.get (v.item.get (x,i.val)) = id.get x) ↔ _
  rw [name,names,Nat.cast_inj]
  simp only [bne_iff_ne]
  exact not_congr ⟨List.inj_on_of_nodup_map hn (List.getElem_mem ..) ha,congrArg f⟩

private noncomputable def twoSides {X Y} (m : Mux Y) (p : Test X) (left right : Map X Y) : Vec X Y :=
  let r := Vec.single right
  Vec.branch m p ((Vec.single left).append m r) r

private theorem twoSides_spec {X Y n α} (x : X.carrier n) (R : Y.carrier n → α → Prop) (m : Mux Y)
    (test : Test X) (left right : Map X Y) (t : Bool) (f : Part → α) (ht : test.get x ↔ t = true)
    (at_ : ∀ p ∈ sideList t, R ((if p = .left then left else right).get x) (f p)) (room : 2 < n) :
    (twoSides m test left right).Shows x R ((sideList t).map f) := by
  cases t with
  | false =>
    apply Vec.branch_no _ _ _ _ _ _ (mt ht.mp Bool.false_ne_true)
    apply Vec.single_shows _ (by omega)
    simpa using at_ .right (by simp [sideList])
  | true =>
    apply Vec.branch_yes _ _ _ _ _ _ (ht.mpr rfl)
    apply Vec.Shows.append (xs := [f .left]) (ys := [f .right])
    · apply Vec.single_shows _ (by omega); simpa using at_ .left (by simp [sideList])
    · apply Vec.single_shows _ (by omega); simpa using at_ .right (by simp [sideList])
    · simpa

private theorem member_block_length {α β} (f : α → List β) {xs : List α} {a} (h : a ∈ xs) :
    (f a).length ≤ (xs.flatMap f).length := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  simp [List.flatMap_append]; omega

private theorem bag_fits {k n T b} (h : b ∈ SumTree.bags T) (space : (T.encode k).length < n) :
    b.encode.length < n := by
  have := member_block_length Bag.encode h
  simp only [SumTree.encode,List.length_append,List.length_cons,List.length_nil] at space; omega

private theorem active_cap {n O T b} (S : Site n O T b) (hold : ∀ id ∈ O.links.map Link.id, id ∈ T.links.map Link.id)
    {p} (hp : p ∈ sideList S.two) : ∃ A : ActiveBag O S.tree (S.caps p hp).bag, A.frame.core = (S.caps p hp).core := by
  obtain ⟨F,ef⟩ := S.cap_frame_exact hp
  let l := (makeLayer T n b p).link
  have hl : l ∈ S.tree.links := (S.links l).mpr (.inl ⟨p,hp,rfl⟩)
  have hi : l.incident (S.caps p hp).bag.id := Or.inl (S.caps p hp).id_eq
  have ha : l.keys.length = 3 := (makeLayer T n b p).arity
  exact ⟨⟨F,⟨F.models.1,l,hl,hi,ha⟩,fun _ ↦ ⟨⟨l,hl,hi,ha⟩,S.no_old hold hp⟩⟩,ef⟩

private theorem CutPlan.side_bounds {O T b} {K : Core b} (P : CutPlan O T K) (hk : K.models) {p}
    (hp : p ∈ sideList P.two) : 2 ≤ (retained P.shore p).ncard ∧ (retained P.shore p)ᶜ.Nonempty := by
  rcases P.mode with ⟨tr,hs,hc⟩ | ⟨fa,u,one,_⟩
  · rw [tr] at hp
    rcases (by simpa [sideList] using hp : p = .left ∨ p = .right) with rfl | rfl
    · exact ⟨hs,(ncard_pos P.shoreᶜ.toFinite).mp (by omega)⟩
    · exact ⟨hc,by simpa [retained] using (ncard_pos P.shore.toFinite).mp (show 0 < P.shore.ncard by omega)⟩
  · rw [fa] at hp
    obtain rfl : p = .right := by simpa [sideList] using hp
    have count : 1+({u}ᶜ : Set (Fin K.verts)).ncard = K.verts := by simpa using ncard_add_ncard_compl ({u} : Set _)
    have := hk.2.1
    simp only [retained,one,compl_compl,Set.singleton_nonempty,and_true]; omega

private noncomputable def SplitData.pieces {X} (J : SplitData X) : Vec X BagItem :=
  (Vec.single J.middle).append itemMux (twoSides itemMux J.ports.two (J.arm .left) (J.arm .right))
private noncomputable def SplitData.layers {X} (J : SplitData X) : Vec X Raw :=
  twoSides rawMux J.ports.two (J.layer .left) (J.layer .right)

private theorem SplitData.Input.pieces {X n J x k O T b} {B : Frame O T b}
    (h : @SplitData.Input X n J x k T b B.core) (P : CutPlan O T B.core) (hb : b ∈ T.bags) (C : Common k O T)
    (two : J.ports.two.get x ↔ P.two = true)
    (ha : ∀ i : Fin B.core.verts, J.ports.boundary.get (x,i.val) ↔ i ∈ P.shore)
    (space : let S := P.site B hb C.topology C.labelling C.arity; (S.tree.encode k).length < n) :
    let S := P.site B hb C.topology C.labelling C.arity
    J.pieces.Shows x (ItemState O S.tree) ((active S.two).map S.piece) := by
  let S := P.site B hb C.topology C.labelling C.arity
  have sideEq (p) (hp : p ∈ sideList P.two) : S.piece p = (S.caps p hp).bag :=
    drawAll_side S.route S.index S.caps S.labels S.member p hp
  have bd (p) (hp : p ∈ active P.two) : (S.piece p).encode.length < n := bag_fits (S.has_piece hp) space
  have big : 3 < n := by have := B.models.2.1; have := h.core.graph.vertices; omega
  have middle : ItemState O S.tree (J.middle.get x) (S.piece .middle) := by
    refine ⟨?_,.inr (.inr (.inr ⟨rfl,S.strong_middle⟩))⟩
    have mid := bd .middle List.mem_cons_self
    rw [S.mid_eq] at mid ⊢
    let ss := bundleRec S.route.route.middle S.index (sideLayers T k b S.two)
    have edges : (rawMid k S.two S.route S.index).edges = ss.length := rfl
    have bound := (Playback.bag_length (rawMid k S.two S.route S.index)).1
    have entries := bundleEntries_spec h.ports ha C.labelling hb B.models B.cuts P.size h.old J.ports.two P.two two
      J.fresh.keys (Fresh.keys_spec h.fresh b) (show ss.length < n by omega)
    exact Record.pack_spec (bundleWords_spec x (rawId ⊚ J.bag) b.id (Raw.bag h.raw).id _ ss entries big mid)
  have arms (p) (hp : p ∈ sideList P.two) : ItemState O S.tree ((J.arm p).get x) (S.piece p) := by
    obtain ⟨low,other⟩ := P.side_bounds B.models hp
    have eq := sideEq p hp
    have fit := bd p (List.mem_cons_of_mem _ hp)
    rw [eq] at fit ⊢
    have cs := arm_evaluated h ha C.labelling hb B.models B.cuts P.size p (side_ne_mid hp) low other fit
    obtain ⟨F,ef⟩ := active_cap S C.oldIds hp
    refine ⟨cs.1,.inr (.inl ⟨rfl,F,?_⟩)⟩
    rw [ef]; exact cs.2
  have sides := twoSides_spec x (ItemState O S.tree) itemMux J.ports.two (J.arm .left) (J.arm .right)
    P.two S.piece two (fun p hp ↦ by
      cases p with
      | left => simpa using arms .left hp
      | right => simpa using arms .right hp
      | middle => exact (side_ne_mid hp rfl).elim) (by omega)
  apply Vec.Shows.append (xs := [S.piece .middle]) (ys := (sideList P.two).map S.piece) itemMux
    (Vec.single_shows _ (by omega) middle) sides
  cases h₂ : P.two <;> simp [sideList] <;> omega

private theorem SplitData.Input.layers {X n J x k T b K} (h : @SplitData.Input X n J x k T b K)
    (t : Bool) (two : J.ports.two.get x ↔ t = true) (room : 7 < n) :
    J.layers.Shows x (fun w l ↦ Raw.shows w (Link.encode l)) (addedLayers T k b t) := by
  have res := twoSides_spec x (fun w l ↦ Raw.shows w (Link.encode l)) rawMux J.ports.two
    (J.layer .left) (J.layer .right) t (fun p ↦ (makeLayer T k b p).link) two (fun p hp ↦ by
      cases p with
      | left => simpa using h.layer .left room
      | right => simpa using h.layer .right room
      | middle => exact (side_ne_mid hp rfl).elim) (by omega)
  simpa only [SplitData.layers,addedLayers,sideLayers,List.map_map,Function.comp_def] using res

private noncomputable def splitScene {X} (S : Scene X) (J : SplitData X) : Scene X :=
  let remain := eraseId S.bags (rawId ⊚ fst) (rawId ⊚ J.bag)
  ⟨S.phys,J.pieces.append itemMux remain,J.layers.append rawMux J.shifted⟩

private theorem splitScene_spec {X n S x k O T} (scene : @Scene.Shows X n S x k O T)
    {b} {B : Frame O T b} {J : SplitData X} (h : J.Input x k T B.core) (P : CutPlan O T B.core)
    (hb : b ∈ T.bags) (C : Common k O T) (two : J.ports.two.get x ↔ P.two = true)
    (ha : ∀ i : Fin B.core.verts, J.ports.boundary.get (x,i.val) ↔ i ∈ P.shore)
    (space : let F := P.site B hb C.topology C.labelling C.arity; (F.tree.encode k).length < n) :
    let F := P.site B hb C.topology C.labelling C.arity
    (splitScene S J).Shows x k O F.tree := by
  classical
  let F := P.site B hb C.topology C.labelling C.arity
  have big := Playback.input_room k F.tree
  have bags : ((active P.two).map F.piece).length+(T.bags.erase b).length = F.tree.bags.length := List.length_append.symm
  have links : (addedLayers T k b P.two).length+(T.links.map F.shift).length = F.tree.links.length := List.length_append.symm
  have old := eraseId_spec scene.bags (rawId ⊚ fst) (rawId ⊚ J.bag) Bag.id b hb C.topology.2.1 (Raw.bag h.raw).id
    (fun i ↦ (Raw.bag (scene.bags.at_ i).1).id) (by have := B.models.2.1; have := h.core.graph.vertices; omega)
  have keep := old.weaken (Q := ItemState O F.tree) (fun w a mem ha ↦ by
    have hm := List.mem_of_mem_erase mem
    have ne : a ≠ b := by rintro rfl; exact ((List.Nodup.of_map Bag.id C.topology.2.1).not_mem_erase) mem
    exact ha.copy (F.kept_copies hm ne) (Site.reverse_copies F hm ne) F.ht)
  have room : 7 < n := by
    have := h.raw.2.room; have := (Playback.bag_length b).1; have := B.models.2.1; have := core_vertices_le B.models; omega
  have pieces := h.pieces P hb C two ha space
  have layers := h.layers P.two two room
  have amend := h.shifted ha C.labelling hb B.models B.cuts P.size
  change (F.tree.encode k).length < n at space
  have bRoom : ((active P.two).map F.piece).length+(T.bags.erase b).length < n := by omega
  have lRoom : (addedLayers T k b P.two).length+(T.links.map F.shift).length < n := by omega
  exact ⟨scene.phys,pieces.append itemMux keep bRoom,layers.append rawMux amend lRoom⟩

private def Requests.isHead {m G c} (Q : @Requests v e m G c) (i : Fin m) :=
  ∃ j k, Q.headPick j = some k ∧ k.val = i
private def Requests.isTail {m G c} (Q : @Requests v e m G c) (i : Fin m) :=
  ∃ j k, Q.tailPick j = some k ∧ k.val = i
open scoped Classical in
private noncomputable def Requests.orient {m G c} (Q : @Requests v e m G c) (base : Fin m → Bool) (i : Fin m) :=
  if Requests.isHead Q i then true else if Requests.isTail Q i then false else base i

private noncomputable def Requests.base {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (hc : ∀ j, ∃ i, c i = some j) (hs : SimpleGraphDisplay G)
    (u₀ : Fin v) (baseFlip : Fin m → Bool) :=
  (selectedExpansion c hc Q.tailPick Q.headPick (Q.ends_disjoint hs.1) u₀ (Requests.orient Q baseFlip)).val

private theorem Requests.hasAnchor {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (hc : ∀ j, ∃ i, c i = some j) (hs : SimpleGraphDisplay G)
    (u₀ : Fin v) (j₀ : Fin e) (baseFlip : Fin m → Bool) :
    ∃ anchor : PathVertex v (Requests.base Q hc hs u₀ baseFlip).extra, ∀ u : Q.centers, anchor ≠ .inl u.val := by
  classical
  let H := Requests.isHead Q
  let T := Requests.isTail Q
  let flip := Requests.orient Q baseFlip
  let sel := selectedExpansion c hc Q.tailPick Q.headPick (Q.ends_disjoint hs.1) u₀ flip
  let F := sel.val
  obtain ⟨hcF,hf,ht,hh⟩ := sel.property
  have havoid : ∃ anchor : PathVertex v F.extra, ∀ u : Q.centers, anchor ≠ .inl u.val := by
    by_cases h : ∃ w, w ∉ Q.centers
    · obtain ⟨w,hw⟩ := h
      exact ⟨.inl w,fun u he ↦ hw (Sum.inl.inj he ▸ u.property)⟩
    · have hall (w) : w ∈ Q.centers := by_contra fun hn ↦ h ⟨w,hn⟩
      let i := Q.pick ⟨G.tail j₀,hall _⟩ j₀ (Or.inl rfl)
      let k := Q.pick ⟨G.head j₀,hall _⟩ j₀ (Or.inr rfl)
      have hi : Q.tailPick j₀ = some i := by simp [GroupOptimization.StarRefinement.Requests.tailPick,hall,i]
      have hk : Q.headPick j₀ = some k := by simp [GroupOptimization.StarRefinement.Requests.headPick,hall,k]
      have hn : 0 < F.extra j₀ := by
        by_contra! hzero
        have he : (0 : Fin (F.extra j₀ + 1)) = Fin.last _ := Fin.ext (by simp; omega)
        exact Q.head_ne_tail hs.1 hi hk (((ht j₀ i hi).symm.trans (congrArg (F.occ j₀) he)).trans (hh j₀ k hk))
      exact ⟨.inr ⟨j₀,⟨0,hn⟩⟩,fun _ ↦ by simp⟩
  exact havoid

private theorem Requests.atAnchor {m : ℕ} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (Q : Requests G c) (hc : ∀ j, ∃ i, c i = some j) (hs : SimpleGraphDisplay G)
    (u₀ : Fin v) (baseFlip : Fin m → Bool)
    (hdeg : ∀ u : Q.centers, (cut G {u.val}).ncard = 3)
    (anchor : PathVertex v (Requests.base Q hc hs u₀ baseFlip).extra) (ha : ∀ u : Q.centers, anchor ≠ .inl u.val) :
    let E := { Requests.base Q hc hs u₀ baseFlip with anchor := anchor }
    E.cls = c ∧ (∀ i, (∀ u, i ∉ Q.slots u) → E.flip i = baseFlip i) ∧
      ∀ u : Q.centers, CoherentStar (E.graph G) (Q.slots u) := by
  classical
  let H := Requests.isHead Q
  let T := Requests.isTail Q
  let flip := Requests.orient Q baseFlip
  let sel := selectedExpansion c hc Q.tailPick Q.headPick (Q.ends_disjoint hs.1) u₀ flip
  let F := sel.val
  obtain ⟨hcF,hf,ht,hh⟩ := sel.property
  let E := {F with anchor := anchor}
  refine ⟨?_,?_,fun u ↦ E.star hs u.val (ha u) ((Q.slot_count hs.1 u).trans (hdeg u)) ?_ ?_ ?_⟩
  · exact (funext (fun i ↦ cls_reanchor F anchor i)).trans hcF
  · intro i hi
    have hH : ¬ H i := by
      rintro ⟨j,k,hk,rfl⟩
      unfold GroupOptimization.StarRefinement.Requests.headPick at hk
      split at hk <;> try contradiction
      obtain rfl := Option.some.inj hk
      exact hi _ ⟨_,_,rfl⟩
    have hT : ¬ T i := by
      rintro ⟨j,k,hk,rfl⟩
      unfold GroupOptimization.StarRefinement.Requests.tailPick at hk
      split at hk <;> try contradiction
      obtain rfl := Option.some.inj hk
      exact hi _ ⟨_,_,rfl⟩
    change F.flip i = baseFlip i
    rw [hf]; exact (if_neg hH).trans (if_neg hT)
  · intro i
    constructor
    · rintro ⟨j,h,rfl⟩
      rcases h with hj | hj
      · have hp : Q.tailPick j = some (Q.pick u j (Or.inl hj)) := by
          simp [GroupOptimization.StarRefinement.Requests.tailPick, hj, u.property]
        exact Or.inl ⟨j,hj,(ht j _ hp).symm⟩
      · have hp : Q.headPick j = some (Q.pick u j (Or.inr hj)) := by
          simp [GroupOptimization.StarRefinement.Requests.headPick, hj, u.property]
        exact Or.inr ⟨j,hj,(hh j _ hp).symm⟩
    · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
      · have hp : Q.tailPick j = some (Q.pick u j (Or.inl hj)) := by
          simp [GroupOptimization.StarRefinement.Requests.tailPick, hj, u.property]
        exact ⟨j,Or.inl hj,(ht j _ hp).symm⟩
      · have hp : Q.headPick j = some (Q.pick u j (Or.inr hj)) := by
          simp [GroupOptimization.StarRefinement.Requests.headPick, hj, u.property]
        exact ⟨j,Or.inr hj,(hh j _ hp).symm⟩
  · intro j hj
    let i := Q.pick u j (Or.inl hj)
    have hp : Q.tailPick j = some i := by simp [GroupOptimization.StarRefinement.Requests.tailPick,i,hj,u.property]
    change F.flip (F.occ j 0) = false
    rw [ht j _ hp, hf]
    have hn : ¬ H i.val := by
      rintro ⟨l,k,hk,he⟩
      exact Q.head_ne_tail hs.1 hp hk he.symm
    exact (if_neg hn).trans (if_pos (show T i.val from ⟨j,i,hp,rfl⟩))
  · intro j hj
    let i := Q.pick u j (Or.inr hj)
    have hp : Q.headPick j = some i := by simp [GroupOptimization.StarRefinement.Requests.headPick,i,hj,u.property]
    change F.flip (F.occ j (Fin.last _)) = true
    rw [hh j _ hp, hf]
    exact if_pos (show H i.val from ⟨j,i,hp,rfl⟩)

private theorem singleton_requests {m : ℕ} {I : Type} {G : Graph v e} {c : Fin m → Option (Fin e)}
    (hs : SimpleGraphDisplay G)
    (center : I → Fin v) (hi : Function.Injective center) (S : I → Set (Fin m))
    (hS : ∀ l, (S l).ncard = 3) (hd : ∀ l k, l ≠ k → Disjoint (S l) (S k))
    (hc : ∀ l, projectedSlots c (S l) = cut G {center l})
    (hcut : ∀ l, (cut G {center l}).ncard = 3) :
    ∃ Q : Requests G c, (∀ w, w ∈ Q.centers ↔ ∃ l, center l = w) ∧
      (∀ u : Q.centers, (cut G {u.val}).ncard = 3) ∧
      ∀ l, ∃ u : Q.centers, u.val = center l ∧ Q.slots u = S l := by
  classical
  choose f hf using fun l ↦ projection_bijection (c := c) (S := S l) (by rw [hc,hcut,hS])
  let index (u : range center) : I := u.property.choose
  have atIndex (u : range center) : center (index u) = u.val := u.property.choose_spec
  let pick (u : range center) (j : Fin e) (h : G.tail j = u.val ∨ G.head j = u.val) : Fiber c (some j) :=
    let i : projectedSlots c (S (index u)) := ⟨j,by rw [hc,atIndex,singleton_crosses hs.1]; exact h⟩
    ⟨(f (index u) i).val,hf _ i⟩
  have hmem (u : range center) (j) (h) : (pick u j h).val ∈ S (index u) := (f _ _).property
  let Q : Requests G c := ⟨range center,pick,fun u w hn j h₁ h₂ he ↦
    Set.disjoint_left.mp (hd (index u) (index w) (fun he ↦ hn (Subtype.ext
      (((atIndex u).symm.trans (congrArg center he)).trans (atIndex w)))))
      (hmem u j h₁) ((congrArg Subtype.val he).symm ▸ hmem w j h₂)⟩
  have hslots (u : Q.centers) : Q.slots u = S (index u) := by
    ext i
    constructor
    · rintro ⟨j,h,rfl⟩
      exact hmem u j h
    · intro hi
      obtain ⟨⟨j,hj⟩,he⟩ := (f (index u)).surjective ⟨i,hi⟩
      rw [hc,atIndex,singleton_crosses hs.1] at hj
      exact ⟨j,hj,congrArg Subtype.val he⟩
  refine ⟨Q,fun _ ↦ Iff.rfl,fun u ↦ atIndex u ▸ hcut (index u),fun l ↦ ?_⟩
  let u : Q.centers := ⟨center l,l,rfl⟩
  exact ⟨u,rfl,(hslots u).trans (congrArg S (hi (atIndex u)))⟩

private theorem singleton_center {b} {K : Core b} (h : K.models) {u w : Fin K.verts}
    (eq : cut K.graph {u} = cut K.graph {w}) : u = w := by
  have conn : K.graph.Connected := fun i j ↦ by simpa [surviving] using h.2.2.2.1 ∅ (by simp) i (by simp) j (by simp)
  rcases equal_cut_shores conn eq with same | flip
  · simpa using same
  · have one := ncard_add_ncard_compl ({w} : Set (Fin K.verts))
    rw [← flip] at one
    simp only [ncard_singleton,Nat.card_fin] at one
    have := h.2.1; omega

private structure Family {b : Bag} (K : Core b) (T : SumTree) where
  center : TriAt T b → Fin K.verts
  different : Function.Injective center
  projects : ∀ l, K.projection l.val.labels = cut K.graph {center l}
  req : Requests K.graph K.cls
  centers : ∀ w, w ∈ req.centers ↔ ∃ l, center l = w
  degree : ∀ u : req.centers, (cut K.graph {u.val}).ncard = 3
  slots : ∀ l, ∃ u : req.centers, u.val = center l ∧ req.slots u = b.label ⁻¹' l.val.labels

private theorem family_exists {k O T b} (B : Frame O T b) (ready : Ready (T := T) B.core)
    (lab : T.labelling k) (hb : b ∈ T.bags) : Nonempty (Family B.core T) := by
  obtain ⟨f,inj,hf⟩ := ready
  let S (l : TriAt T b) := b.label ⁻¹' l.val.labels
  have hs (l) : (S l).ncard = 3 := (label_preimage_size lab hb l.property.1 l.property.2.1).trans l.property.2.2
  have hd (l) : (cut B.core.graph {f l}).ncard = 3 := by
    obtain ⟨A,eq,num⟩ := B.cuts l; rw [← hf,eq,num]
  obtain ⟨Q,hc,hdeg,slots⟩ := singleton_requests (G := B.core.graph) (c := B.core.cls) B.models.2.2.1 f inj S hs (fun _ _ ↦ triangle_disjoint lab) hf hd
  exact ⟨⟨f,inj,hf,Q,hc,hdeg,slots⟩⟩

private noncomputable def Ports.centered {X} (D : Ports X) : Test (X ×ₚ natural) :=
  let x := fst ⊚ fst
  someBelow (D.links ⊚ fst) (both (D.triangle ⊚ pair x snd) (D.star ⊚ pair x (pair snd (snd ⊚ fst))))

private noncomputable def Ports.atVertex {X} (D : Ports X) : Test (X ×ₚ (natural ×ₚ natural)) :=
  let x := fst ⊚ fst
  let u := fst ⊚ snd ⊚ fst
  let i := snd ⊚ snd ⊚ fst
  someBelow (D.links ⊚ fst) (both (D.triangle ⊚ pair x snd)
    (both (D.star ⊚ pair x (pair snd u)) (D.member ⊚ pair x (pair snd i))))

private theorem centered_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (F : Family K T) (u : Fin K.verts) : D.centered.get (x,u.val) ↔ u ∈ F.req.centers := by
  rw [Ports.centered,someBelow_spec (X := X ×ₚ natural) (D.links ⊚ fst) _ (x,u.val) h.linkRoom h.links,F.centers]
  constructor
  · rintro ⟨l,pr,star⟩
    let t := toPort l ((h.tri l).mp pr)
    exact ⟨t,singleton_center hk ((F.projects t).symm.trans ((h.star hk l u).mp star))⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨l,eq,port⟩ := port_at t
    exact ⟨l,(h.tri l).mpr port,(h.star hk l _).mpr (eq ▸ F.projects t)⟩

private theorem atVertex_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (F : Family K T) (u : Fin K.verts) (i : Fin b.edges) : D.atVertex.get (x,u.val,i.val) ↔
    ∃ w : F.req.centers, w.val = u ∧ i ∈ F.req.slots w := by
  rw [Ports.atVertex,someBelow_spec (X := X ×ₚ (natural ×ₚ natural)) (D.links ⊚ fst) _ (x,u.val,i.val) h.linkRoom h.links]
  constructor
  · rintro ⟨l,pr,star,hm⟩
    let t := toPort l ((h.tri l).mp pr)
    obtain ⟨w,ew,slots⟩ := F.slots t
    exact ⟨w,ew.trans (singleton_center hk ((F.projects t).symm.trans ((h.star hk l u).mp star))),
      slots ▸ (h.mem l i).mp hm⟩
  · rintro ⟨w,rfl,hm⟩
    obtain ⟨t,et⟩ := (F.centers w.val).mp w.property
    obtain ⟨a,ea,slots⟩ := F.slots t
    obtain rfl : a = w := Subtype.ext (ea.trans et)
    obtain ⟨l,eq,port⟩ := port_at t
    refine ⟨l,(h.tri l).mpr port,(h.star hk l _).mpr ?_,(h.mem l i).mpr ?_⟩
    · rw [eq,← et,F.projects]
    · rw [eq]; rw [slots] at hm; exact hm

private def edgeEnd (d : Bool) (G : Graph v e) (j : Fin e) := if d then G.head j else G.tail j
private noncomputable def chooseEnd {m G c} (Q : @Requests v e m G c) (d : Bool) (j : Fin e) :=
  if d then Q.headPick j else Q.tailPick j

private theorem pick_of_class {m G c} (Q : @Requests v e m G c) (u : Q.centers) {j : Fin e}
    (end_ : G.tail j = u.val ∨ G.head j = u.val) {i : Fin m} (ci : c i = some j) :
    i ∈ Q.slots u ↔ (Q.pick u j end_).val = i := by
  constructor
  · rintro ⟨k,ek,eq⟩
    have same : k=j := Option.some.inj ((Q.pick u k ek).property.symm.trans ((congrArg c eq).trans ci))
    subst k; exact eq
  · intro h; exact ⟨j,end_,h⟩

private theorem chooseEnd_spec {m G c} (Q : @Requests v e m G c) (d : Bool) (j : Fin e) (i : Fin m) :
    (∃ z, chooseEnd Q d j = some z ∧ z.val = i) ↔
      c i = some j ∧ ∃ w : Q.centers, w.val = edgeEnd d G j ∧ i ∈ Q.slots w := by
  classical
  let u := edgeEnd d G j
  have end_ : G.tail j = u ∨ G.head j = u := by cases d <;> simp [u,edgeEnd]
  by_cases hit : u ∈ Q.centers
  · let w : Q.centers := ⟨u,hit⟩
    let z := Q.pick w j end_
    have pick : chooseEnd Q d j = some z := by
      cases d
      · exact dif_pos (show G.tail j ∈ Q.centers from hit)
      · exact dif_pos (show G.head j ∈ Q.centers from hit)
    constructor
    · rintro ⟨a,ea,rfl⟩
      obtain rfl := Option.some.inj (ea.symm.trans pick)
      exact ⟨z.property,w,rfl,⟨j,end_,rfl⟩⟩
    · rintro ⟨ci,a,ea,mem⟩
      have eq : a = w := Subtype.ext ea
      exact ⟨z,pick,(pick_of_class Q w end_ ci).mp (eq ▸ mem)⟩
  · have none : chooseEnd Q d j = none := by
      cases d
      · exact dif_neg (show G.tail j ∉ Q.centers from hit)
      · exact dif_neg (show G.head j ∉ Q.centers from hit)
    refine iff_of_false (by simp [none]) ?_
    rintro ⟨_,w,eq,_⟩; apply hit; change edgeEnd d G j ∈ Q.centers; rw [← eq]; exact w.property

private def Ports.endpoint {X} (D : Ports X) (d : Bool) : NatVal (X ×ₚ natural) :=
  if d then D.graph.head else D.graph.tail

private noncomputable def Ports.endHit {X} (D : Ports X) (d : Bool) : Test (X ×ₚ natural) :=
  let j := sub D.cls (num 1)
  both (neg (same D.cls (num 0))) (D.atVertex ⊚ pair fst (pair (D.endpoint d ⊚ pair fst j) snd))

private noncomputable def Ports.request {X} (D : Ports X) (d : Bool) : NatVal (X ×ₚ natural) :=
  let pos := pair (fst ⊚ fst) snd
  first (within (D.occ ⊚ fst) (both (same (D.cls ⊚ pos) (snd ⊚ fst)) (D.endHit d ⊚ pos)))

private theorem endHit_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (F : Family K T) (d : Bool) (i : Fin b.edges) :
    (D.endHit d).get (x,i.val) ↔ ∃ j z, chooseEnd F.req d j = some z ∧ z.val = i := by
  have ep (j : Fin K.edges) : (D.endpoint d).get (x,j.val) = (edgeEnd d K.graph j).val := by
    cases d with | false => exact h.graph.source j | true => exact h.graph.target j
  cases ci : K.cls i with
  | none =>
    refine iff_of_false ?_ ?_
    · exact fun hit ↦ hit.1 ((h.cls i).trans (congrArg classValue ci))
    · rintro ⟨j,p⟩; have bad := ci.symm.trans ((chooseEnd_spec F.req d j i).mp p).1; contradiction
  | some j =>
    change (D.cls.get (x,i.val) ≠ 0 ∧ D.atVertex.get (x,(D.endpoint d).get (x,D.cls.get (x,i.val)-1),i.val)) ↔ _
    simp only [h.cls,ci,classValue,Option.map_some,Option.getD_some,Nat.add_one_ne_zero,not_false_eq_true,
      Nat.add_sub_cancel,true_and,ep,atVertex_spec h hk F]
    constructor
    · intro hit; exact ⟨j,(chooseEnd_spec F.req d j i).mpr ⟨ci,hit.2⟩⟩
    · rintro ⟨k,p⟩
      obtain ⟨code,hit⟩ := (chooseEnd_spec F.req d k i).mp p
      obtain rfl : k=j := Option.some.inj (code.symm.trans ci)
      exact ⟨by omega,hit⟩

private theorem first_missing {X n} {p : Test (X ×ₚ natural)} {x : X.carrier n} (h : ¬ (any p).get x) :
    (first p).get x = n := by
  classical
  change TapeData.Uniform.count (fun a : Fin n ↦ ¬ ∃ j : Fin n, ¬ a.val < j.val ∧ p.get (x,j.val)) = n
  have none (a : Fin n) : ¬ ∃ j : Fin n, ¬ a.val < j.val ∧ p.get (x,j.val) := fun ⟨j,_,hj⟩ ↦ h ⟨j,hj⟩
  unfold TapeData.Uniform.count
  apply Eq.trans _ (Fintype.card_fin n)
  apply (Finset.card_eq_iff_eq_univ _).mpr
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  exact none a

private theorem request_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (F : Family K T) (d : Bool) (j : Fin K.edges) : (D.request d).get (x,j.val+1) =
      optKey n (fun i : Fiber K.cls (some j) ↦ i.val.val) (chooseEnd F.req d j) := by
  let xp : (X ×ₚ natural).carrier n := (x,j.val+1)
  let pos : Map ((X ×ₚ natural) ×ₚ natural) (X ×ₚ natural) := pair (fst ⊚ fst) snd
  let test := within (D.occ ⊚ fst) (both (same (D.cls ⊚ pos) (snd ⊚ fst)) (D.endHit d ⊚ pos))
  have eq (i : Fin n) : test.get (xp,i.val) ↔ ∃ z, chooseEnd F.req d j = some z ∧ z.val.val = i.val := by
    change (i.val < D.occ.get x ∧ D.cls.get (x,i.val) = j.val+1 ∧ (D.endHit d).get (x,i.val)) ↔ _
    rw [h.occ]
    constructor
    · rintro ⟨hi,cls,hit⟩
      let a : Fin b.edges := ⟨i.val,hi⟩
      have ci : K.cls a = some j := classValue_inj ((h.cls a).symm.trans cls)
      obtain ⟨k,z,ez,ea⟩ := (endHit_spec h hk F d a).mp hit
      obtain rfl : k=j := Option.some.inj ((z.property.symm.trans (congrArg K.cls ea)).trans ci)
      exact ⟨z,ez,congrArg Fin.val ea⟩
    · rintro ⟨z,ez,ea⟩
      rw [← ea]
      exact ⟨z.val.isLt,(h.cls z.val).trans (congrArg classValue z.property),(endHit_spec h hk F d _).mpr ⟨j,z,ez,rfl⟩⟩
  change (first test).get xp = _
  cases pick : chooseEnd F.req d j with
  | none =>
    apply first_missing; rintro ⟨i,hit⟩
    obtain ⟨z,ez,_⟩ := (eq i).mp hit; rw [pick] at ez; contradiction
  | some z =>
    let i := pad h.occRoom z.val
    apply first_valid (i := i) ((eq i).mpr ⟨z,pick,rfl⟩)
    intro k hk; obtain ⟨w,ew,ek⟩ := (eq k).mp hk
    obtain rfl := Option.some.inj (ew.symm.trans pick)
    exact Nat.le_of_eq ek

private noncomputable def displayChains {X} (D : Ports X) (sign : Test (X ×ₚ natural)) : Chains X :=
  ⟨D.graph,D.occ,D.cls,D.request false,D.request true,either (D.endHit true) (both (neg (D.endHit false)) sign),num 0⟩

private theorem displayChains_spec {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (F : Family K T) (sign : Test (X ×ₚ natural)) (hs : ∀ i : Fin b.edges, sign.get (x,i.val) ↔ K.neg i = true)
    (room : K.verts+b.edges < n) : (displayChains D sign).Input x K.graph K.cls F.req.tailPick F.req.headPick
      (Requests.orient F.req K.neg) := by
  classical
  refine ⟨h.graph,room,h.occ,h.cls,request_spec h hk F false,request_spec h hk F true,fun i ↦ ?_⟩
  change ((D.endHit true).get (x,i.val) ∨ ¬ (D.endHit false).get (x,i.val) ∧ sign.get (x,i.val)) ↔ _
  rw [endHit_spec h hk F true,endHit_spec h hk F false,hs]
  change (Requests.isHead F.req i ∨ ¬ Requests.isTail F.req i ∧ K.neg i = true) ↔ _
  by_cases H : Requests.isHead F.req i <;> by_cases L : Requests.isTail F.req i <;> simp [Requests.orient,H,L]

private noncomputable def anchorTest {X} (D : Ports X) (C : Chains X) : Test (X ×ₚ natural) :=
  let inside := less snd (C.core.verts ⊚ fst)
  let occ := sub snd (C.core.verts ⊚ fst)
  both C.nodes.member (either (both inside (neg D.centered))
    (both (neg inside) (neg (same (C.cls ⊚ pair fst occ) (num 0)))))

private noncomputable def displayLayout {X} (D : Ports X) (sign : Test (X ×ₚ natural)) : Chains X :=
  let C := displayChains D sign
  { C with anchor := first (anchorTest D C) }

private theorem safe_anchor {X n D x b K T} (h : @Ports.Presents X n D x b K T) (hk : K.models)
    (F : Family K T) {C : Chains X} {E : Expansion K.verts K.edges b.edges}
    (lay : C.Layout x K.graph E) (avail : ∃ a : PathVertex K.verts E.extra, ∀ w : F.req.centers, a ≠ .inl w.val) :
    ∃ a : PathVertex K.verts E.extra, (first (anchorTest D C)).get x = E.vertexKey (.inl a) ∧
      ∀ w : F.req.centers, a ≠ .inl w.val := by
  let N := lay.nodes
  let guard := anchorTest D C
  let safe (a : PathVertex K.verts E.extra) := ∀ w : F.req.centers, a ≠ .inl w.val
  have eq (a : E.V) : guard.get (x,E.vertexKey a) ↔ ∃ w, a = .inl w ∧ safe w := by
    have mem := (N.full ⟨E.vertexKey a,N.room a⟩).mpr ⟨a,rfl⟩
    change (C.nodes.member.get (x,E.vertexKey a) ∧ (_ ∨ _)) ↔ _
    refine (and_iff_right mem).trans ?_
    cases a with
    | inl w =>
      simp only [Sum.inl.injEq,exists_eq_left']
      cases w with
      | inl u =>
        change (u.val < C.core.verts.get x ∧ ¬ D.centered.get (x,u.val) ∨
          ¬ u.val < C.core.verts.get x ∧ _) ↔ _
        simp only [lay.graph.vSize,u.isLt,true_and,not_true_eq_false,false_and,or_false,centered_spec h hk F]
        exact ⟨fun no w eq ↦ no (by rw [Sum.inl.inj eq]; exact w.property),fun no hit ↦ no ⟨u,hit⟩ rfl⟩
      | inr jk =>
        obtain ⟨j,k⟩ := jk
        let i := E.occ j k.succ
        change ((K.verts+i.val < C.core.verts.get x ∧ _) ∨
          ¬ K.verts+i.val < C.core.verts.get x ∧ C.cls.get (x,K.verts+i.val-C.core.verts.get x) ≠ 0) ↔ _
        have code : C.cls.get (x,i.val) = j.val+1 := (lay.cls i).trans (occ_cls E j k.succ ▸ rfl)
        simp [lay.graph.vSize,code,safe]
    | inr t =>
      let i := E.slot.symm (.inr t)
      change ((K.verts+i.val < C.core.verts.get x ∧ _) ∨
        ¬ K.verts+i.val < C.core.verts.get x ∧ C.cls.get (x,K.verts+i.val-C.core.verts.get x) ≠ 0) ↔ _
      have code : C.cls.get (x,i.val) = 0 := by rw [lay.cls]; simp [i,Expansion.cls,classValue]
      simp [lay.graph.vSize,code]
  obtain ⟨a,ok⟩ := avail
  have yes : (any guard).get x := ⟨⟨_,N.room (.inl a)⟩,(eq (.inl a)).mpr ⟨a,rfl,ok⟩⟩
  obtain ⟨j,selected,test⟩ := selected_spec guard x yes
  obtain ⟨w,ew⟩ := (N.full j).mp test.1
  obtain ⟨a,rfl,good⟩ := (eq w).mp (by rw [ew]; exact test)
  exact ⟨a,selected.trans ew.symm,good⟩

private noncomputable def displayWords {X} (J : SplitData X) : Record X :=
  let C := displayLayout J.ports J.core.sign
  graphWords (rawId ⊚ J.bag) (rat (num 1)) C.expand (rawLabel ⊚ pair (J.bag ⊚ fst) snd)
    (complementBit C.flip J.core.sign)

private theorem display_evaluated {X n J x k O T b} {B : Frame O T b}
    (h : @SplitData.Input X n J x k T b B.core) (ready : Ready (T := T) B.core)
    (common : Common k O T) (hb : b ∈ T.bags) :
    ∃ D : FinalDisplay (T := T) b, RecordShows (displayWords J) x (redraw b D.graph D.sign).encode := by
  obtain ⟨F⟩ := family_exists B ready common.labelling hb
  let K := B.core
  let P := J.ports
  let C := displayChains P J.core.sign
  let C' := displayLayout P J.core.sign
  have kv : 4 ≤ K.verts := B.models.2.1
  let u : Fin K.verts := ⟨0,by omega⟩
  have cls := B.models.2.2.2.2.1
  have simple := B.models.2.2.1
  have lower : 3 ≤ (cut K.graph {u}).ncard := singleton_cut_lower B.models.2.1 B.models.2.2.2.1 u
  obtain ⟨j,mem⟩ := (Set.ncard_pos (cut K.graph {u}).toFinite).mp (show 0 < _ by omega)
  have gLen : b.encode.length = 4+4*b.edges := by
    obtain ⟨_,G,he,_⟩ := B.graph; simp [Bag.encode,he,IntegerTape.idArray]; omega
  have inRoom := h.raw.2.room
  have room : K.verts+b.edges < n := by have vbound : K.verts ≤ 2*b.edges+1 := core_vertices_le B.models; omega
  let G := Requests.base F.req cls simple u K.neg
  have inp := displayChains_spec h.ports B.models F J.core.sign h.core.signs room
  have lay : C.Layout x K.graph G := inp.layout cls (F.req.ends_disjoint simple.1) u (.inl u) rfl
  obtain ⟨a,anchor,safe⟩ := safe_anchor h.ports B.models F lay (Requests.hasAnchor F.req cls simple u j K.neg)
  let E := { G with anchor := a }
  have inp' : C'.Input x K.graph K.cls F.req.tailPick F.req.headPick (Requests.orient F.req K.neg) :=
    ⟨inp.graph,inp.room,inp.edges,inp.cls,inp.tail,inp.head,inp.rev⟩
  have net : C'.expand.Presents x (E.graph K.graph) := (inp'.layout cls (F.req.ends_disjoint simple.1) u a anchor).expand
  obtain ⟨ec,flip,stars⟩ := Requests.atAnchor F.req cls simple u K.neg F.degree a safe
  have signed (i : Fin b.edges) (no : ∀ l : TriAt T b, b.label i ∉ l.val.labels) : E.flip i = K.neg i := by
    apply flip i
    intro w hit
    obtain ⟨l,el⟩ := (F.centers w.val).mp w.property
    obtain ⟨w',ew,es⟩ := F.slots l
    obtain rfl : w' = w := Subtype.ext (ew.trans el)
    rw [es] at hit; exact no l hit
  have centered (l : TriAt T b) : CoherentStar (E.graph K.graph) (b.label ⁻¹' l.val.labels) := by
    obtain ⟨w,_,ew⟩ := F.slots l; exact ew ▸ stars w
  obtain ⟨D,eq⟩ := final_display_at B F.center F.different F.projects E ec signed centered
    common.labelling hb common.arity
  refine ⟨D,?_⟩; rw [eq]
  let out := redraw b (E.graph K.graph) (fun i ↦ E.flip i ^^ K.neg i)
  have space : out.encode.length < n := by simp [out,redraw,Bag.encode,IntegerTape.idArray]; omega
  have signs (i : Fin b.edges) : (complementBit C'.flip J.core.sign).get (x,i.val) ↔ out.neg i = true := by
    change (C'.flip.get (x,i.val) ∧ ¬ J.core.sign.get (x,i.val) ∨ ¬ C'.flip.get (x,i.val) ∧ J.core.sign.get (x,i.val)) ↔ _
    rw [inp'.rev,h.core.signs]
    change (_ ∨ _) ↔ ((Requests.orient F.req K.neg i) ^^ K.neg i) = true
    cases Requests.orient F.req K.neg i <;> cases K.neg i <;> decide
  exact graphWords_spec (b := out) net (rawId ⊚ J.bag) (rat (num 1)) _ _ (Or.inr ⟨rfl,rfl⟩)
    (Raw.bag h.raw).id (Raw.bag h.raw).label_spec signs space

private noncomputable def displayScene {X} (S : Scene X) (J : SplitData X) : Scene X :=
  let item := pair (displayWords J).pack (pair emptyTable (num 2))
  let keep := S.bags.item
  let selected := eq (rawId ⊚ fst ⊚ keep) (rawId ⊚ J.bag ⊚ fst)
  ⟨S.phys,⟨S.bags.len,itemMux.branch selected (item ⊚ fst) keep⟩,S.links⟩

-- The remaining proofs compose large descriptions of tape programs.
-- Elaborate them sequentially to limit peak memory.
set_option Elab.async false

private theorem mux_substitution {X Y n α} (R : Y.carrier n → α → Prop) (mux : Mux Y)
    (test : Test X) (take keep : Map X Y) (x : X.carrier n) (a b c : α) [Decidable (a=b)]
    (recognize : test.get x ↔ a=b) (yes : R (take.get x) c) (no : R (keep.get x) a) :
    R ((mux.branch test take keep).get x) (if a=b then c else a) := by
  by_cases eq : a=b
  · rw [mux.yes test take keep x (recognize.mpr eq),if_pos eq]; exact yes
  · rw [mux.no test take keep x (mt recognize.mp eq),if_neg eq]; exact no

set_option maxHeartbeats 2000000 in
private theorem displayScene_spec {X n S x k O T} (scene : @Scene.Shows X n S x k O T)
    {b} {F : ActiveBag O T b} {J : SplitData X} (h : J.Input x k T F.frame.core)
    (hb : b ∈ T.bags) (B : Common k O T) (ready : Ready (T := T) F.frame.core) :
    ∃ D : FinalDisplay (T := T) b, let U := redrawTree T b (redraw b D.graph D.sign)
      Redisplay k T U ∧ Common k O U ∧ (displayScene S J).Shows x k O U := by
  classical
  obtain ⟨D,out⟩ := display_evaluated h ready B hb
  let c := redraw b D.graph D.sign
  let U := redrawTree T b c
  obtain ⟨step,common,final,_⟩ := normalized_display_at B hb F D
  let f (a : Bag) := if a=b then c else a
  let item := pair (displayWords J).pack (pair (emptyTable (X := X)) (num 2))
  let test := eq (rawId ⊚ fst ⊚ S.bags.item) (rawId ⊚ J.bag ⊚ fst)
  refine ⟨D,step,common,⟨scene.phys,?_,scene.links⟩⟩
  have changed : ItemState O U (item.get x) c := ⟨Record.pack_spec out,.inr (.inr (.inl ⟨rfl,final⟩))⟩
  refine ⟨by simpa [U,redrawTree,mapBags] using scene.bags.room,?_,fun j ↦ ?_⟩
  · change S.bags.len.get x = (T.bags.map f).length; simpa using scene.bags.length
  · let i : Fin T.bags.length := ⟨j.val,by simpa [U,redrawTree,mapBags] using j.isLt⟩
    have old := scene.bags.at_ i
    have sel : test.get (x,i.val) ↔ T.bags[i.val]=b := by
      change rawId.get (S.bags.item.get (x,i.val)).1 = rawId.get (J.bag.get x) ↔ _
      rw [show rawId.get (S.bags.item.get (x,i.val)).1 = (T.bags[i.val].id:ℚ) from (Raw.bag old.1).id,
        show rawId.get (J.bag.get x) = (b.id:ℚ) from (Raw.bag h.raw).id,Nat.cast_inj]
      exact ⟨List.inj_on_of_nodup_map B.topology.2.1 (List.getElem_mem ..) hb,congrArg Bag.id⟩
    change ItemState O U ((itemMux.branch test (item ⊚ fst) S.bags.item).get (x,i.val)) (T.bags.map f)[j.val]
    rw [List.getElem_map]
    let a := T.bags[i.val]
    have copied : ItemState O U (S.bags.item.get (x,i.val)) a :=
      @ItemState.copy n O T U a (S.bags.item.get (x,i.val)) old (same_copies (T := T) (U := U) rfl a)
        (same_copies (T := U) (U := T) rfl a) common.topology
    have newItem : ItemState O U ((item ⊚ (fst : Map (X ×ₚ natural) X)).get (x,i.val)) c := changed
    exact mux_substitution (X := X ×ₚ natural) (Y := BagItem) (n := n) (α := Bag) (ItemState O U) itemMux
      test (item ⊚ fst) S.bags.item (x,i.val) a b c sel newItem copied

/-! Intrinsic spoke identification on an absorption. For a triangle arc, its
predecessor ends at its tail. Matching the two labels in the cap identifies two
legs. Their noncentral ends determine the unique replacement rim edge. -/

private theorem first_unique {X n} (p : Test (X ×ₚ natural)) (x : X.carrier n) (k : ℕ) (bound : k < n)
    (ok : p.get (x,k)) (unique : ∀ j : Fin n, p.get (x,j.val) → j.val = k) : (first p).get x = k :=
  first_valid (i := ⟨k,bound⟩) ok (fun j hj ↦ Nat.le_of_eq (unique j hj).symm)

private noncomputable def rawLabelAt {X} (bag : Map X Raw) : Reader X := rawLabel ⊚ pair (bag ⊚ fst) snd
private noncomputable def rawSignAt {X} (bag : Map X Raw) : Test (X ×ₚ natural) := rawSign ⊚ pair (bag ⊚ fst) snd

private structure JoinData (X : Shape) where
  cap : Map X Raw
  mid : Map X Raw
  link : Map X Raw

private noncomputable def JoinData.G {X} (J : JoinData X) : Network X := rawGraph.pull J.mid
private noncomputable def JoinData.H {X} (J : JoinData X) : Network X := rawGraph.pull J.cap
private noncomputable def JoinData.triangle {X} (J : JoinData X) : Test (X ×ₚ natural) :=
  holdsKey ⊚ pair (rawLabelAt J.mid) (J.link ⊚ fst)
private noncomputable def JoinData.predArc {X} (J : JoinData X) : NatVal (X ×ₚ natural) :=
  let cand := pair (fst ⊚ fst) snd
  first (within (J.G.edges ⊚ fst) (both (J.triangle ⊚ cand) (same (J.G.head ⊚ cand) (J.G.tail ⊚ fst))))
private noncomputable def JoinData.leg {X} (J : JoinData X) : NatVal (X ×ₚ natural) :=
  first (within (J.H.edges ⊚ fst) (eq (rawLabelAt J.cap ⊚ pair (fst ⊚ fst) snd) (rawLabelAt J.mid ⊚ fst)))

private noncomputable def JoinData.previous {X} (J : JoinData X) : Map (X ×ₚ natural) (X ×ₚ natural) := pair fst J.predArc
private noncomputable def JoinData.legEnd {X} (J : JoinData X) (d : Bool) : NatVal (X ×ₚ natural) :=
  (if d then J.H.head else J.H.tail) ⊚ pair fst J.leg
private noncomputable def JoinData.reverse {X} (J : JoinData X) : Test (X ×ₚ natural) :=
  same (J.legEnd true) (J.legEnd true ⊚ J.previous)
private noncomputable def JoinData.node {X} (J : JoinData X) : NatVal (X ×ₚ natural) :=
  cond J.reverse (J.legEnd false) (J.legEnd true)
private noncomputable def endsTest {X} (a b u v : NatVal X) : Test X :=
  either (both (same a u) (same b v)) (both (same a v) (same b u))
private noncomputable def JoinData.rim {X} (J : JoinData X) : NatVal (X ×ₚ natural) :=
  let cand := pair (fst ⊚ fst) snd
  first (within (J.H.edges ⊚ fst) (endsTest (J.H.tail ⊚ cand) (J.H.head ⊚ cand) (J.node ⊚ fst) (J.node ⊚ J.previous ⊚ fst)))
private noncomputable def JoinData.flip {X} (J : JoinData X) : Test (X ×ₚ natural) :=
  let rim := pair fst J.rim
  let leg := pair fst J.leg
  let eps := complementBit (rawSignAt J.mid) (complementBit J.reverse (rawSignAt J.cap ⊚ leg))
  let r := complementBit (neg (same (J.H.tail ⊚ rim) J.node)) (rawSignAt J.cap ⊚ rim)
  complementBit eps r

private noncomputable def JoinData.spokes {X} (J : JoinData X) : Network X :=
  let v := J.G.verts ⊚ fst
  ⟨add J.G.verts (num 1),J.G.edges,cond J.triangle (cond J.flip J.G.tail v) J.G.tail,
    cond J.triangle (cond J.flip v J.G.tail) J.G.head⟩

private noncomputable def JoinData.words {X} (J : JoinData X) : Record X :=
  graphWords (rawId ⊚ J.mid) (rat (num 0)) J.spokes
    (choose J.triangle (rawLabelAt J.cap ⊚ pair fst J.rim) (rawLabelAt J.mid))
    (both (neg J.triangle) (rawSignAt J.mid))

private structure JoinData.Input {X n} (J : JoinData X) (x : X.carrier n) {k O T} (F : Fusion k O T) : Prop where
  cap : Raw.shows (J.cap.get x) F.cap.encode
  mid : Raw.shows (J.mid.get x) F.mid.encode
  link : Raw.shows (J.link.get x) F.link.encode

private theorem Fusion.capGeom {k O T} (F : Fusion k O T) :
    F.w = 4 ∧ F.cap.edges = 6 ∧ SimpleGraphDisplay F.H := by
  obtain ⟨w,H,he,hw,hs,geom,_⟩ := F.bare
  cases F.capRep.symm.trans he
  exact ⟨hw,hs,geom⟩

private theorem Fusion.capConnected {k O T} (F : Fusion k O T) : F.H.Connected := by
  obtain ⟨hw,he,display⟩ := Fusion.capGeom F
  intro u w
  by_cases same : u=w
  · exact same ▸ .refl _
  · obtain ⟨i,ends⟩ := complete_four hw he display u w same
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact .rel _ _ ⟨i,mem_univ _,a,b⟩
    · apply Relation.EqvGen.symm; exact .rel _ _ ⟨i,mem_univ _,a,b⟩

private theorem JoinData.Input.graphs {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) :
    J.H.Presents x F.H ∧ J.G.Presents x F.G := by
  have cap := (Raw.bag h.cap).network (Or.inr F.capRep) (Fusion.capConnected F)
  have midcon : F.G.Connected := (F.robust (F.matched.layer 0)).mono (subset_univ _)
  have mid := (Raw.bag h.mid).network (Or.inl F.midRep) midcon
  exact ⟨(cap.pull zeroPtr).pull J.cap,(mid.pull zeroPtr).pull J.mid⟩

private theorem JoinData.Input.triangle {X n J x k O T F} (h : @JoinData.Input X n J x k O T F)
    (i : Fin F.mid.edges) : J.triangle.get (x,i.val) ↔ i ∈ range F.matched.layer := by
  change holdsKey.get (rawLabel.get (J.mid.get x,i.val),J.link.get x) ↔ _
  rw [show rawLabel.get (J.mid.get x,i.val) = (F.mid.label i:ℚ) from (Raw.bag h.mid).label_spec i,
    holdsKey_spec h.link,F.matched.oldKeys]; rfl

private theorem JoinData.Input.predArc {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (j : Fin 3) :
    J.predArc.get (x,(F.matched.layer j).val) = (F.matched.layer (j-1)).val := by
  let D := F.matched
  let xp : (X ×ₚ natural).carrier n := (x,(D.layer j).val)
  let cand : Map ((X ×ₚ natural) ×ₚ natural) (X ×ₚ natural) := pair (fst ⊚ fst) snd
  let test := within (J.G.edges ⊚ fst) (both (J.triangle ⊚ cand) (same (J.G.head ⊚ cand) (J.G.tail ⊚ fst)))
  have eq (i : Fin F.mid.edges) : test.get (xp,i.val) ↔ i = D.layer (j-1) := by
    change (i.val < J.G.edges.get x ∧ J.triangle.get (x,i.val) ∧ J.G.head.get (x,i.val) = J.G.tail.get (x,(D.layer j).val)) ↔ _
    rw [h.graphs.2.eSize,h.triangle,h.graphs.2.target,h.graphs.2.source,D.tail]
    simp only [i.isLt,true_and,Fin.val_inj]
    constructor
    · rintro ⟨⟨r,rfl⟩,er⟩; rw [D.head] at er
      exact congrArg D.layer (eq_sub_of_add_eq (D.nodes.injective er))
    · rintro rfl; exact ⟨mem_range_self _,by rw [D.head,sub_add_cancel]⟩
  apply first_unique test xp _ ((D.layer _).isLt.trans_le h.graphs.2.arcs) ((eq _).mpr rfl)
  intro i hi
  have bound : i.val < J.G.edges.get x := hi.1
  exact congrArg Fin.val ((eq ⟨i.val,h.graphs.2.eSize ▸ bound⟩).mp hi)

private theorem JoinData.Input.leg {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T)
    (j : Fin 3) : J.leg.get (x,(F.matched.layer j).val) = (F.matched.tetra.legs j).val := by
  let D := F.matched
  let xp : (X ×ₚ natural).carrier n := (x,(D.layer j).val)
  let test := within (J.H.edges ⊚ fst) (eq (rawLabelAt J.cap ⊚ pair (fst ⊚ fst) snd) (rawLabelAt J.mid ⊚ fst))
  have at_ (i : Fin F.cap.edges) : test.get (xp,i.val) ↔ i = D.tetra.legs j := by
    change (i.val < J.H.edges.get x ∧ rawLabel.get (J.cap.get x,i.val) = rawLabel.get (J.mid.get x,(D.layer j).val)) ↔ _
    rw [h.graphs.1.eSize,show rawLabel.get (J.cap.get x,i.val) = (F.cap.label i:ℚ) from (Raw.bag h.cap).label_spec i,
      show rawLabel.get (J.mid.get x,(D.layer j).val) = (F.mid.label (D.layer j):ℚ) from (Raw.bag h.mid).label_spec _,
      Nat.cast_inj,← D.matched]
    simp [i.isLt,(B.labelling.1 _ F.adjacent.cap).1.eq_iff]
  apply first_unique test xp _ ((D.tetra.legs _).isLt.trans_le h.graphs.1.arcs) ((at_ _).mpr rfl)
  intro i hi; have bound : i.val < J.H.edges.get x := hi.1
  exact congrArg Fin.val ((at_ ⟨i.val,h.graphs.1.eSize ▸ bound⟩).mp hi)

private theorem JoinData.Input.legEnd {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T)
    (d : Bool) (j : Fin 3) : (J.legEnd d).get (x,(F.matched.layer j).val) = (edgeEnd d F.H (F.matched.tetra.legs j)).val := by
  cases d <;> simp only [JoinData.legEnd,Map.comp,pair,fst,Bool.false_eq_true,ite_false,ite_true,h.leg B,
    edgeEnd,h.graphs.1.source,h.graphs.1.target]

private theorem JoinData.Input.reverse {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T)
    (j : Fin 3) : J.reverse.get (x,(F.matched.layer j).val) ↔ F.matched.tetra.reverse = true := by
  let D := F.matched
  let Z := D.tetra
  change (J.legEnd true).get (x,(D.layer j).val) = (J.legEnd true).get (x,J.predArc.get (x,(D.layer j).val)) ↔ _
  rw [h.predArc,h.legEnd B,h.legEnd B]
  change (F.H.head (Z.legs j)).val = (F.H.head (Z.legs (j-1))).val ↔ Z.reverse = true
  have a := Z.atLeg j; have b := Z.atLeg (j-1)
  cases rev : Z.reverse
  · simp only [rev,Bool.false_eq_true,ite_false] at a b
    rw [a.2,b.2,Fin.val_inj,Z.nodes.injective.eq_iff]
    exact iff_of_false (by fin_cases j <;> decide) Bool.false_ne_true
  · simp only [rev,ite_true] at a b; rw [a.1,b.1]; simp

private theorem JoinData.Input.node {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T)
    (j : Fin 3) : J.node.get (x,(F.matched.layer j).val) = (F.matched.tetra.nodes j).val := by
  let Z := F.matched.tetra
  have a := Z.atLeg j
  simp only [JoinData.node,cond,h.reverse B,h.legEnd B,edgeEnd,ite_true,Bool.false_eq_true,ite_false]
  cases rev : Z.reverse <;> simp_all [Z]

private theorem JoinData.Input.rim {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T)
    (j : Fin 3) : J.rim.get (x,(F.matched.layer j).val) = (F.matched.tetra.rim j).val := by
  let D := F.matched
  let Z := D.tetra
  let xp : (X ×ₚ natural).carrier n := (x,(D.layer j).val)
  let cand : Map ((X ×ₚ natural) ×ₚ natural) (X ×ₚ natural) := pair (fst ⊚ fst) snd
  let test := within (J.H.edges ⊚ fst) (endsTest (J.H.tail ⊚ cand) (J.H.head ⊚ cand) (J.node ⊚ fst) (J.node ⊚ J.previous ⊚ fst))
  have at_ (i : Fin F.cap.edges) : test.get (xp,i.val) ↔ i = Z.rim j := by
    change (i.val < J.H.edges.get x ∧ sameEnds (J.H.tail.get (x,i.val)) (J.H.head.get (x,i.val))
      (J.node.get xp) (J.node.get (x,J.predArc.get xp))) ↔ _
    change (i.val < J.H.edges.get x ∧ sameEnds (J.H.tail.get (x,i.val)) (J.H.head.get (x,i.val))
      (J.node.get (x,(D.layer j).val)) (J.node.get (x,J.predArc.get (x,(D.layer j).val)))) ↔ _
    rw [h.graphs.1.eSize,h.graphs.1.source,h.graphs.1.target,h.predArc,h.node B,h.node B]
    simp only [i.isLt,true_and,sameEnds,Fin.val_inj]
    constructor
    · intro ends
      apply (Fusion.capGeom F).2.2.2
      rcases Z.atRim j with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> rcases ends with ho | ho <;>
        first | exact .inl ho | exact .inr ho | exact .inl ⟨ho.1,ho.2⟩ | exact .inr ⟨ho.1,ho.2⟩
    · rintro rfl; exact Z.atRim j
  apply first_unique test xp _ ((Z.rim _).isLt.trans_le h.graphs.1.arcs) ((at_ _).mpr rfl)
  intro i hi; have bound : i.val < J.H.edges.get x := hi.1
  exact congrArg Fin.val ((at_ ⟨i.val,h.graphs.1.eSize ▸ bound⟩).mp hi)

private theorem xor_spec {X n} {p q : Test X} {x : X.carrier n} {a b : Bool}
    (h : p.get x ↔ a = true) (g : q.get x ↔ b = true) : (complementBit p q).get x ↔ (a ^^ b) = true := by
  change (p.get x ∧ ¬ q.get x ∨ ¬ p.get x ∧ q.get x) ↔ _
  rw [h,g]; cases a <;> cases b <;> decide

private theorem JoinData.Input.flip {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T)
    (j : Fin 3) : J.flip.get (x,(F.matched.layer j).val) ↔ F.matched.bits F.eps j = true := by
  let D := F.matched
  let Z := D.tetra
  have m : (rawSignAt J.mid).get (x,(D.layer j).val) ↔ F.mid.neg (D.layer j) = true := (Raw.bag h.mid).sign_spec _
  have c (i : Fin F.cap.edges) : (rawSignAt J.cap).get (x,i.val) ↔ F.cap.neg i = true := (Raw.bag h.cap).sign_spec i
  have leg : (rawSignAt J.cap ⊚ pair fst J.leg).get (x,(D.layer j).val) ↔ F.cap.neg (Z.legs j) = true := by
    change (rawSignAt J.cap).get (x,J.leg.get (x,(D.layer j).val)) ↔ _
    rw [h.leg B]; exact c _
  have rim : (rawSignAt J.cap ⊚ pair fst J.rim).get (x,(D.layer j).val) ↔ F.cap.neg (Z.rim j) = true := by
    change (rawSignAt J.cap).get (x,J.rim.get (x,(D.layer j).val)) ↔ _
    rw [h.rim B]; exact c _
  have flip : (neg (same (J.H.tail ⊚ pair fst J.rim) J.node)).get (x,(D.layer j).val) ↔ Z.flip j = true := by
    change J.H.tail.get (x,J.rim.get (x,(D.layer j).val)) ≠ J.node.get (x,(D.layer j).val) ↔ _
    rw [h.rim B,h.graphs.1.source,h.node B]; simp [Tetrahedron.flip,Z,D,Fin.ext_iff]
  rw [Matching.bits,← F.align j]
  exact xor_spec (xor_spec m (xor_spec (h.reverse B j) leg)) (xor_spec flip rim)

private theorem JoinData.Input.spokes {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T) :
    J.spokes.Presents x (spokeGraph F.G F.matched.nodes F.matched.layer (F.matched.bits F.eps)) := by
  let D := F.matched
  have G := h.graphs.2
  have cap := h.mid.2.room
  have len := (Playback.bag_length F.mid).1
  have conn : F.G.Connected := (F.robust (D.layer 0)).mono (subset_univ _)
  have := connected_vertex_bound conn
  refine ⟨by omega,G.arcs,congrArg (·+1) G.vSize,G.eSize,fun i ↦ ?_,fun i ↦ ?_⟩
  all_goals
    by_cases hit : i ∈ range F.matched.layer
    · obtain ⟨j,rfl⟩ := hit
      have test := (h.triangle _).mpr (mem_range_self j)
      simp only [JoinData.spokes,cond,if_pos test,h.flip B,G.source,F.matched.tail,Map.comp,fst,G.vSize,spokeGraph,applyLayer_on]
      cases hb : F.matched.bits F.eps j <;> simp [hb]
    · have no := mt (h.triangle i).mp hit
      simp only [JoinData.spokes,cond,if_neg no,spokeGraph,applyLayer_off _ _ _ hit,Function.comp_apply,G.source,G.target,Fin.val_castSucc]

private theorem JoinData.Input.words {X n J x k O T F} (h : @JoinData.Input X n J x k O T F) (B : Common k O T) :
    RecordShows J.words x F.out.encode := by
  let D := F.matched
  have len : F.out.encode.length = F.mid.encode.length := by
    simp [Fusion.out,Matching.out,Bag.encode,F.midRep,IntegerTape.idArray]
  apply graphWords_spec (b := F.out) (h.spokes B) (rawId ⊚ J.mid) (rat (num 0)) _ _ (Or.inl ⟨rfl,rfl⟩) (Raw.bag h.mid).id
  · intro i; by_cases hit : i ∈ range F.matched.layer
    · obtain ⟨j,rfl⟩ := hit
      simp only [choose,if_pos ((h.triangle _).mpr (mem_range_self j)),Map.comp,pair,fst,h.rim B,Fusion.out,Matching.out,applyLayer_on]
      exact (Raw.bag h.cap).label_spec _
    · simp only [choose,if_neg (mt (h.triangle i).mp hit),Fusion.out,Matching.out,applyLayer_off _ _ _ hit]
      exact (Raw.bag h.mid).label_spec _
  · intro i; by_cases hit : i ∈ range F.matched.layer
    · obtain ⟨j,rfl⟩ := hit
      simp only [both,neg,not_true_eq_false,not_true,Fusion.out,Matching.out,applyLayer_on,Bool.false_eq_true]
      exact iff_of_false (fun p ↦ p.1 ((h.triangle _).mpr (mem_range_self j))) (fun bad ↦ bad)
    · simp only [both,neg,mt (h.triangle i).mp hit,not_false_eq_true,true_and,Fusion.out,Matching.out,applyLayer_off _ _ _ hit]
      exact (Raw.bag h.mid).sign_spec _
  · rw [len]; simpa using h.mid.2.room

private noncomputable def joinedScene {X} (S : Scene X) (J : JoinData X) : Scene X :=
  let cap := rawId ⊚ J.cap
  let mid := rawId ⊚ J.mid
  let read := rawId ⊚ fst
  let bags := eraseId (eraseId S.bags read cap) read mid
  let links := eraseId S.links rawId (rawId ⊚ J.link)
  let move := moved (cap ⊚ fst) (mid ⊚ fst) snd
  let out := pair J.words.pack (pair emptyTable (num 3))
  ⟨S.phys,(Vec.single out).append itemMux bags,links.map (move ⊚ pair (fst ⊚ fst) snd)⟩

private theorem joinedScene_spec {X n S x k O T} (scene : @Scene.Shows X n S x k O T)
    {J : JoinData X} {F : Fusion k O T} (h : J.Input x F) (B : Common k O T)
    (space : (F.tree.encode k).length < n) : (joinedScene S J).Shows x k O F.tree := by
  classical
  let cap := rawId ⊚ J.cap
  let mid := rawId ⊚ J.mid
  let read : Map BagItem rational := rawId ⊚ fst
  have a : cap.get x = (F.cap.id:ℚ) := (Raw.bag h.cap).id
  have b : mid.get x = (F.mid.id:ℚ) := (Raw.bag h.mid).id
  have l : (rawId ⊚ J.link).get x = (F.link.id:ℚ) := (Raw.link h.link).id
  have small : 1 < n := by have := h.cap.2.room; have := (Playback.bag_length F.cap).1; omega
  have drop := eraseId_spec scene.bags read cap Bag.id F.cap F.adjacent.cap B.topology.2.1 a
    (fun i ↦ (Raw.bag (scene.bags.at_ i).1).id) small
  have ne : F.mid ≠ F.cap := fun he ↦ F.adjacent.distinct B.topology (congrArg Bag.id he.symm)
  have mem := (List.mem_erase_of_ne ne).mpr F.adjacent.mid
  have nodup : ((T.bags.erase F.cap).map Bag.id).Nodup := (List.erase_sublist.map Bag.id).nodup B.topology.2.1
  have rest := eraseId_spec drop read mid Bag.id F.mid mem nodup b (fun i ↦ (Raw.bag (drop.at_ i).1).id) small
  have keep := rest.weaken (Q := ItemState O F.tree) (fun w c mem hc ↦ by
    have em := List.mem_of_mem_erase mem
    have cm := List.mem_of_mem_erase em
    have nc : c ≠ F.cap := by rintro rfl; exact (List.Nodup.of_map Bag.id B.topology.2.1).not_mem_erase em
    have nm : c ≠ F.mid := by rintro rfl; exact (List.Nodup.of_map Bag.id nodup).not_mem_erase mem
    obtain ⟨fw,back⟩ := F.copies B cm nc nm
    exact hc.copy fw back (F.common B).topology)
  have old := eraseId_spec scene.links rawId (rawId ⊚ J.link) Link.id F.link F.adjacent.link B.topology.2.2.1 l
    (fun i ↦ (Raw.link (scene.links.at_ i)).id) small
  have moved_ := Vec.map_shows old ((moved (cap ⊚ fst) (mid ⊚ fst) snd) ⊚ pair (fst ⊚ fst) snd)
    F.move (fun w l ↦ Raw.shows w (Link.encode l)) (fun i ↦ moved_spec (X := X ×ₚ Raw) (x,_) (cap ⊚ fst)
    (mid ⊚ fst) snd a b (old.at_ i))
  have out : ItemState O F.tree (J.words.pack.get x,emptyTable.get (n := n) x,3) F.out :=
    ⟨Record.pack_spec (h.words B),.inr (.inr (.inr ⟨rfl,F.strong B⟩))⟩
  let item := pair J.words.pack (pair (emptyTable (X := X)) (num 3))
  have room : 1+((T.bags.erase F.cap).erase F.mid).length < n := by
    have := Playback.input_room k F.tree
    have eq : F.tree.bags.length = ((T.bags.erase F.cap).erase F.mid).length+1 := rfl
    omega
  exact ⟨scene.phys,(Vec.single_shows item small out).append itemMux keep room,moved_⟩

private noncomputable def Scene.toSplit {X} (S : Scene X) (pick : NatVal X) : SplitData X :=
  let item := S.bags.entry pick
  ⟨fst ⊚ item,storedCore.pull (fst ⊚ snd ⊚ item),S.links,S.fresh⟩

private theorem Scene.Shows.split_input {X n S x k O T} (sc : @Scene.Shows X n S x k O T)
    {pick : NatVal X} {i : Fin T.bags.length} (ei : pick.get x = i.val)
    (flag : (S.bags.item.get (x,i.val)).2.2 = 1) (room : T.occurrences < n) :
    ∃ F : ActiveBag O T T.bags[i.val], (S.toSplit pick).Input x k T F.frame.core := by
  have slot := sc.bags.at_ i
  obtain ⟨F,core⟩ : ∃ F : ActiveBag O T T.bags[i.val], Stored (S.bags.item.get (x,i.val)).2.1 F.frame.core := by
    rcases slot.2 with ⟨no,_⟩ | ⟨_,F,core⟩ | ⟨no,_⟩ | ⟨no,_⟩
    · exact ((by decide : (1:ℕ) ≠ 0) (flag.symm.trans no)).elim
    · exact ⟨F,core⟩
    · exact ((by decide : (1:ℕ) ≠ 2) (flag.symm.trans no)).elim
    · exact ((by decide : (1:ℕ) ≠ 3) (flag.symm.trans no)).elim
  let item := S.bags.entry pick
  have eq : item.get x = S.bags.item.get (x,i.val) := by simp [item,Vec.entry,Map.comp,pair,Map.id,ei]
  have raw : Raw.shows (item.get x).1 T.bags[i.val].encode := by rw [eq]; exact slot.1
  have saved : Stored (item.get x).2.1 F.frame.core := by rw [eq]; exact core
  exact ⟨F,raw,core_pull (fst ⊚ snd ⊚ item) saved,sc.links,fresh_spec sc.reads room⟩

private noncomputable def Scene.joinLink {X} (S : Scene X) (cap : Map X Raw) : Map X Raw :=
  let test := within S.links.len (portTest cap S.links)
  S.links.entry (first test)

private noncomputable def Scene.joinMid {X} (S : Scene X) (cap l : Map X Raw) : Map X Raw :=
  let bag := S.rawBags.item
  let id := rawId ⊚ bag
  let test := within S.bags.len (both (neg (eq id (rawId ⊚ cap ⊚ fst))) (connectedEnd ⊚ pair id (l ⊚ fst)))
  S.rawBags.entry (first test)

private noncomputable def Scene.toJoin {X} (S : Scene X) (cap : Map X Raw) : JoinData X :=
  let l := S.joinLink cap
  ⟨cap,S.joinMid cap l,l⟩

private theorem Scene.Shows.join_input {X n S x k O T} (sc : @Scene.Shows X n S x k O T)
    {cap : Map X Raw} {F : Fusion k O T} (hc : Raw.shows (cap.get x) F.cap.encode) (B : Common k O T) :
    (S.toJoin cap).Input x F := by
  let test := within S.links.len (portTest cap S.links)
  let bag := S.rawBags.item
  have ci : rawId.get (cap.get x) = (F.cap.id:ℚ) := (Raw.bag hc).id
  have flag (i : Fin T.links.length) : test.get (x,i.val) ↔ T.links[i.val] = F.link := by
    change (i.val < S.links.len.get x ∧ connectedEnd.get (rawId.get (cap.get x),S.links.item.get (x,i.val)) ∧
      rawArity.get (S.links.item.get (x,i.val)) = 3) ↔ _
    rw [sc.links.length,ci,connectedEnd_spec (sc.links.at_ i),Raw.arity (sc.links.at_ i)]
    simp only [i.isLt,true_and]
    exact ⟨fun ⟨hi,ha⟩ ↦ F.only ⟨_,List.getElem_mem ..,hi,ha⟩,fun eq ↦ eq ▸ ⟨F.adjacent.incidents.1,F.arity⟩⟩
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp F.adjacent.link
  have exists_ : (any test).get x := ⟨⟨j,hj.trans sc.links.room⟩,(flag ⟨j,hj⟩).mpr ej⟩
  obtain ⟨a,ea,hit⟩ := selected_spec test x exists_
  have bound : a.val < S.links.len.get x := hit.1
  let i : Fin T.links.length := ⟨a.val,sc.links.length ▸ bound⟩
  have link : Raw.shows ((S.joinLink cap).get x) F.link.encode := by
    have el := (flag i).mp hit
    change Raw.shows (S.links.item.get (x,(first test).get x)) _
    rw [ea,← el]; exact sc.links.at_ i
  let midTest := within S.bags.len (both (neg (eq (rawId ⊚ bag) (rawId ⊚ cap ⊚ fst)))
    (connectedEnd ⊚ pair (rawId ⊚ bag) (S.joinLink cap ⊚ fst)))
  have testMid (j : Fin T.bags.length) : midTest.get (x,j.val) ↔ T.bags[j.val]=F.mid := by
    let b := T.bags[j.val]
    have raw := sc.reads.2.1.at_ j
    change (j.val < S.bags.len.get x ∧ rawId.get (bag.get (x,j.val)) ≠ rawId.get (cap.get x) ∧
      connectedEnd.get (rawId.get (bag.get (x,j.val)),(S.joinLink cap).get x)) ↔ b = F.mid
    rw [sc.bags.length,show rawId.get (bag.get (x,j.val)) = (b.id:ℚ) from (Raw.bag raw).id,ci,connectedEnd_spec link]
    simp only [ne_eq,Nat.cast_inj,j.isLt,true_and]
    constructor
    · rintro ⟨ne,inc⟩; apply List.inj_on_of_nodup_map B.topology.2.1 (List.getElem_mem ..) F.adjacent.mid
      rcases F.adjacent.ends with ⟨a,b'⟩ | ⟨a,b'⟩ <;> rcases inc with inp | inp <;> grind
    · intro e; rw [e]; exact ⟨(F.adjacent.distinct B.topology).symm,F.adjacent.incidents.2⟩
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp F.adjacent.mid
  have found : (any midTest).get x := ⟨⟨j,hj.trans sc.bags.room⟩,(testMid ⟨j,hj⟩).mpr ej⟩
  obtain ⟨a,ea,hit⟩ := selected_spec midTest x found
  have bd : a.val < S.bags.len.get x := hit.1
  let j : Fin T.bags.length := ⟨a.val,sc.bags.length ▸ bd⟩
  refine ⟨hc,?_,link⟩
  change Raw.shows (bag.get (x,(first midTest).get x)) _
  rw [ea,← (testMid j).mp hit]; exact sc.reads.2.1.at_ j

/-! A state table has eight rows per list position. Row zero carries the
tree header. Each group carries bag/link lengths and status, the raw bag,
five rows for its core, and the raw link. Large scalar labels remain words. -/

private noncomputable def rowOwner {X} (r : NatVal X) : NatVal X :=
  first (less (sub r (num 1) ⊚ fst) (mul (num 8) (add snd (num 1))))

private theorem rowOwner_spec {X n} {x : X.carrier n} (r : NatVal X) (i j : ℕ) (bound : i < n)
    (offset : j < 8) (where_ : r.get x = 1+8*i+j) : (rowOwner r).get x = i := by
  apply first_valid (i := ⟨i,bound⟩)
  · change r.get x-1 < 8*(i+1); rw [where_]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_sub_cancel_left]; omega
  · intro t hit; change r.get x-1 < 8*(t.val+1) at hit; rw [where_] at hit; simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_sub_cancel_left] at hit; change i ≤ t.val; omega

private def rowAt {X} (i band : NatVal X) := add (add (num 1) (mul (num 8) i)) band

private noncomputable def Scene.payload {X} (S : Scene X) : Rat (X ×ₚ (natural ×ₚ (natural ×ₚ natural))) :=
  let i := fst ⊚ snd
  let band := fst ⊚ snd ⊚ snd
  let col := snd ⊚ snd ⊚ snd
  let pos := pair fst i
  let bag := S.bags.item ⊚ pos
  let raw := fst ⊚ bag
  let link := S.links.item ⊚ pos
  let core := fst ⊚ snd ⊚ bag
  let metadata := choose (same col (num 0)) (rat (snd ⊚ snd ⊚ bag))
    (choose (same col (num 1)) (rat (snd ⊚ raw)) (rat (snd ⊚ link)))
  let coreCell := storedCore.cells ⊚ pair core (pair (sub band (num 2)) col)
  choose (same band (num 0)) metadata (choose (same band (num 1)) (rawRead ⊚ pair raw col)
    (choose (same band (num 7)) (rawRead ⊚ pair link col) coreCell))

private noncomputable def Scene.cells {X} (S : Scene X) : Rat (X ×ₚ (natural ×ₚ natural)) :=
  let row := fst ⊚ snd
  let col := snd ⊚ snd
  let i := rowOwner row
  let band := sub (sub row (num 1)) (mul (num 8) i)
  let header := choose (same col (num 0)) (S.phys ⊚ fst)
    (choose (same col (num 1)) (rat (S.bags.len ⊚ fst)) (rat (S.links.len ⊚ fst)))
  choose (same row (num 0)) header (S.payload ⊚ pair fst (pair i (pair band col)))
private noncomputable def Scene.archive {X} (S : Scene X) : Table X := grid S.cells

private theorem group_cell {X n} (S : Scene X) (x : X.carrier n) (i band col : ℕ) (bi : i < n) (off : band < 8) :
    S.cells.get (x,1+8*i+band,col) = S.payload.get (x,i,band,col) := by
  let row : NatVal (X ×ₚ (natural ×ₚ natural)) := fst ⊚ snd
  have ri := rowOwner_spec (x := (x,1+8*i+band,col)) row i band bi off rfl
  simp only [Scene.cells,choose,same,num,Map.comp,pair,fst,snd,show 1+8*i+band ≠ 0 by omega,if_false,sub,mul]
  change S.payload.get (x,(rowOwner row).get (x,1+8*i+band,col),
    1+8*i+band-1-8*(rowOwner row).get (x,1+8*i+band,col),col) = _
  rw [ri,show 1+8*i+band-1-8*i=band by omega]

private noncomputable def bandCell {X} (M : Table X) (band : ℕ) : Rat ((X ×ₚ natural) ×ₚ natural) :=
  atCell (M ⊚ fst ⊚ fst) (rowAt (snd ⊚ fst) (num band)) snd

private noncomputable def metaCell {X} (M : Table X) (col : ℕ) : NatVal (X ×ₚ natural) :=
  ordinal (bandCell M 0 ⊚ pair (.id _) (num col))

private noncomputable def rawBand {X} (M : Table X) (band col : ℕ) : Map (X ×ₚ natural) Raw :=
  pair (grid (bandCell M band ⊚ pair fst (snd ⊚ snd))) (metaCell M col)

private noncomputable def coreBand {X} (M : Table X) : Table (X ×ₚ natural) :=
  let band := add (num 2) (minimum (fst ⊚ snd) (num 4))
  grid (atCell (M ⊚ fst ⊚ fst) (rowAt (snd ⊚ fst) band) (snd ⊚ snd))

private noncomputable def unpack {X} (M : Table X) : Scene X :=
  let header (j : ℕ) := atCell M (num 0) (num j)
  ⟨header 0,⟨ordinal (header 1),pair (rawBand M 1 1) (pair (coreBand M) (metaCell M 0))⟩,
    ⟨ordinal (header 2),rawBand M 7 2⟩⟩

private def WordsFit {n} (p : table.carrier n) (xs : List ℚ) := ∀ z ∈ xs, Query.limit p z = z
private def NumbersFit {n} (p : table.carrier n) := ∀ j ≤ n, Query.limit p (j:ℚ) = j

private def ClipOf {X Y n} (M : Table Y) (y : Y.carrier n) (p : table.carrier n) (S : Scene X) (x : X.carrier n) :=
  ∀ i j : Fin n, M.get y i j = Query.limit p (S.archive.get x i j)

private theorem ClipOf.band {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) {i band col}
    (row : 1+8*i+band < n) (bc : col < n) (off : band < 8) :
    (bandCell M band).get ((y,i),col) = Query.limit p (S.payload.get (x,i,band,col)) := by
  let r : Fin n := ⟨1+8*i+band,row⟩
  let c : Fin n := ⟨col,bc⟩
  exact (Query.lookup_at (M.get y) r c).trans ((h r c).trans (congrArg _ (group_cell S x i band col (by omega) off)))

private theorem ordinal_bound {X n} (a : Rat X) (x : X.carrier n) : (ordinal a).get x ≤ n := by
  change Query.rank n (a.get x) ≤ n
  unfold Query.rank TapeData.Uniform.count
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private theorem stored_cell_bound {n} (w : table.carrier n) (row col : ℕ) (pos : 0 < n) :
    ∃ i ≤ n, storedCore.cells.get (w,row,col) = (i:ℚ) := by
  classical
  have obs (r : ℕ) : ∃ i ≤ n, (rat (ordinal (field (.id table) r))).get (w,col) = (i:ℚ) :=
    ⟨_,ordinal_bound _ _,rfl⟩
  by_cases z : row=0
  · subst row
    by_cases j : col=0
    · exact ⟨_,ordinal_bound (atCell (.id table) (num 0) (num 0)) w,by simp [CoreView.cells,choose,same,num,
        Map.comp,pair,fst,snd,j,storedCore,CoreView.fromTable,rat]⟩
    · exact ⟨_,ordinal_bound (atCell (.id table) (num 0) (num 1)) w,by simp [CoreView.cells,choose,same,num,
        Map.comp,pair,fst,snd,j,storedCore,CoreView.fromTable,rat]⟩
  by_cases a : row=1
  · simpa [CoreView.cells,choose,same,num,Map.comp,pair,fst,snd,a,storedCore,CoreView.fromTable,rat] using obs 1
  by_cases b : row=2
  · simpa [CoreView.cells,choose,same,num,Map.comp,pair,fst,snd,b,storedCore,CoreView.fromTable,rat] using obs 2
  by_cases c : row=3
  · simpa [CoreView.cells,choose,same,num,Map.comp,pair,fst,snd,c,storedCore,CoreView.fromTable,rat] using obs 3
  have eq : storedCore.cells.get (w,row,col) = (if storedCore.sign.get (w,col) then 1 else 0) := by
    simp [CoreView.cells,choose,same,num,Map.comp,pair,fst,snd,z,a,b,c,truth,TapeData.Uniform.indicator] <;> rfl
  rw [eq]; split
  · exact ⟨1,pos,rfl⟩
  · exact ⟨0,Nat.zero_le _,rfl⟩

private theorem stored_min {n} (w : table.carrier n) (r j : ℕ) :
    storedCore.cells.get (w,min r 4,j) = storedCore.cells.get (w,r,j) := by
  rcases le_or_gt r 4 with low | high
  · rw [min_eq_left low]
  · rw [min_eq_right high.le]
    simp [CoreView.cells,choose,same,num,Map.comp,pair,fst,snd,show r ≠ 0 by omega,show r ≠ 1 by omega,
      show r ≠ 2 by omega,show r ≠ 3 by omega,truth,TapeData.Uniform.indicator] <;> rfl

private theorem ClipOf.core {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) (pn : NumbersFit p)
    (i : ℕ) (row : 1+8*i+7 < n) :
    (coreBand M).get (y,i) = storedCore.pack.get (S.bags.item.get (x,i)).2.1 := by
  ext r c
  let b := 2+min r.val 4
  have off : b < 7 := by dsimp [b]; omega
  have act := h.band (i := i) (band := b) (col := c.val) (by omega) c.isLt (by omega)
  have metadata : S.payload.get (x,i,b,c.val) = storedCore.cells.get ((S.bags.item.get (x,i)).2.1,min r.val 4,c.val) := by
    have b0 : b ≠ 0 := by dsimp [b]; omega
    have b1 : b ≠ 1 := by dsimp [b]; omega
    simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd,b0,b1,show b ≠ 7 by omega,sub,b]
  rw [metadata,stored_min] at act
  obtain ⟨j,bj,eq⟩ := stored_cell_bound (S.bags.item.get (x,i)).2.1 r.val c.val (by omega)
  change (bandCell M b).get ((y,i),c.val) = storedCore.cells.get ((S.bags.item.get (x,i)).2.1,r.val,c.val)
  exact act.trans (by rw [eq,pn j bj])

private theorem ClipOf.meta {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) (pn : NumbersFit p)
    {i col value} (row : 1+8*i+7 < n) (bc : col < n) (fit : value < n)
    (eq : S.payload.get (x,i,0,col) = (value:ℚ)) : (metaCell M col).get (y,i) = value := by
  apply ordinal_spec fit
  exact (h.band (i := i) (by omega : 1+8*i+0<n) bc (by decide)).trans ((congrArg _ eq).trans (pn value fit.le))

private theorem read_rawBand {X n} (M : Table X) (x : X.carrier n) (i band field j : ℕ) (bound : j < n) :
    rawRead.get ((rawBand M band field).get (x,i),j) = (bandCell M band).get ((x,i),j) :=
  Query.lookup_at _ (⟨0,by omega⟩ : Fin n) ⟨j,bound⟩

private theorem ClipOf.record {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) (pn : NumbersFit p)
    {i band col} (row : 1+8*i+7 < n) (bc : col < n) (off : band < 8)
    {xs : List ℚ} (fit : WordsFit p xs) {w : Raw.carrier n} (raw : Raw.shows w xs)
    (length : S.payload.get (x,i,0,col) = (w.2:ℚ))
    (get : ∀ j : Fin xs.length, S.payload.get (x,i,band,j.val) = rawRead.get (w,j.val)) :
    Raw.shows ((rawBand M band col).get (y,i)) xs := by
  have room : xs.length < n := by simpa using raw.2.room
  have size := h.meta pn row bc room (length.trans (congrArg Nat.cast raw.1))
  refine ⟨size,raw.2.room,fun j ↦ ?_⟩
  change rawRead.get ((rawBand M band col).get (y,i),0+j.val) = _
  have brow := lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ off) (1+8*i)) row
  rw [Nat.zero_add,read_rawBand _ _ _ _ _ _ (j.isLt.trans room),h.band (i := i) (band := band) brow (j.isLt.trans room) off,get j]
  have actual : rawRead.get (w,j.val) = xs[j.val] := by simpa only [Nat.zero_add] using raw.2.read j
  rw [actual,fit _ (List.getElem_mem ..)]

private theorem ClipOf.header {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) {col} (hc : col < n) :
    (atCell M (num 0) (num col)).get y = Query.limit p (S.cells.get (x,0,col)) := by
  let z : Fin n := ⟨0,by omega⟩
  let c : Fin n := ⟨col,hc⟩
  exact (Query.lookup_at (M.get y) z c).trans (h z c)

private theorem ClipOf.unpack {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) (pn : NumbersFit p)
    {k O T} (base : Scene.Shows S x k O T) (words : WordsFit p (T.encode k))
    (space : 8*(T.encode k).length+16 < n) : (unpack M).Shows y k O T := by
  have src := Playback.input_room k T
  have small : 4 < n := by omega
  have left (b : Bag) (hb : b ∈ T.bags) : WordsFit p b.encode := fun z hz ↦ words z
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,hb,hz⟩)))
  have right (l : Link) (hl : l ∈ T.links) : WordsFit p l.encode := fun z hz ↦ words z
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,hz⟩))
  have val := h.header (col := 0) (by omega)
  have physical : Query.limit p (k:ℚ) = k := words _ (by simp [SumTree.encode])
  simp only [Scene.cells,choose,same,num,Map.comp,pair,fst,snd,if_true,base.phys,physical] at val
  have bags := h.header (col := 1) (by omega)
  have links := h.header (col := 2) (by omega)
  simp only [Scene.cells,choose,same,num,Map.comp,pair,fst,snd,if_true,rat,base.bags.length,base.links.length,
    if_false] at bags links
  norm_num at bags links
  rw [pn _ (by omega)] at bags links
  refine ⟨val,⟨base.bags.room,ordinal_spec base.bags.room bags,fun j ↦ ?_⟩,
    ⟨base.links.room,ordinal_spec base.links.room links,fun j ↦ ?_⟩⟩
  · let b := T.bags[j.val]
    let w := S.bags.item.get (x,j.val)
    have state : ItemState O T w b := base.bags.at_ j
    have row : 1+8*j.val+7 < n := by have := j.isLt; omega
    have raw : Raw.shows ((rawBand M 1 1).get (y,j.val)) b.encode := by
      apply h.record (i := j.val) (band := 1) (col := 1) pn row (by omega : 1<n) (by decide : (1:ℕ)<8) (left b (List.getElem_mem ..)) state.1
      · simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd,rat,w]
      · intro i; simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd,w]
    have numFlag : w.2.2 < n := by
      rcases state.2 with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
      · exact lt_of_eq_of_lt eq ((by decide : (0:ℕ)<4).trans small)
      · exact lt_of_eq_of_lt eq ((by decide : (1:ℕ)<4).trans small)
      · exact lt_of_eq_of_lt eq ((by decide : (2:ℕ)<4).trans small)
      · exact lt_of_eq_of_lt eq ((by decide : (3:ℕ)<4).trans small)
    have flag : (metaCell M 0).get (y,j.val) = w.2.2 := h.meta pn row (by omega) numFlag (by
      simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd,rat,w])
    refine ⟨raw,?_⟩
    change ((metaCell M 0).get (y,j.val)=0 ∧ _) ∨ ((metaCell M 0).get (y,j.val)=1 ∧ _) ∨
      ((metaCell M 0).get (y,j.val)=2 ∧ _) ∨ ((metaCell M 0).get (y,j.val)=3 ∧ _)
    rw [flag]
    rcases state.2 with fix|⟨f,A,core⟩|fin|mid
    · exact .inl fix
    · refine .inr (.inl ⟨f,A,?_⟩)
      change Stored ((coreBand M).get (y,j.val)) A.frame.core
      rw [h.core pn j.val row]
      have occ := state.1.2.room; have := (Playback.bag_length b).1
      exact store_core (C := storedCore) core small (by omega)
    · exact .inr (.inr (.inl fin))
    · exact .inr (.inr (.inr mid))
  · let l := T.links[j.val]
    have row : 1+8*j.val+7 < n := by have := j.isLt; omega
    apply h.record (i := j.val) (band := 7) (col := 2) pn row (by omega : 2<n) (by decide : (7:ℕ)<8) (right l (List.getElem_mem ..)) (base.links.at_ j)
    · simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd,rat]
    · intro i; simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd]

/-- Any copied input word, and every ordinal through the dimension itself,
is available in the fixed iteration palette. -/
private noncomputable def wordPalette : Table Raw :=
  grid (choose (same (fst ⊚ snd) (num 0)) (rawRead ⊚ pair fst (snd ⊚ snd)) (rat dim))

private theorem palette_numbers (xs : List ℚ) : NumbersFit (wordPalette.get (rawInput xs)) := by
  intro j bound
  rcases bound.lt_or_eq with lt | eq
  · exact Query.limit_index _ ⟨j,lt⟩
  · subst j
    have n := Query.span_pos xs
    have wide := Query.span_long xs
    let row : Fin (Query.span xs) := ⟨1,by have := Nat.one_le_pow 4 (1+xs.length) (by omega); omega⟩
    let col : Fin (Query.span xs) := ⟨0,n⟩
    have hv : wordPalette.get (rawInput xs) row col = (Query.span xs:ℚ) := by
      simp [wordPalette,grid,choose,same,num,rat,dim,Map.comp,pair,fst,snd,row]
    exact hv ▸ Query.limit_entry (wordPalette.get (rawInput xs)) row col

private theorem palette_input (xs : List ℚ) : WordsFit (wordPalette.get (rawInput xs)) xs := by
  intro q mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have raw := rawBlock xs
  have room : xs.length < Query.span xs := by simpa using raw.room
  let z : Fin (Query.span xs) := ⟨0,Query.span_pos xs⟩
  let i : Fin (Query.span xs) := ⟨j,hj.trans room⟩
  have at_ : wordPalette.get (rawInput xs) z i = xs[j] := by
    simpa only [wordPalette,grid,Matrix.of_apply,choose,same,num,Map.comp,pair,fst,snd,z,i,ite_true,Nat.zero_add]
      using raw.read ⟨j,hj⟩
  rw [← at_]; exact Query.limit_entry _ _ _

private theorem bag_encoded {k T b} (h : b ∈ SumTree.bags T) {z : ℚ} (hz : z ∈ b.encode) : z ∈ T.encode k :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,h,hz⟩))
private theorem link_encoded {k T l} (h : l ∈ SumTree.links T) {z : ℚ} (hz : z ∈ l.encode) : z ∈ T.encode k :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,h,hz⟩)
private theorem id_encoded (b : Bag) : (b.id:ℚ) ∈ b.encode := by simp [record_eq]
private theorem label_encoded {b : Bag} {a : ℕ} (h : a ∈ b.labels) : (a:ℚ) ∈ b.encode := by
  obtain ⟨i,rfl⟩ := h
  rw [record_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))

private theorem graph_fits {n} {p : table.carrier n} (pn : NumbersFit p) {b : Bag} {G : Graph v b.edges}
    (rep : b.rep = .graphic v G ∨ b.rep = .cographic v G) (vertices : v ≤ n) (edges : b.edges ≤ n) (big : 1 ≤ n)
    (id : Query.limit p (b.id:ℚ) = b.id) (labels : ∀ i, Query.limit p (b.label i:ℚ) = b.label i) : WordsFit p b.encode := by
  intro z hz
  rcases rep with he|he <;>
    simp only [Bag.encode,he,IntegerTape.idArray,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn] at hz
  all_goals
    rcases hz with (((h|h)|⟨i,hi⟩)|⟨i,hi⟩)|((h|h)|⟨i,hi⟩)|⟨i,hi⟩
    · exact h ▸ id
    · exact h ▸ pn _ edges
    · exact hi ▸ labels i
    · cases s : b.neg i <;> simp [s] at hi <;> subst z <;> first | exact pn 0 (by omega) | exact pn 1 big
    · subst z; first | exact pn 0 (by omega) | exact pn 1 big
    · exact h ▸ pn _ vertices
    · exact hi ▸ pn _ ((G.tail i).isLt.le.trans vertices)
    · exact hi ▸ pn _ ((G.head i).isLt.le.trans vertices)

private theorem tree_fits {n} {p : table.carrier n} (pn : NumbersFit p) {k} {T : SumTree} (ht : T.topology)
    (hl : T.labelling k) (phys : Query.limit p (k:ℚ) = k)
    (room : (T.encode k).length < n) (bags : ∀ b ∈ T.bags, WordsFit p b.encode)
    (ids : ∀ l ∈ T.links, Query.limit p (l.id:ℚ) = l.id) : WordsFit p (T.encode k) := by
  have bd := Playback.input_room k T
  have bagId {i} (mem : i ∈ T.bags.map Bag.id) : Query.limit p (i:ℚ) = i := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem; exact bags b hb _ (id_encoded ..)
  have key (l) (hm : l ∈ T.links) (z : ℕ) (hz : z ∈ l.keys) : Query.limit p (z:ℚ) = z := by
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (ht.2.2.2.1 l hm).1
    have hit := (hl.2.2.2.2 b hb z (hl.2.2.2.1 l hm z hz)).mpr ⟨l,hm,Or.inl eq,hz⟩
    exact bags b hb _ (label_encoded hit)
  intro z mem
  simp only [SumTree.encode,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at mem
  rcases mem with ((h|h|h)|⟨b,hb,hz⟩)|⟨l,hm,hz⟩
  · exact h ▸ phys
  · exact h ▸ pn _ (by omega)
  · exact h ▸ pn _ (by omega)
  · exact bags b hb z hz
  · obtain ⟨left,right,_⟩ := ht.2.2.2.1 l hm
    simp only [Link.encode,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hz
    rcases hz with (eq|eq|eq|eq)|⟨a,ha,rfl⟩
    · exact eq ▸ ids l hm
    · exact eq ▸ bagId left
    · exact eq ▸ bagId right
    · have size := member_block_length Link.keys hm; exact eq ▸ pn _ (by omega)
    · exact key l hm a ha

private theorem tree_bag_words {n k T} {p : table.carrier n} (w : WordsFit p (SumTree.encode T k)) {b} (hb : b ∈ T.bags) :
    WordsFit p b.encode := fun q hq ↦ w q (bag_encoded hb hq)
private theorem tree_link_id {n k T} {p : table.carrier n} (w : WordsFit p (SumTree.encode T k)) {l} (hl : l ∈ T.links) :
    Query.limit p (l.id:ℚ) = l.id := w _ (link_encoded hl (by simp [Link.encode]))
private theorem tree_phys {n k T} {p : table.carrier n} (w : WordsFit p (SumTree.encode T k)) :
    Query.limit p (k:ℚ) = k := w _ (by simp [SumTree.encode])

private theorem next_bounds {k T} (ht : SumTree.topology T) (hl : T.labelling k) :
    nextBag T ≤ 6*T.bags.length ∧ nextLink T ≤ 6*T.links.length ∧ nextKey T k ≤ k+6*T.occurrences := by
  have b := block_bound (T.bags.map Bag.id) 0
  have l := block_bound (T.links.map Link.id) 0
  have a := block_bound (T.bags.flatMap bagRecord) k
  have size : (T.bags.flatMap bagRecord).length = T.occurrences := by
    simp [List.length_flatMap,bagRecord,SumTree.occurrences]
  simp only [List.length_map] at b l; rw [size] at a
  dsimp [nextBag,nextLink,nextKey,nextBlock]; omega

private theorem split_words {n k O T b} {p : table.carrier n} (pn : NumbersFit p) (S : Site k O T b)
    (w : WordsFit p (T.encode k)) (source : 8*(T.encode k).length+16 < n) (room : (S.tree.encode k).length < n) :
    WordsFit p (S.tree.encode k) := by
  have bounds := next_bounds S.topology S.labels
  have old := Playback.input_room k T
  have phys := occurrences_eq S.topology S.labels
  have inbag := tree_bag_words w S.member
  have name (q) : Query.limit p (newBagId T b q:ℚ) = newBagId T b q := by
    cases q with
    | middle => exact inbag _ (id_encoded ..)
    | left => apply pn; change nextBag T ≤ n; omega
    | right => apply pn; change nextBag T+1 ≤ n; omega
  have key (q) (a : ℕ) (hit : a ∈ (makeLayer T k b q).link.labels) : Query.limit p (a:ℚ) = a := by
    obtain ⟨j,rfl⟩ := (makeLayer T k b q).labels ▸ hit
    apply pn; change nextKey T k+3*sideNum q+j.val ≤ n
    cases q <;> dsimp [sideNum] <;> omega
  apply tree_fits pn S.ht S.hl (tree_phys w) room
  · intro c hc
    rcases (S.bags c).mp hc with ⟨q,hq,rfl⟩ | ⟨mem,_⟩
    · have id : Query.limit p ((S.piece q).id:ℚ) = (S.piece q).id := S.drawing.ids q hq ▸ name q
      have labels (i : Fin (S.piece q).edges) : Query.limit p ((S.piece q).label i:ℚ) = (S.piece q).label i := by
        rcases (S.drawing.keys q hq _).mp ⟨i,rfl⟩ with ⟨ha,_⟩ | ⟨r,_,_,hr⟩
        · exact inbag _ (label_encoded ha)
        · exact key r _ hr
      have size := bag_fits (S.has_piece hq) room
      have edges := (Playback.bag_length (S.piece q)).1
      rcases List.mem_cons.mp hq with rfl | side
      · have rep : ∃ G : Graph 3 (S.piece .middle).edges, (S.piece .middle).rep = .graphic 3 G := by
          rw [S.mid_eq]; exact ⟨_,rfl⟩
        obtain ⟨G,he⟩ := rep
        exact graph_fits pn (Or.inl he) (by omega) (by omega) (by omega) id labels
      · have eq := drawAll_side S.route S.index S.caps S.labels S.member q side
        change S.piece q = (S.caps q side).bag at eq
        obtain ⟨v,H,he,conn,_⟩ := (S.caps q side).display
        rw [eq] at id labels size edges ⊢
        have := connected_vertex_bound conn
        exact graph_fits pn (Or.inr he) (by omega) (by omega) (by omega) id labels
    · exact tree_bag_words w mem
  · intro l hl
    rcases (S.links l).mp hl with ⟨q,_,rfl⟩ | ⟨old,mem,rfl⟩
    · apply pn; change nextLink T+sideNum q ≤ n
      cases q <;> dsimp [sideNum] <;> omega
    · exact tree_link_id (l := old) w mem

private theorem redraw_words {n k O T b} {p : table.carrier n} (pn : NumbersFit p) (B : Common k O T)
    (F : ActiveBag O T b) (hb : b ∈ T.bags) (D : FinalDisplay (T := T) b)
    (w : WordsFit p (T.encode k)) (space : (T.encode k).length < n) :
    WordsFit p ((redrawTree T b (redraw b D.graph D.sign)).encode k) := by
  classical
  let c := redraw b D.graph D.sign
  let U := redrawTree T b c
  obtain ⟨_,common,_,hh⟩ := normalized_display_at B hb F D
  have old := tree_bag_words w hb
  have len (a : Bag) (ia : a ∈ T.bags) : (if a=b then c else a).encode.length = a.encode.length := by
    split <;> rename_i h
    · subst a; obtain ⟨v,H,he,_⟩ := F.frame.graph; simp [c,redraw,Bag.encode,he,IntegerTape.idArray]
    · rfl
  have same : (U.encode k).length = (T.encode k).length := by
    simp only [U,redrawTree,mapBags,SumTree.encode,List.length_append,List.length_map,List.length_flatMap,List.map_map]
    have eq : (T.bags.map (fun a ↦ (if a=b then c else a).encode.length)) = T.bags.map (fun a ↦ a.encode.length) :=
      List.map_congr_left len
    simp only [Function.comp_def,eq]
  apply tree_fits pn common.topology common.labelling (tree_phys w) (same ▸ space)
  · intro a ha
    rcases (hh a).mp ha with rfl | ⟨mem,_⟩
    · have inside := bag_fits hb space
      have bound := (Playback.bag_length b).1
      have v := connected_vertex_bound D.connected
      exact graph_fits pn (b := c) (Or.inr rfl) (by omega) (by change b.edges ≤ n; omega) (by omega)
        (old _ (id_encoded ..)) (fun i ↦ old _ (label_encoded ⟨i,rfl⟩))
    · exact tree_bag_words w mem
  · exact fun _ hl ↦ tree_link_id w hl

private theorem joined_words {n k O T} {p : table.carrier n} (pn : NumbersFit p) (B : Common k O T) (F : Fusion k O T)
    (w : WordsFit p (T.encode k)) (room : (F.tree.encode k).length < n) : WordsFit p (F.tree.encode k) := by
  classical
  have C := F.common B
  have cap := tree_bag_words w F.adjacent.cap
  have mid := tree_bag_words w F.adjacent.mid
  apply tree_fits pn C.topology C.labelling (tree_phys w) room
  · intro a ha
    rcases (fuse_bags B.topology ..).mp ha with rfl | ⟨mem,_⟩
    · have size := bag_fits ha room
      have edge := (Playback.bag_length F.out).1
      have conn : F.G.Connected := (F.robust (F.matched.layer 0)).mono (subset_univ _)
      have v := connected_vertex_bound conn
      change 4+2*F.mid.edges+_ ≤ _ at edge
      apply graph_fits pn (b := F.out) (Or.inl rfl) (by omega) (by change F.mid.edges ≤ n; omega) (by omega) (mid _ (id_encoded ..))
      intro i
      have hit : F.out.label i ∈ F.out.labels := ⟨i,rfl⟩
      rw [F.matched.boundary] at hit
      rcases hit.1 with h | h
      · exact cap _ (label_encoded h)
      · exact mid _ (label_encoded h)
    · exact tree_bag_words w mem
  · intro l mem
    obtain ⟨j,hj,_,rfl⟩ := (fuse_links B.topology ..).mp mem
    exact tree_link_id (l := j) w hj

/-- Reconstructing a prefix keeps the already clipped state fixed after the
requested time. This allows a column query to inspect any checkpoint. -/
private theorem clip_twice {n} (p : table.carrier n) (v : ℚ) :
    Query.limit p (Query.limit p v) = Query.limit p v := by
  classical
  unfold Query.limit; split <;> rename_i h
  · simp [h]
  · split <;> rfl

private noncomputable def atStage {X} (palette base : Table X) (update : Table (X ×ₚ (natural ×ₚ table))) :
    Table (X ×ₚ natural) :=
  let old := snd ⊚ snd
  let k := fst ⊚ snd
  let hh := snd ⊚ fst
  let src := fst ⊚ fst
  let next := update ⊚ pair src snd
  iterate (palette ⊚ fst) (base ⊚ fst) (tableMux.branch (less k hh) next old)

private theorem atStage_spec {X} (palette base : Table X) (update : Table (X ×ₚ (natural ×ₚ table)))
    {n} (x : X.carrier n) (k : ℕ) (bd : k ≤ n) :
    (atStage palette base update).get (x,k) = stages palette base update x k := by
  let p := palette ⊚ (fst : Map (X ×ₚ natural) X)
  let b := base ⊚ (fst : Map (X ×ₚ natural) X)
  let test : Test ((X ×ₚ natural) ×ₚ (natural ×ₚ table)) := less (fst ⊚ snd) (snd ⊚ fst)
  let new_ : Table ((X ×ₚ natural) ×ₚ (natural ×ₚ table)) := update ⊚ pair (fst ⊚ fst) snd
  let old : Table ((X ×ₚ natural) ×ₚ (natural ×ₚ table)) := snd ⊚ snd
  let u := tableMux.branch test new_ old
  have limit_ (t) (i j : Fin n) : Query.limit (palette.get x) (stages palette base update x t i j) =
      stages palette base update x t i j := by cases t <;> exact clip_twice _ _
  have eq (t : ℕ) : stages p b u (x,k) t = stages palette base update x (min t k) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let z := stages p b u (x,k) t
      by_cases hit : t < k
      · have go := tableMux.yes test new_ old ((x,k),t,z) hit
        rw [min_eq_left (by omega : t+1 ≤ k)]
        rw [min_eq_left hit.le] at ih
        ext i j
        change Query.limit (palette.get x) (u.get ((x,k),t,z) i j) = _
        rw [show u.get ((x,k),t,z) = update.get (x,t,z) from go,show z = _ from ih]
        rfl
      · have stop := tableMux.no test new_ old ((x,k),t,z) hit
        rw [min_eq_right (by omega : k ≤ t+1)]
        rw [min_eq_right (by omega : k ≤ t)] at ih
        ext i j
        change Query.limit (palette.get x) (u.get ((x,k),t,z) i j) = _
        rw [show u.get ((x,k),t,z) = z from stop,show z = _ from ih,limit_]
  exact (eq n).trans (by rw [min_eq_right bd])

private def Vec.values {X Y n} (v : Vec X Y) (x : X.carrier n) :=
  List.ofFn (fun i : Fin (v.len.get x) ↦ v.item.get (x,i.val))

private theorem Vec.self_shows {X Y n} (v : Vec X Y) (x : X.carrier n) (fit : v.len.get x < n) :
    v.Shows x (·=·) (v.values x) := by
  refine ⟨by simpa [Vec.values],by simp [Vec.values],fun i ↦ ?_⟩
  simp [Vec.values]

private theorem Vec.values_eq {X Y n v x ys} (h : @Vec.Shows X Y n v x (Y.carrier n) (·=·) ys) :
    v.values x = ys := by
  apply List.ext_getElem (by simp [Vec.values,h.length])
  intro i hi he; simpa [Vec.values] using h.at_ ⟨i,he⟩

private theorem Vec.values_append {X Y n} (a b : Vec X Y) (m : Mux Y) (x : X.carrier n)
    (bd : a.len.get x+b.len.get x<n) : (a.append m b).values x = a.values x ++ b.values x := by
  have al : a.len.get x < n := (Nat.le_add_right ..).trans_lt bd
  have bl : b.len.get x < n := (Nat.le_add_left ..).trans_lt bd
  apply Vec.values_eq ((a.self_shows x al).append m (b.self_shows x bl) _)
  simpa [Vec.values]

private theorem Vec.values_erase {X Y n} (a : Vec X Y) (read : Map Y rational) (id : Rat X) (x : X.carrier n)
    (bd : a.len.get x < n) (room : 1 < n) :
    (eraseId a read id).values x = (a.values x).filter (fun w ↦ decide (read.get w ≠ id.get x)) := by
  apply Vec.values_eq ((a.self_shows x bd).select _ _ _ room)
  intro i
  simp [Vec.values,neg,eq,Map.comp,fst]

private def onFlag {n} (w : BagItem.carrier n) := w.2.2 == 1
private def Scene.activeN {X n} (S : Scene X) (x : X.carrier n) := (S.bags.values x).countP onFlag
private noncomputable def Scene.activeTest {X} (S : Scene X) : Test (X ×ₚ natural) :=
  within S.bags.len (same (snd ⊚ snd ⊚ S.bags.item) (num 1))
private noncomputable def Scene.smallTest {X} (S : Scene X) : Test (X ×ₚ natural) :=
  within S.bags.len (both (same (snd ⊚ snd ⊚ S.bags.item) (num 2)) (less (rawEdges ⊚ fst ⊚ S.bags.item) (num 7)))
private noncomputable def Scene.action {X} (S : Scene X) := either (any S.activeTest) (any S.smallTest)

private theorem active_pos {X n} (S : Scene X) (x : X.carrier n) (room : S.bags.len.get x ≤ n) :
    (any S.activeTest).get x ↔ 0 < S.activeN x := by
  classical
  change (∃ i : Fin n, i.val < S.bags.len.get x ∧ (S.bags.item.get (x,i.val)).2.2 = 1) ↔ _
  simp only [Scene.activeN,List.countP_pos_iff,Vec.values,List.mem_ofFn,onFlag,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,on⟩; exact ⟨_,⟨⟨i.val,hi⟩,rfl⟩,on⟩
  · rintro ⟨_,⟨i,rfl⟩,on⟩; exact ⟨pad room i,i.isLt,on⟩

private theorem active_bound {X n S x k O T} (sc : @Scene.Shows X n S x k O T) :
    S.activeN x ≤ T.bags.length := by
  have h : (S.bags.values x).countP onFlag ≤ (S.bags.values x).length := List.countP_le_length
  simpa only [Scene.activeN,Vec.values,List.length_ofFn,sc.bags.length] using h

private theorem count_filtered {α} (f g : α → Bool) (xs : List α) :
    (xs.filter g).countP f ≤ xs.countP f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases ha : g a <;> cases hb : f a <;> simp [ha,hb] <;> omega

private theorem count_replaced {α} (p f : α → Bool) (v : α) (off : f v = false) (xs : List α)
    (hit : ∃ z ∈ xs, p z = true ∧ f z = true) :
    ((xs.map fun z ↦ if p z then v else z).countP f) < xs.countP f := by
  have le (ys : List α) : ((ys.map fun z ↦ if p z then v else z).countP f) ≤ ys.countP f := by
    induction ys with
    | nil => rfl
    | cons a ys ih => cases ha : p a <;> cases hb : f a <;> simp [ha,hb,off,-List.countP_map] <;> omega
  induction xs with
  | nil => simp at hit
  | cons a xs ih =>
    obtain ⟨z,hm,hp,hf⟩ := hit
    rcases List.mem_cons.mp hm with rfl | hm
    · have := le xs; simp [hp,hf,off,-List.countP_map]; omega
    · have lt := ih ⟨z,hm,hp,hf⟩
      cases ha : p a <;> cases hb : f a <;> simp [ha,hb,off,-List.countP_map] <;> omega

private theorem append_filter_count {X Y n} (v a : Vec X Y) (m : Mux Y) (read : Map Y rational)
    (id : Rat X) (x : X.carrier n) (f : Y.carrier n → Bool) (k : ℕ)
    (vr : v.len.get x<n) (small : 1<n) (bound : a.len.get x ≤ k)
    (room : a.len.get x + (eraseId v read id).len.get x < n) :
    ((a.append m (eraseId v read id)).values x).countP f ≤ (v.values x).countP f + k := by
  rw [Vec.values_append a _ m x room,List.countP_append,Vec.values_erase v read id x vr small]
  have left : (a.values x).countP f ≤ k := List.countP_le_length.trans (by simpa only [Vec.values,List.length_ofFn] using bound)
  have right := count_filtered f (fun w ↦ decide (read.get w ≠ id.get x)) (v.values x)
  exact (Nat.add_le_add left right).trans_eq (Nat.add_comm ..)

private theorem pieces_length {X Y n} (m : Mux Y) (p : Test X) (a b c : Map X Y) (x : X.carrier n) :
    ((Vec.single a).append m (twoSides m p b c)).len.get x ≤ 3 := by
  simp only [Vec.single,Vec.append,twoSides,Vec.branch,cond,add,num]
  split <;> omega

private theorem split_active_bound {X n S x k O T} (scene : @Scene.Shows X n S x k O T)
    (J : SplitData X) {F : SumTree} (next : (splitScene S J).Shows x k O F) (room : 3 < n) :
    (splitScene S J).activeN x ≤ S.activeN x+3 := by
  have bd : (splitScene S J).bags.len.get x<n := next.bags.length.trans_lt next.bags.room
  have lim : J.pieces.len.get x ≤ 3 := pieces_length itemMux J.ports.two J.middle (J.arm .left) (J.arm .right) x
  exact append_filter_count S.bags J.pieces itemMux (rawId ⊚ fst) (rawId ⊚ J.bag) x onFlag 3
    (scene.bags.length.trans_lt scene.bags.room) ((by decide : (1:ℕ)<3).trans room) lim bd

private theorem display_active_lt {X n S x k O T} (sc : @Scene.Shows X n S x k O T)
    (J : SplitData X) (i : Fin T.bags.length) (id : rawId.get (J.bag.get x) = (T.bags[i.val].id:ℚ))
    (on : (S.bags.item.get (x,i.val)).2.2=1) : (displayScene S J).activeN x < S.activeN x := by
  classical
  let flag (w : BagItem.carrier n) := decide (rawId.get w.1 = rawId.get (J.bag.get x))
  let repl : BagItem.carrier n := ((displayWords J).pack.get x,emptyTable.get (n := n) x,2)
  let f (w : BagItem.carrier n) := if flag w then repl else w
  let v := (displayScene S J).bags
  have eq : v.values x = (S.bags.values x).map f := by
    apply List.ext_getElem (by simp [v,Scene.rawBags,displayScene,Vec.values])
    intro j hj hk
    let w := S.bags.item.get (x,j)
    let test := eq (rawId ⊚ fst ⊚ S.bags.item) (rawId ⊚ J.bag ⊚ fst)
    let item := pair (displayWords J).pack (pair (emptyTable (X := X)) (num 2))
    simp only [Vec.values,List.getElem_ofFn,List.getElem_map]
    change (itemMux.branch test (item ⊚ fst) S.bags.item).get (x,j) = f w
    by_cases hit : rawId.get w.1 = rawId.get (J.bag.get x)
    · rw [itemMux.yes _ _ _ _ hit]; simp [f,flag,hit,repl,item,Map.comp,pair,fst,num]
    · rw [itemMux.no _ _ _ _ hit]; simp [f,flag,hit,w]
  change (v.values x).countP onFlag < _
  rw [eq]
  apply count_replaced flag onFlag repl rfl
  let j : Fin (S.bags.len.get x) := ⟨i.val,lt_of_lt_of_eq i.isLt sc.bags.length.symm⟩
  have name : rawId.get (S.bags.item.get (x,i.val)).1 = (T.bags[i.val].id:ℚ) := (Raw.bag (sc.bags.at_ i).1).id
  exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,decide_eq_true (name.trans id.symm),by simpa only [onFlag,beq_iff_eq] using on⟩

private theorem joined_active_zero {X n S x k O T} (scene : @Scene.Shows X n S x k O T)
    (J : JoinData X) {F : Fusion k O T} (h : J.Input x F) (B : Common k O T) (space : (F.tree.encode k).length < n)
    (zero : S.activeN x = 0) : (joinedScene S J).activeN x = 0 := by
  let read : Map BagItem rational := rawId ⊚ fst
  let cap := rawId ⊚ J.cap
  let mid := rawId ⊚ J.mid
  let first_ := eraseId S.bags read cap
  let r := eraseId first_ read mid
  let out := pair J.words.pack (pair (emptyTable (X := X)) (num 3))
  have next := joinedScene_spec scene h B space
  have bound : (Vec.single out).len.get x+r.len.get x<n := by exact lt_of_eq_of_lt next.bags.length next.bags.room
  have room : 1 < n := by have := h.cap.2.room; have := (Playback.bag_length F.cap).1; omega
  have a := Vec.values_erase S.bags read cap x (scene.bags.length ▸ scene.bags.room) room
  have firstSize : first_.len.get x ≤ S.bags.len.get x := by
    have h := List.length_filter_le (fun w ↦ decide (read.get w ≠ cap.get x)) (S.bags.values x)
    rw [← a] at h; simpa only [Vec.values,List.length_ofFn] using h
  have b := Vec.values_erase first_ read mid x (firstSize.trans_lt (scene.bags.length ▸ scene.bags.room)) room
  change (((Vec.single out).append itemMux r).values x).countP onFlag = 0
  rw [Vec.values_append _ _ _ _ bound,List.countP_append,show r.values x = _ from b]
  have old := count_filtered onFlag (fun w ↦ decide (read.get w ≠ cap.get x)) (S.bags.values x)
  have rem := count_filtered onFlag (fun w ↦ decide (read.get w ≠ mid.get x)) (first_.values x)
  rw [← a] at old
  have one : ((Vec.single out).values x).countP onFlag = 0 := by
    simp [Vec.values,Vec.single,out,num,onFlag,Map.comp,fst,pair]
  change (S.bags.values x).countP onFlag = 0 at zero
  rw [one,Nat.zero_add]; exact Nat.eq_zero_of_le_zero (rem.trans (old.trans_eq zero))

private theorem pending_redraw {O T b c} (id : Bag.id c = b.id) (co : b.isCographic = c.isCographic) :
    pending O (redrawTree T b c) ⊆ pending O T := by
  classical
  rintro z ⟨l,hl,hid,old,arity,a,ha,cog,he⟩
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp ha
  by_cases same : x=b
  · subst x; change (if b=b then c else b) = a at eq
    rw [if_pos rfl] at eq
    exact ⟨l,hl,hid,old,arity,b,hx,co.trans (eq ▸ cog),id.symm.trans (eq ▸ he)⟩
  · change (if x=b then c else x) = a at eq
    rw [if_neg same] at eq; exact ⟨l,hl,hid,old,arity,x,hx,eq ▸ cog,eq ▸ he⟩

private theorem ClipOf.flags {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) (pn : NumbersFit p)
    {k O T} (sc : Scene.Shows S x k O T) (space : 8*(T.encode k).length+16<n) (i : Fin T.bags.length) :
    ((GroupOptimization.StarRefinement.Calc.unpack M).bags.item.get (y,i.val)).2.2 = (S.bags.item.get (x,i.val)).2.2 := by
  have src := Playback.input_room k T
  let flag := (S.bags.item.get (x,i.val)).2.2
  have small : flag ≤ 3 := by
    rcases (sc.bags.at_ i).2 with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> dsimp [flag] <;> rw [e] <;> omega
  have row : 1+8*i.val+7<n := by have := i.isLt; omega
  have fit : flag < n := small.trans_lt (by omega : 3 < n)
  exact h.meta (col := 0) pn row (by omega : 0<n) fit (by
    simp [Scene.payload,choose,same,num,Map.comp,pair,fst,snd,rat,flag])

private theorem ClipOf.active {X Y n M y p S x} (h : @ClipOf X Y n M y p S x) (pn : NumbersFit p)
    {k O T} (sc : Scene.Shows S x k O T) (words : WordsFit p (T.encode k)) (space : 8*(T.encode k).length+16<n) :
    (GroupOptimization.StarRefinement.Calc.unpack M).activeN y = S.activeN x := by
  have next := h.unpack pn sc words space
  have eq : ((GroupOptimization.StarRefinement.Calc.unpack M).bags.values y).map onFlag = (S.bags.values x).map onFlag := by
    apply List.ext_getElem (by simp [Vec.values,sc.bags.length,next.bags.length])
    intro i hi he
    have bound : i < T.bags.length := by simpa [Vec.values,sc.bags.length] using he
    simp only [List.getElem_map,Vec.values,List.getElem_ofFn,onFlag,h.flags pn sc space ⟨i,bound⟩]
  have counts := congrArg (List.countP (id : Bool → Bool)) eq
  simpa only [List.countP_map,Function.id_comp,Scene.activeN] using counts

private noncomputable def desk : Scene table := unpack (.id table)
private noncomputable def Scene.selectedCut (L : Scene table) := L.toSplit (first L.activeTest)
private noncomputable def Scene.selectedJoin (L : Scene table) :=
  L.toJoin (L.rawBags.entry (first L.smallTest))
private noncomputable def Scene.advance (L : Scene table) : Table table :=
  tableMux.branch (any L.activeTest)
    (tableMux.branch (any L.selectedCut.ports.bad) (splitScene L L.selectedCut).archive (displayScene L L.selectedCut).archive)
    (tableMux.branch (any L.smallTest) (joinedScene L L.selectedJoin).archive (.id table))
private noncomputable def advance : Table table := desk.advance
private noncomputable def start : Table Raw := (initialScene rawRead).archive
private noncomputable def update : Table (Raw ×ₚ (natural ×ₚ table)) := advance ⊚ snd ⊚ snd
private noncomputable def snapshot := atStage wordPalette start update
private noncomputable def orbitRaw (p base : Table Raw) (step : Table table) (xs : List ℚ) (j : ℕ) :=
  stages p base (step ⊚ snd ⊚ snd) (rawInput xs) j

local notation "state" => orbitRaw wordPalette start advance

private theorem snapshot_get (xs : List ℚ) (j : ℕ) (bound : j ≤ Query.span xs) :
    snapshot.get (rawInput xs,j) = state xs j := by
  unfold snapshot orbitRaw update
  exact @atStage_spec Raw wordPalette start (advance ⊚ snd ⊚ snd) (Query.span xs) (rawInput xs) j bound

private theorem initial_clip (xs : List ℚ) :
    ClipOf (.id table) (state xs 0) (wordPalette.get (rawInput xs)) (initialScene rawRead) (rawInput xs) :=
  fun _ _ ↦ rfl

private theorem orbit_cell (p base : Table Raw) (step : Table table) (xs : List ℚ) (j : ℕ)
    (a b : Fin (Query.span xs)) : orbitRaw p base step xs (j+1) a b =
      Query.limit (p.get (rawInput xs)) (step.get (orbitRaw p base step xs j) a b) := rfl

private theorem orbit_clip (p base : Table Raw) (step : Table table) (xs : List ℚ) (j : ℕ) (S : Scene table)
    (eq : step.get (orbitRaw p base step xs j) = S.archive.get (orbitRaw p base step xs j)) :
    ClipOf (.id table) (orbitRaw p base step xs (j+1)) (p.get (rawInput xs)) S (orbitRaw p base step xs j) := by
  intro a b
  exact (orbit_cell p base step xs j a b).trans (congrArg (fun m : table.carrier (Query.span xs) ↦
    Query.limit (p.get (rawInput xs)) (m a b)) eq)

private theorem split_advance (L : Scene table) {n} {s : table.carrier n} (active : (any L.activeTest).get s)
    (bad : (any L.selectedCut.ports.bad).get s) : L.advance.get s = (splitScene L L.selectedCut).archive.get s :=
  (tableMux.yes _ _ _ s active).trans (tableMux.yes _ _ _ s bad)

private theorem display_advance (L : Scene table) {n} {s : table.carrier n} (active : (any L.activeTest).get s)
    (ready : ¬ (any L.selectedCut.ports.bad).get s) : L.advance.get s = (displayScene L L.selectedCut).archive.get s :=
  (tableMux.yes _ _ _ s active).trans (tableMux.no _ _ _ s ready)

private theorem join_advance (L : Scene table) {n} {s : table.carrier n} (off : ¬ (any L.activeTest).get s)
    (small : (any L.smallTest).get s) : L.advance.get s = (joinedScene L L.selectedJoin).archive.get s :=
  (tableMux.no _ _ _ s off).trans (tableMux.yes _ _ _ s small)

private theorem route_space {k O xs T s} (r : Playback.Route k O xs T s) (ht : O.topology) (hl : O.labelling k)
    (credit : s ≤ O.triangleIncidences) : 8*(T.encode k).length+16 < Query.span (O.encode k) := by
  let N := (O.encode k).length
  have orig := Playback.input_room k O
  have a : O.bags.length ≤ N := by dsimp [N]; omega
  have b : O.links.length ≤ N := by dsimp [N]; omega
  have t := credit.trans ((Playback.incidence_le O).trans (Nat.mul_le_mul a b))
  have bd : (T.encode k).length ≤ 2*N+70*s := r.record_bound ht hl
  have wide := Query.span_long (O.encode k)
  have nice : 8*(2*N+70*(N*N))+16 ≤ 1080*(1+N)^4 := by ring_nf; omega
  exact lt_of_le_of_lt (by omega : 8*(T.encode k).length+16 ≤ 1080*(1+N)^4) wide

private theorem route_zero {k O xs T s} (r : Playback.Route k O xs T s) (zero : O.triangleIncidences = 0)
    (none : s = 0) : T = O := by
  induction r with
  | start => rfl
  | split r step ih => omega
  | @display xs T U s r step ih =>
    obtain rfl := ih none
    obtain ⟨b,c,marked,_,patch⟩ := step
    obtain ⟨rest,old,_⟩ := patch.2.2.1
    exact (unmarked_of_zero zero (old.mem_iff.mpr (by simp)) marked).elim
  | @absorb xs T U s r step ih =>
    obtain rfl := ih none
    obtain ⟨b,m,c,l,fresh,_,_,_,_,patch⟩ := step
    obtain ⟨ls,ks,old,_,_⟩ := patch.2.2.2.1
    exact (fresh (List.mem_map_of_mem (old.mem_iff.mpr (by simp : l ∈ [l]++ls)))).elim

private theorem final_at_rest {k O T n} {y : table.carrier n} (sc : desk.Shows y k O T)
    (C : Common k O T) (halt : ¬ desk.action.get y) : T.proper k ∧ StarOutput O T := by
  apply final_output C
  intro b hb
  obtain ⟨j,bound,rfl⟩ := List.mem_iff_getElem.mp hb
  let i : Fin T.bags.length := ⟨j,bound⟩
  let z := pad sc.bags.room.le i
  have mem : j < desk.bags.len.get y := sc.bags.length ▸ bound
  obtain ⟨raw,st⟩ := sc.bags.at_ i
  rcases st with ⟨_,fix⟩|⟨on,_⟩|⟨fin,bag⟩|⟨_,mid⟩
  · exact .inl fix
  · exact (halt (.inl ⟨z,mem,on⟩)).elim
  · refine .inr (.inr ⟨bag,?_⟩)
    by_contra! sm
    have edge : rawEdges.get (desk.bags.item.get (y,j)).1 = T.bags[j].edges := (Raw.bag raw).edge
    exact halt (.inr ⟨z,mem,fin,by change rawEdges.get (desk.bags.item.get (y,j)).1 < 7; rw [edge]; omega⟩)
  · exact .inr (.inl mid)

private def credit (O T : SumTree) (splits now : ℕ) : Prop :=
  splits ≤ O.triangleIncidences ∧ (0 < now → splits+(pending O T).ncard ≤ O.triangleIncidences)

private def remaining (O T : SumTree) (splits now : ℕ) :=
  6*(O.triangleIncidences-splits)+now+T.bags.length

private structure RunState (k : ℕ) (O : SumTree) (xs : List SumTree) (T : SumTree) (s : ℕ) : Prop where
  route : Playback.Route k O xs T s
  common : Common k O T
  showTree : desk.Shows (state (O.encode k) xs.length) k O T
  words : WordsFit (wordPalette.get (rawInput (O.encode k))) (T.encode k)
  budget : credit O T s (desk.activeN (state (O.encode k) xs.length))

private noncomputable def weight (k : ℕ) (O : SumTree) (xs : List SumTree) (T : SumTree) (s : ℕ) :=
  remaining O T s (desk.activeN (state (O.encode k) xs.length))

private theorem start_run {k O} (hp : O.proper k) (hi : O.inputPromise) : RunState k O [] O 0 := by
  let input := O.encode k
  have room := route_space (Playback.Route.start (n := k) (O := O)) hp.1 hp.2.1 (Nat.zero_le _)
  have sc := initialScene_spec (rawBlock input).tree (by change 4 < Query.span (O.encode k); omega) hp hi
  have w := palette_input input
  have read := (initial_clip input).unpack (palette_numbers input) sc w room
  exact ⟨.start,(initial_splitting hp hi).toCommon,read,w,Nat.zero_le _,fun _ ↦ by
    simpa using (pending_bound O O hp.1).2⟩

private theorem split_growth {k T U} (step : Split k T U) : U.bags.length ≤ T.bags.length+2 := by
  obtain ⟨b,m,arms,K,A,_,_,_,mode,_,hp⟩ := step
  have eq := (patch_account hp).1
  rcases mode with ⟨_,_,a,d,rfl,_⟩|⟨_,_,d,rfl,_⟩ <;> simp at eq <;> omega

private def Progress (k : ℕ) (O : SumTree) (xs : List SumTree) (T : SumTree) (s : ℕ) :=
  ∃ U t, RunState k O (xs++[U]) U t ∧ weight k O (xs++[U]) U t < weight k O xs T s

private theorem commit_step {k O xs T s} {S : Scene table} {U t} (ho : O.proper k)
    (rt : Playback.Route k O (xs++[U]) U t) (C : Common k O U)
    (eq : advance.get (state (O.encode k) xs.length) = S.archive.get (state (O.encode k) xs.length))
    (shown : S.Shows (state (O.encode k) xs.length) k O U)
    (fits : WordsFit (wordPalette.get (rawInput (O.encode k))) (U.encode k))
    (bud : credit O U t (S.activeN (state (O.encode k) xs.length)))
    (dec : remaining O U t (S.activeN (state (O.encode k) xs.length)) < weight k O xs T s) :
    Progress k O xs T s := by
  have space := route_space rt ho.1 ho.2.1 bud.1
  have clip := orbit_clip wordPalette start advance (O.encode k) xs.length S eq
  have pn := palette_numbers (O.encode k)
  have hs : desk.Shows (state (O.encode k) (xs.length+1)) k O U := clip.unpack pn shown fits space
  have hc : desk.activeN (state (O.encode k) (xs.length+1)) = S.activeN (state (O.encode k) xs.length) :=
    clip.active pn shown fits space
  have len : (xs++[U]).length = xs.length+1 := by simp
  refine ⟨U,t,⟨rt,C,?_,fits,?_⟩,?_⟩
  · rw [len]; exact hs
  · rw [len,hc]; exact bud
  · unfold weight; rw [len,hc]; exact dec

private theorem Scene.Shows.chooseActive {X n S y k O T} (sc : @Scene.Shows X n S y k O T)
    (go : (any S.activeTest).get y) (room : T.occurrences<n) :
    ∃ (i : Fin T.bags.length) (F : ActiveBag O T T.bags[i.val]), (S.bags.item.get (y,i.val)).2.2=1 ∧
      rawId.get ((S.toSplit (first S.activeTest)).bag.get y) = (T.bags[i.val].id:ℚ) ∧
      (S.toSplit (first S.activeTest)).Input y k T F.frame.core := by
  obtain ⟨j,ej,hit⟩ := selected_spec S.activeTest y go
  have bound : j.val < S.bags.len.get y := hit.1
  let i : Fin T.bags.length := ⟨j.val,bound.trans_eq sc.bags.length⟩
  have on : (S.bags.item.get (y,i.val)).2.2=1 := hit.2
  obtain ⟨F,work⟩ := sc.split_input (i := i) (pick := first S.activeTest) ej on room
  refine ⟨i,F,on,?_,work⟩
  change rawId.get (S.bags.item.get (y,(first S.activeTest).get y)).1 = _
  rw [ej]; exact (Raw.bag (b := T.bags[i.val]) (sc.bags.at_ i).1).id

private theorem Scene.Shows.chooseFusion {X n S y k O T} (sc : @Scene.Shows X n S y k O T)
    (go : (any S.smallTest).get y) (C : Common k O T) :
    ∃ F : Fusion k O T, (S.toJoin (S.rawBags.entry (first S.smallTest))).Input y F := by
  obtain ⟨j,ej,hit⟩ := selected_spec S.smallTest y go
  have bound : j.val < S.bags.len.get y := hit.1
  let i : Fin T.bags.length := ⟨j.val,bound.trans_eq sc.bags.length⟩
  let b := T.bags[i.val]
  have raw := (sc.bags.at_ i).1
  have flag : (S.bags.item.get (y,i.val)).2.2=2 := hit.2.1
  have lt : rawEdges.get (S.bags.item.get (y,i.val)).1 < 7 := hit.2.2
  have edge : rawEdges.get (S.bags.item.get (y,i.val)).1 = b.edges := (Raw.bag raw).edge
  have final : FinalCog O T b := by
    rcases (sc.bags.at_ i).2 with ⟨eq,_⟩|⟨eq,_⟩|⟨_,fin⟩|⟨eq,_⟩
    · exact ((by decide : (2:ℕ)≠0) (flag.symm.trans eq)).elim
    · exact ((by decide : (2:ℕ)≠1) (flag.symm.trans eq)).elim
    · exact fin
    · exact ((by decide : (2:ℕ)≠3) (flag.symm.trans eq)).elim
  obtain ⟨F,cap⟩ := fusion_exists C (show b ∈ T.bags from List.getElem_mem ..) final (edge ▸ Nat.le_of_lt_succ lt)
  refine ⟨F,sc.join_input (cap := S.rawBags.entry (first S.smallTest)) ?_ C⟩
  change Raw.shows (S.rawBags.item.get (y,(first S.smallTest).get y)) F.cap.encode
  rw [ej,cap]; exact raw

private theorem archive_room {n m : ℕ} (h : 8*m+16 < n) : m < n ∧ 3 < n := by omega

private theorem occurrences_fit {k T n} (h : (SumTree.encode T k).length < n) : T.occurrences < n := by
  have := Playback.input_room k T; omega

private theorem split_credit {s t p q : ℕ} (h : s+p ≤ t) (smaller : q<p) :
    s+1 ≤ t ∧ s+1+q ≤ t := by omega

private theorem split_potential {t s a a' b b' : ℕ} (left : s+1 ≤ t) (active : a' ≤ a+3) (bags : b' ≤ b+2) :
    6*(t-(s+1))+a'+b' < 6*(t-s)+a+b := by omega

private theorem display_potential {v a a' b b' : ℕ} (active : a'<a) (bags : b'=b) : v+a'+b' < v+a+b := by omega

private theorem fusion_potential {v a a' b b' : ℕ} (off : a=0) (off' : a'=0) (bags : b'<b) :
    v+a'+b' < v+a+b := by omega

private def NextScene {k : ℕ} {O : SumTree} {xs : List SumTree} {T : SumTree} {s : ℕ} (L : Scene table) (y : table.carrier (Query.span (O.encode k))) :=
  ∃ (U : SumTree) (t : ℕ) (Z : Scene table), Playback.Route k O (xs++[U]) U t ∧ Common k O U ∧ L.advance.get y = Z.archive.get y ∧
    Z.Shows y k O U ∧ WordsFit (wordPalette.get (rawInput (O.encode k))) (U.encode k) ∧ credit O U t (Z.activeN y) ∧
    remaining O U t (Z.activeN y) < remaining O T s (L.activeN y)

set_option maxHeartbeats 1200000 in
private theorem next_scene {k : ℕ} {O T : SumTree} {xs : List SumTree} {s : ℕ} {L : Scene table} {y : table.carrier (Query.span (O.encode k))}
    (route : Playback.Route k O xs T s) (sc : L.Shows y k O T) (C : Common k O T) (ho : O.proper k)
    (words : WordsFit (wordPalette.get (rawInput (O.encode k))) (T.encode k))
    (budget : credit O T s (L.activeN y)) (act : L.action.get y) :
    NextScene (k := k) (O := O) (xs := xs) (s := s) (T := T) L y := by
  classical
  let input := O.encode k
  have pn := palette_numbers input
  have source := route_space route ho.1 ho.2.1 budget.1
  have source' : (T.encode k).length < Query.span input := (archive_room source).1
  have width : L.bags.len.get y ≤ Query.span input := sc.bags.length.trans_le sc.bags.room.le
  by_cases active : (any L.activeTest).get y
  · obtain ⟨i,F,on,name,hJ⟩ := sc.chooseActive active (occurrences_fit source')
    let b := T.bags[i.val]
    have hb : b ∈ T.bags := List.getElem_mem ..
    have J : L.selectedCut.Input y k T F.frame.core := hJ
    have pos := (active_pos L y width).mp active
    have pi := budget.2 pos
    by_cases bad : (any L.selectedCut.ports.bad).get y
    · obtain ⟨P,two,shore⟩ := J.ports.plan F.frame C.topology bad
      let S := P.site F.frame hb C.topology C.labelling C.arity
      have drop := S.decreases C.oldIds
      have rt := route.split S.split
      obtain ⟨lim,bank⟩ := split_credit pi drop
      have space := route_space rt ho.1 ho.2.1 lim
      have size : (S.tree.encode k).length < Query.span input := (archive_room space).1
      have shown := splitScene_spec (B := F.frame) (J := L.selectedCut) sc J P hb C two shore size
      have a := split_active_bound sc L.selectedCut shown (archive_room space).2
      have g := split_growth S.split
      refine ⟨S.tree,s+1,splitScene L L.selectedCut,rt,S.common C,split_advance L active bad,shown,
        split_words pn S words source size,?_,?_⟩
      · exact ⟨lim,fun _ ↦ bank⟩
      · exact split_potential lim a g
    · have ready := J.ports.ready F.frame.models bad
      obtain ⟨D,step,common,shown⟩ := displayScene_spec (F := F) (J := L.selectedCut) sc J hb C ready
      let c := redraw b D.graph D.sign
      let U := redrawTree T b c
      have a := display_active_lt sc L.selectedCut i name on
      have len : U.bags.length = T.bags.length := by simp [U,redrawTree,mapBags]
      have co : b.isCographic = c.isCographic := F.frame.models.1
      have inc : (pending O U).ncard ≤ (pending O T).ncard :=
        Set.ncard_le_ncard (pending_redraw (b := b) (c := c) rfl co)
          (Set.Finite.subset (Finset.finite_toSet _) (pending_bound O T C.topology).1)
      refine ⟨U,s,displayScene L L.selectedCut,route.display step,common,display_advance L active bad,shown,
        redraw_words pn C F hb D words source',?_,?_⟩
      · exact ⟨budget.1,fun _ ↦ (Nat.add_le_add_left inc s).trans pi⟩
      · exact display_potential (v := 6*(O.triangleIncidences-s)) a len
  · have small : (any L.smallTest).get y := act.resolve_left active
    have zero : L.activeN y = 0 := Nat.eq_zero_of_not_pos (mt (active_pos L y width).mpr active)
    obtain ⟨F,hJ⟩ := sc.chooseFusion small C
    have J : L.selectedJoin.Input y F := hJ
    have rt := route.absorb (F.absorb C)
    have space := route_space rt ho.1 ho.2.1 budget.1
    have size : (F.tree.encode k).length < Query.span input := (archive_room space).1
    have shown := joinedScene_spec sc J C size
    have zero' := joined_active_zero sc L.selectedJoin J C size zero
    have less := F.decreases C
    refine ⟨F.tree,s,joinedScene L L.selectedJoin,rt,F.common C,join_advance L active small,shown,
      joined_words pn C F words size,?_,?_⟩
    · exact ⟨budget.1,fun pos ↦ (Nat.lt_irrefl 0 (pos.trans_eq zero')).elim⟩
    · exact fusion_potential (v := 6*(O.triangleIncidences-s)) zero zero' less

private theorem run_progress {k O xs T s} (h : RunState k O xs T s) (ho : O.proper k)
    (act : desk.action.get (state (O.encode k) xs.length)) : Progress k O xs T s := by
  obtain ⟨U,t,Z,rt,C,eq,shown,w,bud,dec⟩ := next_scene h.route h.showTree h.common ho h.words h.budget act
  exact commit_step (T := T) (s := s) (S := Z) ho rt C eq shown w bud dec

private def Trace (k : ℕ) (O : SumTree) (xs : List SumTree) :=
  ∀ i : Fin xs.length, desk.action.get (state (O.encode k) i.val) ∧
    desk.Shows (state (O.encode k) (i.val+1)) k O xs[i.val]

private theorem Trace.snoc {k O xs U} (h : Trace k O xs) (act : desk.action.get (state (O.encode k) xs.length))
    (sc : desk.Shows (state (O.encode k) (xs++[U]).length) k O U) : Trace k O (xs++[U]) := by
  intro i
  by_cases lt : i.val < xs.length
  · rw [List.getElem_append_left lt]; exact h ⟨i.val,lt⟩
  · have bd := i.isLt
    simp only [List.length_append,List.length_singleton] at bd
    have eq : i.val = xs.length := by omega
    rw [List.getElem_append_right (by omega : xs.length ≤ i.val)]
    simpa only [eq,Nat.sub_self,List.getElem_cons_zero,List.length_append,List.length_singleton] using And.intro act sc

private theorem finish_run {k O xs T s D} (ho : O.proper k) (h : RunState k O xs T s) (trace : Trace k O xs)
    (bound : xs.length+weight k O xs T s ≤ D) :
    ∃ ys U t, RunState k O ys U t ∧ Trace k O ys ∧ ¬ desk.action.get (state (O.encode k) ys.length) ∧ ys.length ≤ D := by
  by_cases go : desk.action.get (state (O.encode k) xs.length)
  · obtain ⟨U,t,next,lt⟩ := run_progress h ho go
    apply finish_run ho next (trace.snoc go next.showTree)
    simp only [List.length_append,List.length_singleton]; omega
  · exact ⟨xs,T,s,h,trace,go,(Nat.le_add_right ..).trans bound⟩
termination_by weight k O xs T s

private theorem bounded_run {k O} (hp : O.proper k) (hi : O.inputPromise) :
    ∃ xs T s, RunState k O xs T s ∧ Trace k O xs ∧ ¬ desk.action.get (state (O.encode k) xs.length) ∧
      xs.length ≤ 6*O.triangleIncidences+2*O.bags.length := by
  let h := start_run hp hi
  have a := active_bound h.showTree
  apply finish_run hp h (fun i ↦ Fin.elim0 i)
  change 0+(6*(O.triangleIncidences-0)+_+O.bags.length) ≤ _
  omega

private theorem script_fits {k O xs T s} (hp : O.proper k) (r : Playback.Route k O xs T s)
    (credit : s ≤ O.triangleIncidences) (length : xs.length ≤ 6*O.triangleIncidences+2*O.bags.length) :
    (Playback.script k xs T).length < Query.span (O.encode k) ∧ xs.length < Query.span (O.encode k) := by
  let N := (O.encode k).length
  have orig := Playback.input_room k O
  have a : O.bags.length ≤ N := by dsimp [N]; omega
  have b : O.links.length ≤ N := by dsimp [N]; omega
  have inc := (Playback.incidence_le O).trans (Nat.mul_le_mul a b)
  have t := credit.trans inc
  have val : (T.encode k).length ≤ 2*N+70*s := r.record_bound hp.1 hp.2.1
  have states := Playback.commands_bound (r.states_bound hp.1 hp.2.1)
  change (Playback.records k xs).length ≤ xs.length*(2*(2*N+70*s)) at states
  have len : xs.length ≤ 6*(N*N)+2*N := by omega
  have records := states.trans (Nat.mul_le_mul len (by omega : 2*(2*N+70*s) ≤ 2*(2*N+70*(N*N))))
  have polynomial : (6*(N*N)+2*N)*(2*(2*N+70*(N*N)))+(2*N+70*(N*N)) ≤ 1080*(1+N)^4 := by ring_nf; omega
  have time : 6*(N*N)+2*N ≤ 1080*(1+N)^4 := by ring_nf; omega
  have wide : 1080*(1+N)^4 < Query.span (O.encode k) := Query.span_long _
  refine ⟨?_,lt_of_le_of_lt (len.trans time) wide⟩
  simp only [Playback.script,List.length_append,List.length_map]; omega

private noncomputable def stopTime : NatVal Raw := first (neg (desk.action ⊚ snapshot))

private theorem stop_spec {k O xs} (tr : Trace k O xs) (halt : ¬ desk.action.get (state (O.encode k) xs.length))
    (bd : xs.length < Query.span (O.encode k)) : stopTime.get (rawInput (O.encode k)) = xs.length := by
  let input := O.encode k
  let test := neg (desk.action ⊚ snapshot)
  have correct (i : Fin (Query.span input)) : test.get (rawInput input,i.val) ↔ ¬ desk.action.get (state input i.val) := by
    change (¬ desk.action.get (snapshot.get (rawInput input,i.val))) ↔ _
    rw [show snapshot.get (rawInput input,i.val) = state input i.val from snapshot_get input i.val i.isLt.le]
  apply first_valid (p := test) (i := ⟨xs.length,bd⟩) ((correct _).mpr halt)
  intro j stopped
  by_contra! before
  exact (correct j).mp stopped (tr ⟨j.val,before⟩).1

private noncomputable def sceneWords : Record table := treeWords desk.phys desk.rawBags desk.links
private noncomputable def nextAt : Map (Raw ×ₚ natural) table := snapshot ⊚ pair fst (add snd (num 1))
private noncomputable def finalAt : Table Raw := snapshot ⊚ pair (.id _) stopTime
private noncomputable def nextWords : Record (Raw ×ₚ natural) := sceneWords.pull nextAt
private noncomputable def finalWords : Record Raw := sceneWords.pull finalAt

private theorem scene_words {k O T n} {x : table.carrier n} (h : desk.Shows x k O T) (fit : (T.encode k).length < n) :
    RecordShows sceneWords x (T.encode k) :=
  treeWords_spec _ k _ _ _ T h.reads.1 h.reads.2.1 h.links fit

private theorem words_pull {X n k O T} (f : Table X) (x : X.carrier n) (y : table.carrier n)
    (eq : f.get x = y) (sc : desk.Shows y k O T) (room : (T.encode k).length < n) :
    RecordShows (sceneWords.pull f) x (T.encode k) := by
  have hs := scene_words sc room
  exact Vec.Shows.pull (v := sceneWords) f (Eq.mpr (congrArg (fun m : table.carrier n ↦ RecordShows sceneWords m (T.encode k)) eq) hs)

private theorem next_words_at {k O T} (j : ℕ) (sc : desk.Shows (state (O.encode k) (j+1)) k O T)
    (time : j+1 ≤ Query.span (O.encode k)) (room : (T.encode k).length < Query.span (O.encode k)) :
    RecordShows nextWords (rawInput (O.encode k),j) (T.encode k) := by
  unfold nextWords
  apply words_pull (X := Raw ×ₚ natural) (n := Query.span (O.encode k)) nextAt
    (rawInput (O.encode k),j) (state (O.encode k) (j+1)) _ sc room
  simp only [nextAt,Map.comp,pair,fst,snd,add,num]
  exact snapshot_get (O.encode k) (j+1) time

private theorem final_words_at {k O T} (j : ℕ) (sc : desk.Shows (state (O.encode k) j) k O T)
    (stop : stopTime.get (rawInput (O.encode k)) = j) (time : j ≤ Query.span (O.encode k))
    (room : (T.encode k).length < Query.span (O.encode k)) :
    RecordShows finalWords (rawInput (O.encode k)) (T.encode k) := by
  unfold finalWords
  apply words_pull (X := Raw) (n := Query.span (O.encode k)) finalAt (rawInput (O.encode k))
    (state (O.encode k) j) _ sc room
  simp only [finalAt,Map.comp,pair,Map.id]
  exact (congrArg (fun t : ℕ ↦ snapshot.get (rawInput (O.encode k),t)) stop).trans (snapshot_get _ j time)

private abbrev Code := rational ×ₚ rational
private def CmdEq {n} (w : Code.carrier n) (c : Playback.Command) := w.1=c.tag ∧ w.2=c.value
private noncomputable def codeMux : Mux Code := prodMux ratMux ratMux
private def minusOne {X} : Rat X := minus (rat (num 0)) (rat (num 1))
private def minusTwo {X} : Rat X := minus (rat (num 0)) (rat (num 2))
private noncomputable def puts {X} (w : Record X) : Vec X Code := ⟨w.len,pair (rat (num 1)) w.item⟩
private noncomputable def backs {X} (w : Record X) : Vec X Code := ⟨w.len,pair (rat (num 0)) (rat (num 0))⟩
private noncomputable def emits {X} (w : Record X) : Vec X Code := ⟨w.len,pair minusOne w.item⟩
private noncomputable def chunk {X} (w : Record X) : Vec X Code := (puts w).append codeMux (backs w)
private noncomputable def commands : Vec Raw Code :=
  (Vec.join stopTime (chunk nextWords)).append codeMux (emits finalWords)

private theorem put_shows {X n w x ys} (h : @RecordShows X n w x ys) :
    (puts w).Shows x CmdEq (ys.map Playback.Command.put) := by
  refine ⟨by simpa using h.room,by simpa [puts] using h.length,fun i ↦ ?_⟩
  rw [List.getElem_map]; exact ⟨rfl,h.at_ ⟨i.val,by simpa using i.isLt⟩⟩

private theorem emit_shows {X n w x ys} (h : @RecordShows X n w x ys) :
    (emits w).Shows x CmdEq (ys.map Playback.Command.emit) := by
  refine ⟨by simpa using h.room,by simpa [emits] using h.length,fun i ↦ ?_⟩
  rw [List.getElem_map]; exact ⟨by change (0:ℚ)-1 = -1; norm_num,h.at_ ⟨i.val,by simpa using i.isLt⟩⟩

private theorem chunk_shows {X n w x ys} (h : @RecordShows X n w x ys) (room : (Playback.segment ys).length<n) :
    (chunk w).Shows x CmdEq (Playback.segment ys) := by
  have back : (backs w).Shows x CmdEq (List.replicate ys.length Playback.Command.back) := by
    refine ⟨by simpa using h.room,by simpa [backs] using h.length,fun i ↦ ?_⟩
    rw [List.getElem_replicate]; exact ⟨rfl,rfl⟩
  apply (put_shows h).append codeMux back
  simpa only [Playback.segment,List.length_append] using room

private theorem commands_spec {k O xs U s} (hp : O.proper k) (h : RunState k O xs U s)
    (trace : Trace k O xs) (halt : ¬ desk.action.get (state (O.encode k) xs.length))
    (time : xs.length ≤ 6*O.triangleIncidences+2*O.bags.length) :
    commands.Shows (rawInput (O.encode k)) CmdEq (Playback.script k xs U) := by
  let input := O.encode k
  let n := Query.span input
  let x := rawInput input
  have fit := script_fits hp h.route h.budget.1 time
  have limit : (Playback.records k xs).length+(U.encode k).length < n := by
    simpa only [Playback.script,List.length_map,List.length_append] using fit.1
  have stop := stop_spec trace halt fit.2
  let parts := xs.map (fun T ↦ Playback.segment (T.encode k))
  have flat : parts.flatten = Playback.records k xs := by simp [parts,Playback.records,List.flatMap_def]
  have len : parts.length = xs.length := List.length_map _
  have joined : (Vec.join stopTime (chunk nextWords)).Shows x CmdEq (Playback.records k xs) := by
    rw [← flat]
    apply Vec.join_shows x stopTime _ parts CmdEq (stop.trans len.symm) (len ▸ fit.2) _ (by rw [flat]; omega)
    intro j
    let i : Fin xs.length := ⟨j.val,len ▸ j.isLt⟩
    let T := xs[i.val]
    have eq : parts[j.val] = Playback.segment (T.encode k) := List.getElem_map ..
    have size : (Playback.segment (T.encode k)).length ≤ (Playback.records k xs).length :=
      member_block_length (fun V : SumTree ↦ Playback.segment (V.encode k)) (show T ∈ xs from List.getElem_mem ..)
    have small : (Playback.segment (T.encode k)).length < n := by omega
    have eroom : (T.encode k).length < n := by
      simp only [Playback.segment,List.length_append,List.length_map,List.length_replicate] at small; omega
    have timeBound : i.val+1 ≤ Query.span input := (Nat.succ_le_of_lt i.isLt).trans fit.2.le
    have ready := next_words_at i.val (trace i).2 timeBound eroom
    exact Eq.mpr (congrArg (fun ys ↦ (chunk nextWords).Shows (x,j.val) CmdEq ys) eq) (chunk_shows ready small)
  have last := final_words_at xs.length h.showTree stop fit.2.le ((Nat.le_add_left ..).trans_lt limit)
  exact joined.append codeMux (emit_shows last) (by simpa using limit)

private noncomputable def codeTag {X} (v : Vec X Code) : Rat (X ×ₚ natural) :=
  choose (less snd (v.len ⊚ fst)) (fst ⊚ v.item) minusTwo

private theorem code_at {X n} {v : Vec X Code} {x : X.carrier n} {cs : List Playback.Command}
    (h : v.Shows x CmdEq cs) (i : ℕ) : (codeTag v).get (x,i) = (cs[i]?.map Playback.Command.tag).getD (-2) ∧
    (i < cs.length → (v.item.get (x,i)).2 = (cs[i]?.map Playback.Command.value).getD 0) := by
  let test := less (snd : NatVal (X ×ₚ natural)) (v.len ⊚ fst)
  let tag := fst ⊚ v.item
  by_cases inside : i < cs.length
  · have read := h.at_ ⟨i,inside⟩
    have yes : test.get (x,i) := inside.trans_eq h.length.symm
    have eq : (codeTag v).get (x,i) = (v.item.get (x,i)).1 := ratMux.yes test tag minusTwo (x,i) yes
    rw [List.getElem?_eq_getElem inside]; exact ⟨eq.trans read.1,fun _ ↦ read.2⟩
  · have no : ¬ test.get (x,i) := fun z ↦ inside ((show i<v.len.get x from z).trans_eq h.length)
    have eq : (codeTag v).get (x,i) = (minusTwo (X := X ×ₚ natural)).get (x,i) := ratMux.no test tag minusTwo (x,i) no
    rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    exact ⟨eq.trans (by change (0:ℚ)-2 = -2; norm_num),fun yes ↦ (inside yes).elim⟩

private noncomputable def tagColumn : Rat (Raw ×ₚ natural) := codeTag commands
private noncomputable def valColumn : Rat (Raw ×ₚ natural) := snd ⊚ commands.item

end Calc

end GroupOptimization.StarRefinement
