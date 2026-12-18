import GroupOptimization.Statements.MatroidMinors
import GroupOptimization.Matroid.Sums
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Binary extensions, triangle exchanges and wheels

Parallel extension is realized by pulling back along the map that identifies the two
parallel labels. For Δ–Y exchange we append the characteristic row of the triangle to
a binary representation. Dual cycles are precisely the supports of row functionals.

The proof of Tutte's wheel theorem uses two cut arguments. Crossing separations of a
deletion and a contraction put an essential element in a triangle or a triad. The triangle
lemma then gives both when all elements are essential. In a matroid with at least seven
elements, triangle–triad incidences identify the spokes and rims. A cycle of spokes
yields a closed fan whose triad coordinates split off the wheel span. Connectedness
forces this fan to contain every element. The six-element case uses binary rank three.
-/

namespace GroupOptimization.MatroidMinors

open Set GroupOptimization.BinaryMatroids
open scoped Classical

variable {α : Type} [Fintype α] {M N : Matroid α} {e f : α}

theorem existsUnique_standardWheel (r : ℕ) : ∃! W, IsStandardWheel r W :=
  exists_column_matroid (wheelMatrix r) univ

theorem standardWheel_rank {r : ℕ} {W : Matroid (Fin (r + r))}
    (h : IsStandardWheel r W) : rank W W.E = r := by
  rw [rank_columns h.2 Subset.rfl, h.1, image_univ, ← Matrix.rank_eq_finrank_span_cols]
  have hI : (wheelMatrix r).submatrix id (Fin.castAdd r) = 1 := by
    ext i j
    simp [wheelMatrix, tableau, Matrix.submatrix, Matrix.one_apply, id_eq]
  have hle := (wheelMatrix r).rank_submatrix_le id (Fin.castAdd r)
  rw [hI, Matrix.rank_one, Fintype.card_fin] at hle
  exact (wheelMatrix r).rank_le_height.antisymm hle

private theorem kConnected_dual (k : ℕ) (M : Matroid α) :
    KConnected k M.dual ↔ KConnected k M := by
  have h (j : ℕ) (X : Set α) : IsSeparation j M.dual X ↔ IsSeparation j M X := by
    unfold IsSeparation
    simp only [Matroid.dual_ground, and_congr_right_iff]
    intro hX _ _
    rw [connectivity_dual M hX]
  simp only [KConnected, h]

private theorem connectivity_add_ncard (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) :
    connectivity M X + X.ncard = rank M X + rank M.dual X := by
  have := rank_ground_le M hX
  have := rank_dual M hX
  unfold connectivity
  omega

private theorem twoConnected_iff (M : Matroid α) :
    KConnected 2 M ↔ ∀ X ⊆ M.E, X.Nonempty → (M.E \ X).Nonempty → 0 < connectivity M X := by
  constructor
  · intro h X hX h₁ h₂
    by_contra! hn
    exact h 1 (by decide) X ⟨hX, h₁.ncard_pos, h₂.ncard_pos, by omega⟩
  intro h j hj X ⟨hX, hc₁, hc₂, hlt⟩
  have hj' : j = 1 := by omega
  subst j
  exact hlt.not_ge (h X hX ((ncard_pos X.toFinite).1 hc₁) ((ncard_pos (M.E \ X).toFinite).1 hc₂))

section VectorFamilies

open Submodule Module
private abbrev F := ZMod 2

variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- Independence data for a family before choosing coordinates in its target. -/
private abbrev VectorRep (v : α → V) (M : Matroid α) :=
  ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn F v X

omit [FiniteDimensional F V] [FiniteDimensional F W] in
private theorem sum_map (l : V →ₗ[F] W) (v : α → V) (C : Set α) :
    colSum (l ∘ v) C = l (colSum v C) := (map_sum l _ _).symm

private theorem cycle_vectors {v : α → V} (h : VectorRep v M) (X : Set α) :
    IsCycle M X ↔ X ⊆ M.E ∧ colSum v X = 0 := by
  let b := (Module.finBasis F V).equivFun
  let A : Matrix (Fin (finrank F V)) α F := fun i x ↦ b (v x) i
  have hb : Represents A M := fun X hX ↦ (h X hX).trans
    (b.toLinearMap.linearIndepOn_iff_of_injOn b.injective.injOn).symm
  rw [binaryCycles _ A M hb X]
  change (_ ∧ colSum (b.toLinearMap ∘ v) X = 0) ↔ _
  rw [sum_map]
  simp

private theorem indep_vectors {v : α → V} {X : Set α} :
    LinearIndepOn F v X ↔ ∀ Y ⊆ X, Y.Nonempty → colSum v Y ≠ 0 := by
  let b := (Module.finBasis F V).equivFun
  rw [← b.toLinearMap.linearIndepOn_iff_of_injOn (v := v) b.injective.injOn,
    indep_iff_no_zero_sum]
  have heq (Y : Set α) : colSum (b ∘ v) Y = b (colSum v Y) := sum_map b.toLinearMap v Y
  simp only [LinearEquiv.coe_coe, heq, map_ne_zero_iff b b.injective]

private noncomputable def bit (C : Set α) (e : α) : F := if e ∈ C then 1 else 0

private theorem sum_bit (S C : Set α) : colSum (bit S) C = ((C ∩ S).ncard : F) := by
  change (∑ e ∈ C.toFinset, if e ∈ S then (1 : F) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [ncard_eq_toFinset_card']
  congr 1
  ext
  simp

private theorem sum_units (C : Set α) : colSum (fun e ↦ Pi.single e (1 : F)) C = bit C := by
  ext e
  simp [colSum, bit, Finset.sum_apply, Pi.single_apply]

/-- Functions agreeing on the ground with the evaluation of a linear functional. -/
private def rows (E : Set α) (v : α → V) : Submodule F (α → F) where
  carrier := {x | ∃ l : V →ₗ[F] F, ∀ i ∈ E, x i = l (v i)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨l, hl⟩ ⟨g, hg⟩
    exact ⟨l + g, fun i hi ↦ by simp [hl i hi, hg i hi]⟩
  smul_mem' := by
    rintro c x ⟨l, hl⟩
    exact ⟨c • l, fun i hi ↦ by simp [hl i hi]⟩

private theorem spanning_vectors {v : α → V} (h : VectorRep v M) {X : Set α} (hX : X ⊆ M.E) :
    M.Spanning X ↔ ∀ i ∈ M.E, v i ∈ span F (v '' X) := by
  have hin := Submodule.span_mono (R := F) (image_mono (f := v) hX)
  have hr : M.Spanning X ↔ rank M M.E ≤ rank M X := by
    rw [Matroid.spanning_iff_eRk_le hX, ← Nat.cast_le (α := ℕ∞),
      cast_rank, cast_rank, Matroid.eRk_ground]
  rw [hr, rank_vectors h Subset.rfl, rank_vectors h hX]
  constructor
  · intro hle i hi
    rw [Submodule.eq_of_le_of_finrank_le hin hle]
    exact subset_span (mem_image_of_mem v hi)
  · intro hs
    apply Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact hs i hi

private theorem dual_cycle_vectors {v : α → V} (h : VectorRep v M) (C : Set α) :
    IsCycle M.dual C ↔ C ⊆ M.E ∧ bit C ∈ rows M.E v := by
  classical
  let U := rows M.E v
  let d : α → (α → F) ⧸ U := U.mkQ ∘ (fun e ↦ Pi.single e 1)
  have hd (X : Set α) : colSum d X = 0 ↔ bit X ∈ U := by
    rw [show colSum d X = U.mkQ (colSum (fun e ↦ Pi.single e 1) X) from sum_map ..,
      sum_units, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have rep : VectorRep d M.dual := by
    intro X hX
    change X ⊆ M.E at hX
    rw [← Matroid.coindep_def, Matroid.coindep_iff_compl_spanning hX,
      spanning_vectors h sdiff_subset, indep_vectors]
    simp_rw [ne_eq, hd]
    constructor
    · rintro hs Y hYX ⟨e, he⟩ ⟨l, hl⟩
      have hker : span F (v '' (M.E \ X)) ≤ LinearMap.ker l := by
        apply span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        have hiY : i ∉ Y := fun hy ↦ hi.2 (hYX hy)
        simpa [bit, hiY, LinearMap.mem_ker] using (hl i hi.1).symm
      have hzero : l (v e) = 0 := hker (hs e (hX (hYX he)))
      simpa [bit, he, hzero] using hl e (hX (hYX he))
    · intro hn i hi
      by_contra hnspan
      obtain ⟨l, hli, hker⟩ := Submodule.exists_le_ker_of_notMem hnspan
      let Y := {j ∈ M.E | l (v j) ≠ 0}
      have hYX : Y ⊆ X := by
        intro j hj
        by_contra hjX
        exact hj.2 (hker (subset_span ⟨j, ⟨hj.1, hjX⟩, rfl⟩))
      apply hn Y hYX ⟨i, hi, hli⟩
      refine ⟨l, fun j hj ↦ ?_⟩
      by_cases hlj : l (v j) = 0
      · simp [bit, Y, hj, hlj]
      · have h1 := (by decide : ∀ t : F, t ≠ 0 → t = 1) _ hlj
        simp [bit, Y, hj, h1]
  rw [cycle_vectors rep C, hd]
  rfl

omit [Fintype α] in
private theorem cycle_single {C : Set α} (h : M.IsCircuit C) : IsCycle M C :=
  ⟨{C}, by simpa using h, by simp, by simp⟩

omit [Fintype α] in
private theorem indep_no_cycle {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ ∀ C ⊆ X, IsCycle M C → C.Nonempty → False := by
  constructor
  · rintro hi C hCX ⟨p, hp, _, rfl⟩ ⟨x, hx⟩
    obtain ⟨D, hD, _⟩ : ∃ D ∈ p, x ∈ D := by simpa using hx
    exact (hp D hD).not_indep (hi.subset (fun x hx ↦ hCX (by simp only [mem_iUnion]; exact ⟨D, hD, hx⟩)))
  · intro h
    by_contra hn
    obtain ⟨D, hd, hD⟩ := ((Matroid.not_indep_iff hX).mp hn).exists_isCircuit_subset
    exact h D hd (cycle_single hD) hD.nonempty

private theorem circuit_of_minimal_cycle {T : Set α} (hT : T ⊆ M.E) (hn : T.Nonempty)
    (hc : IsCycle M T) (hmin : ∀ C ⊆ T, IsCycle M C → C.Nonempty → C = T) : M.IsCircuit T := by
  have hd : M.Dep T := (Matroid.not_indep_iff hT).mp fun hi ↦
    (indep_no_cycle hT).mp hi T Subset.rfl hc hn
  obtain ⟨D, hD, hd⟩ := hd.exists_isCircuit_subset
  exact hmin D hD (cycle_single hd) hd.nonempty ▸ hd

omit [Module F V] [FiniteDimensional F V] in
private theorem sum_congr_on {a b : α → V} {T : Set α} (h : EqOn a b T) :
    colSum a T = colSum b T := Finset.sum_congr rfl fun i hi ↦ h (by simpa using hi)

omit [FiniteDimensional F V] in
private theorem trace_eval {v : α → V} (l : V →ₗ[F] F) {C T : Set α}
    (h : ∀ i ∈ T, bit C i = l (v i)) : ((C ∩ T).ncard : F) = l (colSum v T) := by
  rw [inter_comm, ← sum_bit, ← sum_map l]
  exact sum_congr_on h

private theorem circuit_sum_vectors {v : α → V} (h : VectorRep v M) {T : Set α}
    (hT : M.IsCircuit T) : colSum v T = 0 :=
  ((cycle_vectors h T).mp (cycle_single hT)).2

private theorem rank_le_card (M : Matroid α) (S : Set α) : rank M S ≤ S.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rank, S.toFinite.cast_ncard_eq]
  exact M.eRk_le_encard S

private theorem circuit_rank {C : Set α} (h : M.IsCircuit C) : rank M C + 1 = C.ncard := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_one, cast_rank, C.toFinite.cast_ncard_eq]
  exact h.eRk_add_one_eq

end VectorFamilies

section Connectivity

variable {k j : ℕ} {X : Set α}

omit [Fintype α] in
private theorem cut_lower (hc : KConnected k M) (hj : j < k) (hX : X ⊆ M.E)
    (hl : j ≤ X.ncard) (hr : j ≤ (M.E \ X).ncard) : j ≤ connectivity M X :=
  le_of_not_gt fun h ↦ hc j hj X ⟨hX, hl, hr, h⟩

private theorem small_indep (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    (hX : X ⊆ M.E) (hx : X.ncard ≤ 2) : M.Indep X := by
  have hcard := ncard_sdiff_add_ncard_of_subset hX
  have hl := cut_lower hc (j := X.ncard) (by omega) hX le_rfl (by omega)
  have hu := rank_mono M (sdiff_subset (s := M.E) (t := X))
  have := rank_ground_le M hX
  have := rank_le_card M X
  unfold connectivity at hl
  apply indep_iff_rank.mpr
  omega

private theorem tri_contract_not_three (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    {T : Set α} (hT : M.IsCircuit T) (hcard : T.ncard = 3) (he : e ∈ T) :
    ¬ KConnected 3 (M.contract {e}) := by
  intro hm
  have heE := hT.subset_ground he
  have h₁ := ncard_sdiff_singleton_add_one he
  have h₂ := ncard_sdiff_singleton_add_one heE
  have hi := small_indep (M := M) hc (by omega) (singleton_subset_iff.mpr heE) (by simp)
  have hpos := indep_iff_rank.mp hi
  rw [ncard_singleton] at hpos
  have hTE : T \ {e} ⊆ (M.contract {e}).E := sdiff_subset_sdiff_left hT.subset_ground
  have hsmall := small_indep hm (by rw [Matroid.contract_ground]; omega) hTE (by omega)
  have hr := rank_contract M (singleton_subset_iff.mpr heE) hTE
  have heq : (T \ {e}) ∪ {e} = T := sdiff_union_of_subset (singleton_subset_iff.mpr he)
  rw [heq, indep_iff_rank.mp hsmall] at hr
  have := circuit_rank hT
  omega

omit [Fintype α] in
private theorem ground_rank_delete {D : Set α} (hD : M.Coindep D) :
    rank M (M.E \ D) = rank M M.E := by
  exact congrArg ENat.toNat (hD.compl_spanning.eRk_eq.trans (Matroid.eRk_ground ..).symm)

private theorem rank_insert_le (M : Matroid α) (e : α) (X : Set α) :
    rank M (insert e X) ≤ rank M X + 1 := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one, cast_rank, cast_rank]
  exact M.eRk_insert_le_add_one e X

end Connectivity

section Relabel

variable {β : Type} [Fintype β]

omit [Fintype α] [Fintype β] in
private theorem rank_image (l : α ↪ β) {X : Set α} (hX : X ⊆ M.E) :
    rank (M.mapEmbedding l) (l '' X) = rank M X := by
  simp only [rank, Matroid.mapEmbedding, M.eRk_map l.injective.injOn hX]

omit [Fintype α] [Fintype β] in
private theorem separation_image (l : α ↪ β) (j : ℕ) {X : Set α} (hX : X ⊆ M.E) :
    IsSeparation j (M.mapEmbedding l) (l '' X) ↔ IsSeparation j M X := by
  have hY : l '' (M.E \ X) = l '' M.E \ l '' X := image_sdiff l.injective _ _
  simp only [IsSeparation, connectivity, Matroid.mapEmbedding_ground_eq, ← hY,
    rank_image l hX, rank_image l sdiff_subset, rank_image l Subset.rfl,
    l.injective.injOn.ncard_image, hX, image_mono (f := l) hX, true_and]

private theorem connected_map (l : α ↪ β) (k : ℕ) :
    KConnected k (M.mapEmbedding l) ↔ KConnected k M := by
  constructor
  · intro h j hj X hsep
    exact h j hj (l '' X) ((separation_image l j hsep.1).mpr hsep)
  intro h j hj Y hs
  obtain ⟨X, hX, he⟩ := subset_image_iff.mp hs.1
  subst Y
  exact h j hj X ((separation_image l j hX).mp hs)

omit [Fintype α] [Fintype β] in
private theorem map_delete_one (M : Matroid α) (l : α ↪ β) (e : α) :
    (M.delete {e}).mapEmbedding l = (M.mapEmbedding l).delete {l e} := by
  apply Matroid.ext_indep
  · simp [Matroid.delete_ground, image_sdiff l.injective]
  intro X _
  simp [Matroid.delete_indep_iff, Matroid.mapEmbedding_indep_iff,
    disjoint_singleton_right, and_comm, and_left_comm]

omit [Fintype α] [Fintype β] in
private theorem map_dual (M : Matroid α) (l : α ↪ β) :
    (M.mapEmbedding l).dual = M.dual.mapEmbedding l := Matroid.map_dual

omit [Fintype α] [Fintype β] in
private theorem map_contract_one (M : Matroid α) (l : α ↪ β) (e : α) :
    (M.contract {e}).mapEmbedding l = (M.mapEmbedding l).contract {l e} := by
  apply Matroid.dual_injective
  rw [map_dual, Matroid.dual_contract, Matroid.dual_contract, map_dual, map_delete_one]

private theorem reduction_map (M : Matroid α) (l : α ↪ β) :
    HasThreeConnectedReduction (M.mapEmbedding l) ↔ HasThreeConnectedReduction M := by
  simp only [HasThreeConnectedReduction, Matroid.mapEmbedding_ground_eq, exists_mem_image,
    ← map_delete_one, ← map_contract_one, connected_map]

omit [Fintype α] in
private theorem binary_map (l : α ↪ β) (h : Binary M) : Binary (M.mapEmbedding l) := by
  classical
  obtain ⟨r, A, hA⟩ := h
  let v := Function.extend l A.col 0
  have hv (i : α) : v (l i) = A.col i := l.injective.extend_apply A.col 0 i
  apply binary_of_vectors v
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := subset_image_iff.mp hY
  rw [Matroid.mapEmbedding, Matroid.map_image_indep_iff hX, hA _ hX]
  have he : LinearIndepOn F A.col X ↔ LinearIndepOn F (v ∘ l) X :=
    linearIndepOn_congr fun i _ ↦ (hv i).symm
  exact he.trans ⟨fun hi ↦ hi.image_of_comp l v, fun hi ↦ hi.comp_of_image l.injective.injOn⟩

end Relabel

section Wheels

open Submodule Module Fin.NatCast

private abbrev sp {r : ℕ} (i : Fin r) := Fin.castAdd r i
private abbrev rim {r : ℕ} (i : Fin r) := Fin.natAdd r i

private theorem sp_ne_rim {r : ℕ} (i j : Fin r) : sp i ≠ rim j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [sp, rim, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem shift_ne {r : ℕ} [NeZero r] (i : Fin r) {k : ℕ} (hk : 0 < k) (hkr : k < r) :
    i + (k : Fin r) ≠ i := by
  rw [ne_eq, add_eq_left, Fin.natCast_eq_zero]
  exact Nat.not_dvd_of_pos_of_lt hk hkr

private theorem next_ne {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i : Fin r) : i + 1 ≠ i := by
  simpa using shift_ne i (k := 1) (by decide) (by omega)

private def supportEdge (r : ℕ) [NeZero r] : Fin (r+r) → Set (Fin r) :=
  Fin.addCases (fun i ↦ {i}) (fun i ↦ {i, i + 1})

private theorem supportEdge_inj {r : ℕ} [NeZero r] (hr : 3 ≤ r) :
    Function.Injective (supportEdge r) := by
  have hneq (i j : Fin r) : ({i} : Set (Fin r)) ≠ {j, j + 1} := by
    intro he
    have hc := congrArg Set.ncard he
    rw [ncard_singleton, ncard_pair (next_ne hr j).symm] at hc
    omega
  intro a b
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j => simp [supportEdge]
    | right j => simp only [supportEdge, Fin.addCases_left, Fin.addCases_right]; exact fun h ↦ (hneq i j h).elim
  | right i =>
    induction b using Fin.addCases with
    | left j => simp only [supportEdge, Fin.addCases_left, Fin.addCases_right]; exact fun h ↦ (hneq j i h.symm).elim
    | right j =>
      simp only [supportEdge, Fin.addCases_right, pair_eq_pair_iff, Fin.natAdd_inj]
      rintro (⟨h, _⟩ | ⟨h₁, h₂⟩)
      · exact h
      · have h : i + (2 : Fin r) = i := by
          rw [show (2 : Fin r) = 1 + 1 by norm_num, ← add_assoc, h₂, ← h₁]
        exact (shift_ne i (k := 2) (by decide) (by omega) (by simpa using h)).elim

private theorem bit_injective (α : Type) : Function.Injective (bit (α := α)) := by
  intro A B h
  ext x
  have he := congrFun h x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all [bit]

private theorem wheel_col {r : ℕ} [NeZero r] (hr : 3 ≤ r) (a : Fin (r+r)) :
    (wheelMatrix r).col a = bit (supportEdge r a) := by
  induction a using Fin.addCases with
  | left j =>
    ext i
    simp [Matrix.col, wheelMatrix, tableau, supportEdge, bit, Matrix.one_apply]
  | right j =>
    ext i
    have hn := next_ne hr j
    have he : i.val = (j.val + 1) % r ↔ i = j + 1 := by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)]
    change @Fin.addCases r r (fun _ ↦ F) ((1 : Matrix (Fin r) (Fin r) F) i)
      (fun t : Fin r ↦ (if i = t then 1 else 0) + if i.val = (t.val + 1) % r then 1 else 0)
      (Fin.natAdd r j) = _
    simp only [supportEdge, Fin.addCases_right, bit, mem_insert_iff, mem_singleton_iff, he]
    by_cases h₁ : i = j <;> by_cases h₂ : i = j + 1 <;> simp_all

private theorem wheel_cols_simple {r : ℕ} [NeZero r] (hr : 3 ≤ r) :
    Function.Injective (wheelMatrix r).col ∧ ∀ a, (wheelMatrix r).col a ≠ 0 := by
  constructor
  · intro a b hab
    rw [wheel_col hr, wheel_col hr] at hab
    exact supportEdge_inj hr (bit_injective _ hab)
  · intro a ha
    have hn : (supportEdge r a).Nonempty := by
      induction a using Fin.addCases <;> simp only [supportEdge, Fin.addCases_left, Fin.addCases_right] <;> simp
    obtain ⟨x, hx⟩ := hn
    rw [wheel_col hr] at ha
    simpa [bit, hx] using congrFun ha x

private theorem f2_double {V : Type} [AddCommGroup V] [Module F V] (v : V) : v + v = 0 := by
  rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]

private theorem f2_exchange {V : Type} [AddCommGroup V] [Module F V] {a b c : V}
    (h : a = b + c) : b = a + c := by rw [h, add_assoc, f2_double, add_zero]

private theorem rim_vector {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i : Fin r) :
    (wheelMatrix r).col (rim i) = (wheelMatrix r).col (sp i) + (wheelMatrix r).col (sp (i+1)) := by
  simp only [wheel_col hr, supportEdge, rim, sp, Fin.addCases_right, Fin.addCases_left]
  ext x
  have hn := next_ne hr i
  by_cases hx : x = i <;> by_cases hy : x = i + 1 <;> simp_all [bit]

private theorem simple_indep_le_two {V : Type} [AddCommGroup V] [Module F V]
    {v : α → V} (hinj : InjOn v M.E) (hn : ∀ a ∈ M.E, v a ≠ 0) (h : VectorRep v M)
    {X : Set α} (hX : X ⊆ M.E) (hc : X.ncard ≤ 2) : M.Indep X := by
  rw [h _ hX]
  rcases Nat.lt_or_eq_of_le hc with h₁ | h₂
  · rcases (ncard_le_one_iff_eq X.toFinite).mp (show X.ncard ≤ 1 by omega) with rfl | ⟨x, rfl⟩
    · exact linearIndepOn_empty _ _
    · exact LinearIndepOn.singleton (hn x (hX rfl))
  obtain ⟨x,y,hxy,rfl⟩ := ncard_eq_two.mp h₂
  have hx := hX (mem_insert x {y})
  have hy := hX (by simp : y ∈ ({x,y} : Set α))
  rw [linearIndepOn_pair_iff v hxy (hn x hx)]
  intro c
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) c with rfl | rfl
  · simpa using (hn y hy).symm
  · simpa using fun eq ↦ hxy (hinj hx hy eq)

private theorem connectivity_vectors {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {v : α → V} (h : VectorRep v M) {X : Set α} (hX : X ⊆ M.E) :
    connectivity M X = finrank F (span F (v '' X) ⊓ span F (v '' (M.E \ X)) : Submodule F V) := by
  have he : span F (v '' X) ⊔ span F (v '' (M.E \ X)) = span F (v '' M.E) := by
    rw [← Submodule.span_union, ← image_union, union_sdiff_cancel hX]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (span F (v '' X)) (span F (v '' (M.E \ X)))
  rw [he] at hd
  rw [connectivity, rank_vectors h hX, rank_vectors h sdiff_subset, rank_vectors h Subset.rfl]
  omega

/-- Deleting one index from a circular ordering leaves a path. -/
private theorem cycle_path {r : ℕ} [NeZero r] (p : Fin r) (P : Fin r → Prop)
    (h : ∀ i, i ≠ p → i+1 ≠ p → (P i ↔ P (i+1))) {i : Fin r} (hi : i ≠ p) :
    P i ↔ P (p+1) := by
  have step (k : ℕ) (hk : 0 < k) (hr : k < r) : P (p + (k : Fin r)) ↔ P (p+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · simp [hz]
      · have hk0 : 0 < k := by omega
        have hh := h (p + (k : Fin r)) (shift_ne p hk0 (by omega))
          (by simpa [Nat.cast_succ, add_assoc] using shift_ne p hk hr)
        simpa [Nat.cast_succ, add_assoc] using hh.symm.trans (ih hk0 (by omega))
  have hpos : 0 < (i-p).val := by
    by_contra! hn
    have hh : i - p = 0 := Fin.ext (by simpa using Nat.eq_zero_of_le_zero hn)
    exact hi (sub_eq_zero.mp hh)
  simpa using step (i-p).val hpos (i-p).isLt

private theorem wheel_monochrome {r : ℕ} [NeZero r] (hr : 3 ≤ r) (P : Fin (r+r) → Prop)
    {B : Set (Fin (r+r))} (hB : B.Subsingleton)
    (hsp : ∀ i, sp i ∉ B → sp (i+1) ∉ B → (P (sp i) ↔ P (sp (i+1))))
    (hrl : ∀ i, rim i ∉ B → sp i ∉ B → (P (rim i) ↔ P (sp i)))
    (hrr : ∀ i, rim i ∉ B → sp (i+1) ∉ B → (P (rim i) ↔ P (sp (i+1)))) :
    ∃ c : Prop, ∀ a ∉ B, P a ↔ c := by
  classical
  have hp : ∃ p : Fin r, ∀ i ≠ p, sp i ∉ B := by
    by_cases hex : ∃ p : Fin r, sp p ∈ B
    · obtain ⟨p,hp⟩ := hex
      exact ⟨p, fun i hi h ↦ hi (Fin.castAdd_inj.mp (hB h hp))⟩
    · exact ⟨0, fun i _ h ↦ hex ⟨i, h⟩⟩
  obtain ⟨p,hp⟩ := hp
  have hs {i : Fin r} (hi : i ≠ p) : P (sp i) ↔ P (sp (p+1)) :=
    cycle_path p (fun j ↦ P (sp j)) (fun j hj hj' ↦ hsp j (hp j hj) (hp _ hj')) hi
  have hsp' (i : Fin r) (hi : sp i ∉ B) : P (sp i) ↔ P (sp (p+1)) := by
    obtain rfl | hne := eq_or_ne i p
    · exact hsp _ hi (hp _ (next_ne hr _))
    exact hs hne
  refine ⟨P (sp (p+1)), ?_⟩
  intro a
  induction a using Fin.addCases with
  | left i => exact hsp' i
  | right i =>
    intro hi
    by_cases hne : i = p
    · subst i
      exact hrr _ hi (hp _ (next_ne hr _))
    exact (hrl i hi (hp i hne)).trans (hs hne)

private theorem standardWheel_connected {r : ℕ} [NeZero r] (hr : 3 ≤ r)
    {W : Matroid (Fin (r+r))} (hw : IsStandardWheel r W) : KConnected 3 W := by
  classical
  intro j hj X ⟨hX, hleft, hright, hlt⟩
  let v := (wheelMatrix r).col
  let U := span F (v '' X)
  let V := span F (v '' (W.E \ X))
  let B := {i | v i ∈ U ⊓ V}
  have hE (a : Fin (r+r)) : a ∈ W.E := hw.1 ▸ mem_univ a
  have hBE : B ⊆ W.E := fun a _ ↦ hE a
  have hrB : rank W B ≤ connectivity W X := by
    rw [rank_vectors (v := v) hw.2 hBE, connectivity_vectors (v := v) hw.2 hX]
    apply Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have hsimple {Y : Set (Fin (r+r))} (hY : Y.ncard ≤ 2) : W.Indep Y :=
    simple_indep_le_two (wheel_cols_simple hr).1.injOn (fun i _ ↦ (wheel_cols_simple hr).2 i)
      hw.2 (fun i _ ↦ hE i) hY
  have hsub : B.Subsingleton := by
    by_contra hn
    obtain ⟨a,ha,b,hb,hab⟩ := not_subsingleton_iff.mp hn
    have hcard := ncard_pair hab
    have hle := rank_mono W (pair_subset ha hb)
    rw [indep_iff_rank.mp (hsimple hcard.le), hcard] at hle
    omega
  have hcardB := indep_iff_rank.mp (hsimple (Y := B) (by
    have := ncard_le_one_iff_subsingleton.mpr hsub
    omega))
  have hu {a} (ha : a ∈ X) : v a ∈ U := subset_span ⟨a, ha, rfl⟩
  have hv {a} (ha : a ∉ X) : v a ∈ V := subset_span ⟨a, ⟨hE a, ha⟩, rfl⟩
  have one {a b c} (heq : v a = v b + v c) (ha : a ∉ B) (hb : b ∉ B)
      (hax : a ∈ X) (hbx : b ∉ X) : False := by
    by_cases hc : c ∈ X
    · exact hb ⟨f2_exchange heq ▸ U.add_mem (hu hax) (hu hc), hv hbx⟩
    · exact ha ⟨hu hax, heq ▸ V.add_mem (hv hbx) (hv hc)⟩
  have agree {a b c} (heq : v a = v b + v c) (ha : a ∉ B) (hb : b ∉ B) : a ∈ X ↔ b ∈ X :=
    ⟨fun hax ↦ by_contra (one heq ha hb hax), fun hbx ↦ by_contra (one (f2_exchange heq) hb ha hbx)⟩
  obtain ⟨c, hc⟩ := wheel_monochrome hr (· ∈ X) hsub
    (fun i ↦ agree (show v (sp i) = v (sp (i+1)) + v (rim i) by
      rw [add_comm]; exact f2_exchange (rim_vector hr i)))
    (fun i ↦ agree (rim_vector hr i))
    (fun i ↦ agree ((rim_vector hr i).trans (add_comm ..)))
  by_cases hc' : c
  · have hle : W.E \ X ⊆ B := fun i hi ↦ by_contra fun hiB ↦ hi.2 ((hc i hiB).mpr hc')
    have := ncard_le_ncard hle
    omega
  · have hle : X ⊆ B := fun i hi ↦ by_contra fun hiB ↦ hc' ((hc i hiB).mp hi)
    have := ncard_le_ncard hle
    omega

private theorem circuit_of_three_cycle {T : Set α} (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    (hT : T ⊆ M.E) (hcT : T.ncard = 3) (hcy : IsCycle M T) : M.IsCircuit T := by
  have hpos : T.Nonempty := (ncard_pos T.toFinite).mp (by omega)
  apply circuit_of_minimal_cycle hT hpos hcy
  intro C hCT hcyC hC
  by_contra hne
  have hlt := ncard_lt_ncard (hCT.ssubset_of_ne hne) T.toFinite
  have hCE := hCT.trans hT
  exact (indep_no_cycle hCE).mp (small_indep hc hn hCE (by omega)) C Subset.rfl hcyC hC

private theorem standardWheel_noReduction {r : ℕ} [NeZero r] (hr : 3 ≤ r)
    {W : Matroid (Fin (r+r))} (hw : IsStandardWheel r W) : ¬ HasThreeConnectedReduction W := by
  classical
  have hE : W.E.ncard = r+r := by simp [hw.1]
  have hc := standardWheel_connected hr hw
  have hd := (kConnected_dual 3 W).mpr hc
  let T (i : Fin r) : Set (Fin (r+r)) := {rim i, sp i, sp (i+1)}
  let D (i : Fin r) : Set (Fin (r+r)) := {sp i, rim i, rim (i-1)}
  have hT (i : Fin r) : (T i).ncard = 3 := ncard_eq_three.mpr
    ⟨_, _, _, (sp_ne_rim i i).symm, (sp_ne_rim (i+1) i).symm,
      fun he ↦ (next_ne hr i).symm (Fin.castAdd_inj.mp he), rfl⟩
  have hprev (i : Fin r) : i - 1 ≠ i := fun he ↦ next_ne hr i (by
    calc i+1 = (i-1)+1 := congrArg (· +1) he.symm
         _ = i := sub_add_cancel ..)
  have hD (i : Fin r) : (D i).ncard = 3 := ncard_eq_three.mpr
    ⟨_, _, _, sp_ne_rim i i, sp_ne_rim i (i-1),
      fun he ↦ (hprev i).symm ((Fin.natAdd_inj r).mp he), rfl⟩
  have ht (i : Fin r) : W.IsCircuit (T i) := by
    apply circuit_of_three_cycle hc (by omega) (hw.1 ▸ subset_univ _) (hT i)
    rw [cycle_vectors (v := (wheelMatrix r).col) hw.2]
    refine ⟨hw.1 ▸ subset_univ _, ?_⟩
    have hsp : sp i ≠ sp (i+1) := fun he ↦ (next_ne hr i).symm (Fin.castAdd_inj.mp he)
    simp only [T, colSum, toFinset_insert, toFinset_singleton]
    have hf : rim i ∉ ({sp i, sp (i+1)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(sp_ne_rim i i).symm, (sp_ne_rim (i+1) i).symm⟩
    rw [Finset.sum_insert hf,
      Finset.sum_insert (by simpa using hsp), Finset.sum_singleton, ← rim_vector hr i, f2_double]
  have hd' (i : Fin r) : W.dual.IsCircuit (D i) := by
    apply circuit_of_three_cycle hd (by change 4 ≤ W.E.ncard; omega)
      (show D i ⊆ W.E from hw.1 ▸ subset_univ _) (hD i)
    rw [dual_cycle_vectors (v := (wheelMatrix r).col) hw.2]
    refine ⟨hw.1 ▸ subset_univ _, LinearMap.proj i, ?_⟩
    intro a _
    change bit (D i) a = (wheelMatrix r).col a i
    rw [wheel_col hr]
    induction a using Fin.addCases with
    | left j =>
      have hs : supportEdge r (sp j) = {j} := Fin.addCases_left ..
      rw [hs]
      change bit (D i) (sp j) = bit {j} i
      simp only [D, bit, mem_insert_iff, mem_singleton_iff, sp_ne_rim j i, sp_ne_rim j (i-1),
        or_false, Fin.castAdd_inj]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    | right j =>
      have hs : supportEdge r (rim j) = {j, j+1} := Fin.addCases_right ..
      rw [hs]
      change bit (D i) (rim j) = bit {j,j+1} i
      have he : j = i - 1 ↔ i = j + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
      simp only [D, bit, mem_insert_iff, mem_singleton_iff, (sp_ne_rim i j).symm, false_or,
        Fin.natAdd_inj, he]
      by_cases hij : i = j <;> simp [hij, eq_comm]
  rintro ⟨a, _, ha⟩
  have both (i : Fin r) {a : Fin (r+r)} (hat : a ∈ T i) (had : a ∈ D i) :
      ¬ (KConnected 3 (W.delete {a}) ∨ KConnected 3 (W.contract {a})) := by
    rintro (h | h)
    · have hc' := (kConnected_dual 3 (W.delete {a})).mpr h
      rw [Matroid.dual_delete] at hc'
      exact tri_contract_not_three hd (by change 6 ≤ W.E.ncard; omega) (hd' i) (hD i) had hc'
    exact tri_contract_not_three hc (by omega) (ht i) (hT i) hat h
  induction a using Fin.addCases with
  | left i => exact both i (by simp [T, sp]) (by simp [D, sp]) ha
  | right i => exact both i (by simp [T, rim]) (by simp [D, rim]) ha

theorem wheelLaws (M : Matroid α) : WheelLaws M := by
  rintro r hr ⟨W, l, hw, rfl⟩
  have : NeZero r := ⟨by omega⟩
  refine ⟨binary_map l ⟨r, _, hw.2⟩, ?_, (connected_map l 3).mpr (standardWheel_connected hr hw),
    fun h ↦ standardWheel_noReduction hr hw ((reduction_map W l).mp h)⟩
  rw [Matroid.mapEmbedding_ground_eq, rank_image l Subset.rfl, standardWheel_rank hw]

end Wheels

section Essential

/-- A cut with both shores named, for comparing cuts in different minors. -/
private structure Shores (E A B : Set α) : Prop where
  left : A ⊆ E
  other : E \ A = B

omit [Fintype α] in
private theorem Shores.flip {E A B : Set α} (h : Shores E A B) : Shores E B A := by
  rw [← h.other]
  exact ⟨sdiff_subset, sdiff_sdiff_cancel_left h.left⟩

private theorem Shores.card_add {E A B : Set α} (h : Shores E A B) :
    A.ncard + B.ncard = E.ncard := by
  rw [← h.other, add_comm, ncard_sdiff_add_ncard_of_subset h.left]

omit [Fintype α] in
private theorem Shores.disj {E A B : Set α} (h : Shores E A B) : Disjoint A B :=
  h.other ▸ disjoint_sdiff_right

omit [Fintype α] in
private theorem Shores.covers {E A B : Set α} (h : Shores E A B) : A ∪ B = E := by
  rw [← h.other, union_sdiff_cancel h.left]

private theorem Shores.cut_rank {A B : Set α} (h : Shores M.E A B) (hc : KConnected 3 M)
    {j : ℕ} (hj : j < 3) (ha : j ≤ A.ncard) (hb : j ≤ B.ncard) :
    rank M M.E + j ≤ rank M A + rank M B := by
  rw [← h.other] at hb ⊢
  have he := cut_lower hc hj h.left ha hb
  have := rank_ground_le M h.left
  unfold connectivity at he
  omega

omit [Fintype α] in
private theorem Shores.restore {E A B : Set α} (h : Shores (E \ {e}) A B) (he : e ∈ E) :
    Shores E (insert e A) B := by
  refine ⟨insert_subset he (h.left.trans sdiff_subset), ?_⟩
  rw [← h.other]
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  tauto

omit [Fintype α] in
private theorem Shores.fresh {E A B : Set α} (h : Shores (E \ {e}) A B) : e ∉ A :=
  fun he ↦ (h.left he).2 rfl

private abbrev Triangle (M : Matroid α) (T : Set α) := M.IsCircuit T ∧ T.ncard = 3

private theorem three_dep {T : Set α} (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    (hT : M.Dep T) (hcard : T.ncard = 3) : Triangle M T := by
  refine ⟨Matroid.isCircuit_iff_forall_ssubset.mpr ⟨hT, fun {I} hI ↦ ?_⟩, hcard⟩
  have := ncard_lt_ncard hI T.toFinite
  exact small_indep hc hn (hI.subset.trans hT.subset_ground) (by omega)

/-- A 2-separation of a deletion recorded in the original rank function. -/
private structure DeleteCut (M : Matroid α) (e : α) (A B : Set α) : Prop extends Shores (M.E \ {e}) A B where
  card_left : 2 ≤ A.ncard
  card_right : 2 ≤ B.ncard
  rank_sum : rank M A + rank M B = rank M M.E + 1

omit [Fintype α] in
private theorem DeleteCut.flip {A B : Set α} (h : DeleteCut M e A B) : DeleteCut M e B A :=
  ⟨h.toShores.flip, h.card_right, h.card_left, (add_comm ..).trans h.rank_sum⟩

private theorem delete_cut (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard) (he : e ∈ M.E)
    (hbad : ¬ KConnected 3 (M.delete {e})) : ∃ A B, DeleteCut M e A B := by
  classical
  let L := M.delete {e}
  have hE : L.E = M.E \ {e} := rfl
  have hco : M.Coindep {e} := small_indep ((kConnected_dual 3 M).mpr hc)
    (by change 4 ≤ M.E.ncard; omega) (singleton_subset_iff.mpr he) (by simp)
  have hground : rank L L.E = rank M M.E := (rank_delete M Subset.rfl).trans (ground_rank_delete hco)
  change ¬ (∀ j < 3, ∀ A, ¬ IsSeparation j L A) at hbad
  push Not at hbad
  obtain ⟨j, hj, A, hA, hjA, hjB, hlt⟩ := hbad
  let B := L.E \ A
  have part : Shores (M.E \ {e}) A B := ⟨hA, rfl⟩
  change j ≤ B.ncard at hjB
  change rank L A + rank L B - rank L L.E < j at hlt
  rw [hground, rank_delete M hA, rank_delete M part.flip.left] at hlt
  have hsize := part.card_add
  have hsurv := ncard_sdiff_singleton_add_one he
  have lower {S T : Set α} (p : Shores (M.E \ {e}) S T)
      (hS : 0 < S.ncard) (hT : 2 ≤ T.ncard) :
      rank M M.E + 2 ≤ rank M (insert e S) + rank M T :=
    (p.restore he).cut_rank hc (by decide) (by rw [ncard_insert_of_notMem p.fresh]; omega) hT
  have large {S T : Set α} (p : Shores (M.E \ {e}) S T)
      (hs : j ≤ S.ncard) (ht : j ≤ T.ncard)
      (hr : rank M S + rank M T - rank M M.E < j) : 2 ≤ S.ncard := by
    by_contra! hsmall
    have hsizes := p.card_add
    have hb := lower p (by omega) (by omega)
    have := rank_insert_le M e S
    omega
  have hS := large part hjA hjB hlt
  have hT := large part.flip hjB hjA (by simpa [add_comm] using hlt)
  have hh := lower part (by omega) hT
  have := rank_insert_le M e A
  exact ⟨A, B, part, hS, hT, by omega⟩

private theorem DeleteCut.rank_restore {A B : Set α} (h : DeleteCut M e A B)
    (hc : KConnected 3 M) (he : e ∈ M.E) : rank M (insert e A) = rank M A + 1 := by
  have ha := h.card_left
  have hl := (h.toShores.restore he).cut_rank hc (by decide : 2 < 3)
    (by rw [ncard_insert_of_notMem h.toShores.fresh]; omega) h.card_right
  have hr := h.rank_sum
  have := rank_insert_le M e A
  omega

private theorem DeleteCut.triad_of_two {A B : Set α} (h : DeleteCut M e A B)
    (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard) (he : e ∈ M.E) (ha : A.ncard = 2) :
    Triangle M.dual (insert e A) := by
  have hs := h.toShores.restore he
  have hcard : (insert e A).ncard = 3 := by rw [ncard_insert_of_notMem h.toShores.fresh, ha]
  have hsmall := small_indep hc (by omega) (h.left.trans sdiff_subset) ha.le
  have hdual := rank_dual M hs.left
  rw [hs.other, hcard] at hdual
  have hr := h.rank_sum
  rw [indep_iff_rank.mp hsmall, ha] at hr
  apply three_dep ((kConnected_dual 3 M).mpr hc) (by change 4 ≤ M.E.ncard; omega) _ hcard
  apply (Matroid.not_indep_iff (M := M.dual) hs.left).mp
  rw [indep_iff_rank, hcard]
  omega

private theorem dual_full_rank (M : Matroid α) : rank M.dual M.E + rank M M.E = M.E.ncard := by
  simpa [rank, Matroid.eRk_empty] using (rank_dual M (X := M.E) Subset.rfl)

private theorem DeleteCut.primal_rank_sum {A B : Set α} (h : DeleteCut M.dual e A B)
    (he : e ∈ M.E) : rank M (insert e A) + rank M (insert e B) = rank M M.E + 2 := by
  have p : Shores (M.E \ {e}) A B := h.toShores
  have hl := rank_dual M (p.left.trans sdiff_subset)
  have hr := rank_dual M (p.flip.left.trans sdiff_subset)
  rw [(p.flip.restore he).flip.other] at hl
  rw [(p.restore he).flip.other] at hr
  have hD := h.rank_sum
  change rank M.dual A + rank M.dual B = rank M.dual M.E + 1 at hD
  have := p.card_add
  have := ncard_sdiff_singleton_add_one he
  have := dual_full_rank M
  omega

/-- Cardinalities of the two corners in one row of a pair of cuts. -/
private theorem Shores.split_card {E A B X : Set α} (p : Shores E A B) (hX : X ⊆ E) :
    (X ∩ A).ncard + (X ∩ B).ncard = X.ncard := by
  have hu : (X ∩ A) ∪ (X ∩ B) = X := by
    rw [← inter_union_distrib_left, p.covers, inter_eq_left.mpr hX]
  rw [← ncard_union_eq (p.disj.mono inter_subset_right inter_subset_right), hu]

/-- Opposite corners cannot both have two elements (Oxley 8.7.1 with k = 2). -/
private theorem small_corner {A B C D : Set α} (hc : KConnected 3 M) (he : e ∈ M.E)
    (h : DeleteCut M e A B) (h' : DeleteCut M.dual e C D) :
    (A ∩ C).ncard < 2 ∨ (B ∩ D).ncard < 2 := by
  by_contra! hb
  have p := h.toShores
  have q : Shores (M.E \ {e}) C D := h'.toShores
  have uncross {S T U V : Set α} (p : Shores (M.E \ {e}) S T) (q : Shores (M.E \ {e}) U V)
      (hS : 2 ≤ (S ∩ U).ncard) (hT : 2 ≤ (T ∩ V).ncard) :
      rank M M.E + 2 ≤ rank M (S ∩ U) + rank M (insert e (T ∪ V)) := by
    have hc₁ := (p.flip.restore he).flip.other
    have hc₂ := (q.flip.restore he).flip.other
    have hcompl : M.E \ (S ∩ U) = insert e (T ∪ V) := by
      rw [sdiff_inter, hc₁, hc₂]
      ext x
      simp only [mem_union, mem_insert_iff]
      tauto
    have hp : Shores M.E (S ∩ U) (insert e (T ∪ V)) :=
      ⟨inter_subset_left.trans (p.left.trans sdiff_subset), hcompl⟩
    exact hp.cut_rank hc (by decide) hS (hT.trans (ncard_le_ncard
      (inter_subset_left.trans (subset_union_left.trans (subset_insert ..)))))
  have hs₁ := uncross p q hb.1 hb.2
  have hs₂ := uncross p.flip q.flip hb.2 hb.1
  have subm {S U : Set α} (hf : e ∉ S) :
      rank M (insert e (S ∪ U)) + rank M (S ∩ U) ≤ rank M S + rank M (insert e U) := by
    have hu : S ∪ insert e U = insert e (S ∪ U) := by ext; simp
    have hi : S ∩ insert e U = S ∩ U := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff]
      grind only
    simpa only [hu, hi] using rank_submod M S (insert e U)
  have h₁ := subm (U := C) p.fresh
  have h₂ := subm (U := D) p.flip.fresh
  have := h.rank_sum
  have := h'.primal_rank_sum he
  omega

private theorem essential_triangle_or_triad (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    (he : e ∈ M.E) (hd : ¬ KConnected 3 (M.delete {e})) (hk : ¬ KConnected 3 (M.contract {e})) :
    (∃ T, Triangle M T ∧ e ∈ T) ∨ ∃ T, Triangle M.dual T ∧ e ∈ T := by
  have hc' := (kConnected_dual 3 M).mpr hc
  have hh : ¬ KConnected 3 (M.dual.delete {e}) := by
    rwa [← Matroid.dual_contract, kConnected_dual]
  obtain ⟨A,B,p⟩ := delete_cut hc hn he hd
  obtain ⟨C,D,q⟩ := delete_cut hc' hn he hh
  by_contra! hnone
  have large {N : Matroid α} {S T : Set α} (h : DeleteCut N e S T)
      (hcN : KConnected 3 N) (hnN : 6 ≤ N.E.ncard) (heN : e ∈ N.E)
      (hno : ∀ U, Triangle N.dual U → e ∉ U) : 3 ≤ S.ncard := by
    have hs := h.card_left
    by_contra! hlt
    exact hno _ (h.triad_of_two hcN hnN heN (by omega)) (mem_insert ..)
  have hA := large p hc hn he hnone.2
  have hB := large p.flip hc hn he hnone.2
  have hn' : ∀ U, Triangle M.dual.dual U → e ∉ U := by simpa using hnone.1
  have hC := large q hc' hn he hn'
  have hD := large q.flip hc' hn he hn'
  have x := small_corner hc he p q
  have y := small_corner hc he p q.flip
  have q' : Shores (M.E \ {e}) C D := q.toShores
  have a := q'.split_card p.left
  have b := q'.split_card p.flip.left
  have c := p.toShores.split_card q'.left
  have d := p.toShores.split_card q'.flip.left
  rw [inter_comm C A, inter_comm C B] at c
  rw [inter_comm D A, inter_comm D B] at d
  omega

omit [Fintype α] in
private theorem rank_closure (M : Matroid α) (X : Set α) : rank M (M.closure X) = rank M X :=
  congrArg ENat.toNat (M.eRk_closure_eq X)

private theorem rank_le_of_subset_closure {X Y : Set α} (h : X ⊆ M.closure Y) :
    rank M X ≤ rank M Y := (rank_mono M h).trans_eq (rank_closure M Y)

omit [Fintype α] in
private theorem rank_insert_cl {e : α} {X : Set α} (he : e ∈ M.closure X) :
    rank M (insert e X) = rank M X := by
  rw [← rank_closure M (insert e X), M.closure_insert_eq_of_mem_closure he, rank_closure]

private theorem mem_cl_of_rank_insert {e : α} {X : Set α} (he : e ∈ M.E)
    (h : rank M (insert e X) = rank M X) : e ∈ M.closure X := by
  by_contra hn
  have heq := Matroid.eRk_insert_eq_add_one (show e ∈ M.E \ M.closure X from ⟨he, hn⟩)
  rw [← cast_rank, ← cast_rank, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at heq
  omega

private theorem DeleteCut.not_cl {A B : Set α} (p : DeleteCut M e A B)
    (hc : KConnected 3 M) (he : e ∈ M.E) : e ∉ M.closure A := by
  intro hx
  have := p.rank_restore hc he
  have := rank_insert_cl hx
  omega

omit [Fintype α] in
private theorem Shores.restoreSet {E A B D : Set α} (p : Shores (E \ D) A B) (hD : D ⊆ E) :
    Shores E (A ∪ D) B := by
  refine ⟨union_subset (p.left.trans sdiff_subset) hD, ?_⟩
  rw [← p.other]
  ext x
  simp only [mem_sdiff, mem_union]
  tauto

private theorem conn_delete_rank {D A B : Set α} (p : Shores (M.E \ D) A B) (hD : M.Coindep D) :
    connectivity (M.delete D) A = rank M A + rank M B - rank M M.E := by
  rw [connectivity, Matroid.delete_ground, p.other, rank_delete M p.left,
    rank_delete M p.flip.left, rank_delete M Subset.rfl, ground_rank_delete hD]

private theorem conn_delete_eq_of_cl {D R : Set α} (hD : M.Coindep D)
    (hR : R ⊆ M.E \ D) (hcl : D ⊆ M.closure ((M.E \ D) \ R)) :
    connectivity (M.delete D) R = connectivity M R := by
  let S := (M.E \ D) \ R
  have p : Shores (M.E \ D) R S := ⟨hR, rfl⟩
  have he := (p.flip.restoreSet hD.subset_ground).flip.other
  have hse : S ⊆ M.E := sdiff_subset.trans sdiff_subset
  have hr := (rank_mono M (subset_union_left (s := S) (t := D))).antisymm'
    (rank_le_of_subset_closure (union_subset (M.subset_closure S hse) hcl))
  rw [conn_delete_rank p hD, connectivity, he, hr]

private theorem triad_of_complement {U : Set α} (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    (hU : U ⊆ M.E) (hcard : U.ncard = 3) (hr : rank M (M.E \ U) < rank M M.E) :
    Triangle M.dual U := by
  apply three_dep ((kConnected_dual 3 M).mpr hc) (by change 4 ≤ M.E.ncard; omega) _ hcard
  apply (Matroid.not_indep_iff (M := M.dual) hU).mp
  rw [indep_iff_rank]
  have := rank_dual M hU
  omega

omit [Fintype α] in
private theorem triangle_span {g : α} (t : M.IsCircuit {e,f,g}) (hef : e ≠ f) (heg : e ≠ g) :
    e ∈ M.closure {f,g} := by
  have h := t.mem_closure_sdiff_singleton_of_mem (mem_insert e {f,g})
  have heq : ({e,f,g} : Set α) \ {e} = {f,g} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    grind only
  rwa [heq] at h

private theorem triangle_double_connected {g : α} (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    (hef : e ≠ f) (hEF : ({e,f} : Set α) ⊆ M.E) (hg : g ∈ M.E \ {e,f})
    (hecl : e ∈ M.closure {f,g}) (hno : ∀ T, Triangle M.dual T → e ∉ T) :
    KConnected 2 (M.delete {e,f}) := by
  let H := M.delete {e,f}
  have hp : M.Coindep {e,f} := small_indep ((kConnected_dual 3 M).mpr hc)
    (by change 4 ≤ M.E.ncard; omega) hEF (ncard_pair hef).le
  have positive {A B : Set α} (p : Shores H.E A B) (hgA : g ∈ A) (hB : B.Nonempty) :
      rank M M.E < rank M A + rank M B := by
    by_contra! hle
    have hs := p.restoreSet hEF
    have hr : rank M (A ∪ {e,f}) ≤ rank M A + 1 := by
      have cl : e ∈ M.closure (insert f A) :=
        M.closure_subset_closure (pair_subset (mem_insert ..) (mem_insert_of_mem _ hgA)) hecl
      have eq : A ∪ {e,f} = insert e (insert f A) := by ext; simp
      rw [eq, rank_insert_cl cl]
      exact rank_insert_le M f A
    have hfs : Disjoint A ({e,f} : Set α) := subset_sdiff.mp p.left |>.2
    have hcard := ncard_union_eq hfs
    rw [ncard_pair hef] at hcard
    have hsmall : B.ncard ≤ 1 := by
      by_contra! hb
      have hh := hs.cut_rank hc (by decide : 2 < 3) (by omega) hb
      omega
    have hb1 : B.ncard = 1 := by have := hB.ncard_pos; omega
    let U := B ∪ {e,f}
    have hq : Shores M.E U A := p.flip.restoreSet hEF
    have hdis : Disjoint B ({e,f} : Set α) := (subset_sdiff.mp p.flip.left).2
    have hcU : U.ncard = 3 := by change (B ∪ {e,f}).ncard = 3; rw [ncard_union_eq hdis, hb1, ncard_pair hef]
    have rb := indep_iff_rank.mp (small_indep hc (by omega) (p.flip.left.trans sdiff_subset) (by omega))
    apply hno U (triad_of_complement hc hn hq.left hcU (by rw [hq.other]; omega))
    exact Or.inr (mem_insert ..)
  rw [twoConnected_iff]
  intro A hA hnA hnB
  let B := H.E \ A
  have p : Shores H.E A B := ⟨hA, rfl⟩
  rw [conn_delete_rank p hp]
  by_cases hgA : g ∈ A
  · have := positive p hgA hnB
    omega
  · have := positive p.flip (show g ∈ B from ⟨hg, hgA⟩) hnA
    omega

private theorem oriented_delete_cut {g : α} (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    (he : e ∈ M.E) (hf : f ∈ M.E \ {e}) (hg : g ∈ M.E \ {e}) (hecl : e ∈ M.closure {f,g})
    (hbad : ¬ KConnected 3 (M.delete {e})) :
    ∃ A B, DeleteCut M e A B ∧ g ∈ A ∧ f ∈ B := by
  obtain ⟨U,V,p⟩ := delete_cut hc hn he hbad
  have oriented {A B : Set α} (q : DeleteCut M e A B) (hfB : f ∈ B) : g ∈ A := by
    by_contra hnA
    have hgB : g ∈ B := q.other ▸ ⟨hg, hnA⟩
    exact q.flip.not_cl hc he (M.closure_subset_closure (pair_subset hfB hgB) hecl)
  by_cases hfU : f ∈ U
  · exact ⟨V, U, p.flip, oriented p.flip hfU, hfU⟩
  have hfV : f ∈ V := p.other ▸ ⟨hf, hfU⟩
  exact ⟨U, V, p, oriented p hfV, hfV⟩

private theorem trim_cut {A B : Set α} (p : DeleteCut M e A B) (hf : f ∈ B)
    (hco : M.Coindep {e,f}) (hconn : KConnected 2 (M.delete {e,f})) :
    Shores (M.E \ {e,f}) A (B \ {f}) ∧ connectivity (M.delete {e,f}) A = 1 ∧
      f ∈ M.closure (B \ {f}) := by
  have hfA : f ∉ A := fun h ↦ p.toShores.disj.le_bot ⟨h, hf⟩
  have part : Shores (M.E \ {e,f}) A (B \ {f}) := by
    constructor
    · intro x hx
      obtain ⟨hg, hne⟩ := p.left hx
      exact ⟨hg, fun hm ↦ (mem_insert_iff.mp hm).elim hne (fun heq ↦ hfA (heq ▸ hx))⟩
    · rw [← p.other]
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
  have ha := p.card_left
  have hb := p.card_right
  have hsurv := ncard_sdiff_singleton_add_one hf
  have hl := (twoConnected_iff _).mp hconn A part.left ((ncard_pos A.toFinite).mp (by omega))
    (by change (((M.E \ {e,f}) \ A)).Nonempty; rw [part.other, ← ncard_pos]; omega)
  have hval := conn_delete_rank part hco
  have hle := rank_mono M (sdiff_subset (s := B) (t := {f}))
  have hs := p.rank_sum
  refine ⟨part, by omega, mem_cl_of_rank_insert (p.toShores.flip.left hf).1 ?_⟩
  rw [insert_sdiff_singleton, insert_eq_of_mem hf]
  omega

private theorem submod_corners {H : Matroid α} {A B C D : Set α}
    (p : Shores H.E A B) (q : Shores H.E C D) :
    connectivity H (A ∩ C) + connectivity H (B ∩ D) ≤ connectivity H A + connectivity H C := by
  have hs := (connectivityLaws H A p.left).2.2 C q.left
  have hz := (connectivityLaws H (A ∪ C) (union_subset p.left q.left)).1
  have he : H.E \ (A ∪ C) = B ∩ D := by
    rw [← p.other, ← q.other]
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  rw [he] at hz
  rw [← hz, add_comm] at hs
  exact hs

/-- Tutte's triangle lemma, in the form required for an all-essential matroid. -/
private theorem triangle_lemma {g : α} (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    (ht : M.IsCircuit {e,f,g}) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hde : ¬ KConnected 3 (M.delete {e})) (hdf : ¬ KConnected 3 (M.delete {f})) :
    ∃ T, Triangle M.dual T ∧ e ∈ T := by
  classical
  by_contra! hno
  let H := M.delete {e,f}
  have hEF : ({e,f} : Set α) ⊆ M.E := (by
    exact pair_subset (ht.subset_ground (by simp)) (ht.subset_ground (by simp)))
  have heE := hEF (mem_insert e {f})
  have hfE := hEF (by simp : f ∈ ({e,f} : Set α))
  have hgE := ht.subset_ground (by simp : g ∈ ({e,f,g} : Set α))
  have hg : g ∈ H.E := ⟨hgE, by simp [heg.symm, hfg.symm]⟩
  have hecl := triangle_span ht hef heg
  have ht' : M.IsCircuit {f,e,g} := by rwa [insert_comm]
  have hfcl := triangle_span ht' hef.symm hfg
  have hconn := triangle_double_connected hc hn hef hEF hg hecl hno
  have hco : M.Coindep {e,f} := small_indep ((kConnected_dual 3 M).mpr hc)
    (by change 4 ≤ M.E.ncard; omega) hEF (ncard_pair hef).le
  obtain ⟨A,B',p,hgA,hfB⟩ := oriented_delete_cut hc hn heE ⟨hfE, hef.symm⟩ ⟨hgE, heg.symm⟩ hecl hde
  obtain ⟨C,D',q,hgC,heD⟩ := oriented_delete_cut hc hn hfE ⟨heE, hef⟩ ⟨hgE, hfg.symm⟩ hfcl hdf
  let B := B' \ {f}
  let D := D' \ {e}
  obtain ⟨pH, hpval, hfBcl⟩ := trim_cut p hfB hco hconn
  obtain ⟨qH', hqval', heDcl⟩ := trim_cut q heD (by rwa [pair_comm f e]) (by rwa [pair_comm f e])
  have qH : Shores H.E C D := by simpa only [H, D, Matroid.delete_ground, pair_comm f e] using qH'
  have hqval : connectivity H C = 1 := by simpa only [pair_comm f e] using hqval'
  change Shores H.E A B at pH
  change connectivity H A = 1 at hpval
  change f ∈ M.closure B at hfBcl
  change e ∈ M.closure D at heDcl
  have lower {R : Set α} (hR : R ⊆ H.E) (hefR : {e,f} ⊆ M.closure (H.E \ R))
      (j : ℕ) (hj : j < 3) (hr : j ≤ R.ncard) : j ≤ connectivity H R := by
    rw [conn_delete_eq_of_cl hco hR hefR]
    apply cut_lower hc hj (hR.trans sdiff_subset) hr
    have hs : {e,f} ⊆ M.E \ R := fun x hx ↦ ⟨hEF hx, fun hxR ↦ (hR hxR).2 hx⟩
    have := ncard_le_ncard hs
    rw [ncard_pair hef] at this
    omega
  have opp {S T U : Set α} (hs : S ⊆ H.E) (hd : Disjoint S T) : S ⊆ H.E \ (T ∩ U) :=
    fun x hx ↦ ⟨hs hx, fun hm ↦ hd.le_bot ⟨hx, hm.1⟩⟩
  have opp' {S T U : Set α} (hs : S ⊆ H.E) (hd : Disjoint S U) : S ⊆ H.E \ (T ∩ U) :=
    fun x hx ↦ ⟨hs hx, fun hm ↦ hd.le_bot ⟨hx, hm.2⟩⟩
  have clp : {e,f} ⊆ M.closure (H.E \ (A ∩ C)) := pair_subset
    (M.closure_subset_closure (opp' qH.flip.left qH.disj.symm) heDcl)
    (M.closure_subset_closure (opp pH.flip.left pH.disj.symm) hfBcl)
  have hsne : (B ∩ D).Nonempty := by
    by_contra hnBD
    have hs : B ⊆ C := by
      intro i hi
      by_contra hiC
      have hiD := qH.other ▸ (show i ∈ H.E \ C from ⟨pH.flip.left hi, hiC⟩)
      exact hnBD ⟨i, hi, hiD⟩
    exact q.not_cl hc hfE (M.closure_subset_closure hs hfBcl)
  have hgP : g ∈ A ∩ C := ⟨hgA,hgC⟩
  have hpos := (twoConnected_iff H).mp hconn (B ∩ D) (inter_subset_left.trans pH.flip.left) hsne
    (show (H.E \ (B ∩ D)).Nonempty from ⟨g, hg, fun h ↦ pH.disj.le_bot ⟨hgA, h.1⟩⟩)
  have hp := submod_corners pH qH
  rw [hpval, hqval] at hp
  have hP : (A ∩ C).ncard ≤ 1 := by
    by_contra! hn
    have := lower (inter_subset_left.trans pH.left) clp 2 (by decide) hn
    omega
  have hA : 3 ≤ A.ncard := by
    have := p.card_left
    by_contra! hlt
    exact hno _ (p.triad_of_two hc hn heE (by omega)) (mem_insert ..)
  have hC := q.card_left
  have ha := qH.split_card pH.left
  have hb := pH.split_card qH.left
  rw [inter_comm C A, inter_comm C B] at hb
  have clq : {e,f} ⊆ M.closure (H.E \ (A ∩ D)) := by
    have hf : f ∈ M.closure (H.E \ (A ∩ D)) := M.closure_subset_closure
      (opp pH.flip.left pH.disj.symm) hfBcl
    have hcg : C ⊆ H.E \ (A ∩ D) := opp' qH.left qH.disj
    have hgcl := M.mem_closure_of_mem' (show g ∈ H.E \ (A ∩ D) from hcg hgC)
      (show g ∈ M.E from hgE)
    exact pair_subset (M.closure_subset_closure_of_subset_closure (pair_subset hf hgcl) hecl) hf
  have clr : {e,f} ⊆ M.closure (H.E \ (B ∩ C)) := by
    have he : e ∈ M.closure (H.E \ (B ∩ C)) :=
      M.closure_subset_closure (opp' qH.flip.left qH.disj.symm) heDcl
    have hag : A ⊆ H.E \ (B ∩ C) := opp pH.left pH.disj
    have hgcl := M.mem_closure_of_mem' (show g ∈ H.E \ (B ∩ C) from hag hgA) hgE
    exact pair_subset he (M.closure_subset_closure_of_subset_closure (pair_subset he hgcl) hfcl)
  have hq := lower (inter_subset_left.trans pH.left) clq 2 (by decide) (by omega)
  have hr := lower (inter_subset_left.trans pH.flip.left) clr 1 (by decide) (by omega)
  have hq' := submod_corners pH qH.flip
  have hdval := (connectivityLaws H C qH.left).1
  rw [qH.other] at hdval
  rw [hpval, hdval, hqval] at hq'
  omega

end Essential

section Recognition

open Submodule Module
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {v : α → V}

omit [FiniteDimensional F V] in
private theorem simple_rep (h : VectorRep v M) (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) :
    InjOn v M.E ∧ ∀ x ∈ M.E, v x ≠ 0 := by
  constructor
  · intro x hx y hy heq
    by_contra hne
    have hs := pair_subset hx hy
    have hp := small_indep hc hn hs (ncard_pair hne).le
    exact hne (((h _ hs).mp hp).injOn (mem_insert x {y}) (by simp) heq)
  · intro x hx
    have hs := singleton_subset_iff.mpr hx
    exact ((h _ hs).mp (small_indep hc hn hs (by simp))).ne_zero rfl

omit [Fintype α] [FiniteDimensional F V] in
private theorem wheel_of_embedding {r : ℕ} (hr : 3 ≤ r) (h : VectorRep v M)
    (l : Fin (r+r) ↪ α) (hE : range l = M.E) (g : (Fin r → F) →ₗ[F] V)
    (hg : Function.Injective g) (hv : ∀ i, v (l i) = g ((wheelMatrix r).col i)) : IsWheel M := by
  obtain ⟨W, hw, _⟩ := existsUnique_standardWheel r
  refine ⟨r, hr, W, l, hw, ?_⟩
  apply Matroid.ext_indep (by rw [Matroid.mapEmbedding_ground_eq, hw.1, image_univ, hE])
  intro Y hY
  have heY : Y ⊆ M.E := by simpa only [Matroid.mapEmbedding_ground_eq, hw.1, image_univ, hE] using hY
  obtain ⟨X, hX, rfl⟩ := subset_image_iff.mp hY
  rw [Matroid.mapEmbedding, Matroid.map_image_indep_iff hX, hw.2 X hX, h _ heY]
  have eqv : LinearIndepOn F (v ∘ l) X ↔ LinearIndepOn F (g ∘ (wheelMatrix r).col) X :=
    linearIndepOn_congr (fun i _ ↦ hv i)
  have hi : LinearIndepOn F (v ∘ l) X ↔ LinearIndepOn F (wheelMatrix r).col X :=
    eqv.trans
      (g.linearIndepOn_iff_of_injOn hg.injOn)
  exact hi.symm.trans ⟨fun h ↦ h.image_of_comp l v, fun h ↦ h.comp_of_image l.injective.injOn⟩

private theorem rank_size_rep (h : VectorRep v M) :
    ∃ w : α → Fin (rank M M.E) → F, VectorRep w M := by
  classical
  let S := span F (v '' M.E)
  let y (x : α) : S := if hx : x ∈ M.E then ⟨v x, subset_span (mem_image_of_mem v hx)⟩ else 0
  let b := (finBasis F S).equivFun
  rw [rank_vectors h (X := M.E) Subset.rfl]
  refine ⟨b ∘ y, fun X hX ↦ (h X hX).trans ?_⟩
  have hxy : EqOn v (S.subtype ∘ y) X := fun x hx ↦ by simp [y, hX hx]
  exact (linearIndepOn_congr hxy).trans ((S.subtype.linearIndepOn_iff_of_injOn
    Subtype.val_injective.injOn).trans (b.toLinearMap.linearIndepOn_iff_of_injOn b.injective.injOn).symm)

private theorem six_rank_lower (hb : Binary M) (hc : KConnected 3 M) (hn : M.E.ncard = 6) :
    3 ≤ rank M M.E := by
  obtain ⟨_, A, hA⟩ := hb
  obtain ⟨v, h⟩ := rank_size_rep (v := A.col) hA
  have hinj := (simple_rep h hc (by omega)).1
  have hle := ncard_le_ncard (subset_univ (v '' M.E))
  rw [hinj.ncard_image, hn, ncard_univ] at hle
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  by_contra! hh
  have hbnd := Nat.pow_le_pow_right (by decide : 0 < 2) (show rank M M.E ≤ 2 by omega)
  change 6 ≤ 2 ^ rank M M.E at hle
  omega

private abbrev V₃ := Fin 3 → F

private theorem missing_point {Y : Set V₃} (hc : Y.ncard = 6) (hz : 0 ∉ Y) :
    ∃ m : V₃, m ≠ 0 ∧ ∀ x, x ∈ Y ↔ x ≠ 0 ∧ x ≠ m := by
  classical
  have hcard : (univ : Set V₃).ncard = 8 := by simp [V₃, F, ZMod.card]
  have hc' := ncard_sdiff_add_ncard_of_subset (subset_univ (insert (0 : V₃) Y))
  rw [hcard, ncard_insert_of_notMem hz, hc] at hc'
  obtain ⟨m,hm⟩ := ncard_eq_one.mp (show (univ \ insert (0 : V₃) Y).ncard = 1 by omega)
  have hem (x : V₃) : x = m ↔ x ≠ 0 ∧ x ∉ Y := by
    change x ∈ ({m} : Set V₃) ↔ _
    rw [← hm]
    simp
  refine ⟨m, ((hem m).mp rfl).1, fun x ↦ ?_⟩
  have hmem := hem x
  by_cases hx : x = 0 <;> by_cases hy : x ∈ Y <;> simp_all

private theorem regular_action {u w : V₃} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ g : V₃ ≃ₗ[F] V₃, g u = w := by
  let f := LinearEquiv.toSpanNonzeroSingleton F V₃ u hu
  let f' := LinearEquiv.toSpanNonzeroSingleton F V₃ w hw
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans f')
  refine ⟨g, ?_⟩
  have he := (hg (f 1)).symm
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at he
  simpa [f,f'] using he

/-- A six-element simple cosimple binary matroid has rank three. Its columns are all the
nonzero vectors of the binary three-space with one point omitted. -/
private theorem wheel_of_six (hb : Binary M) (hc : KConnected 3 M) (hn : M.E.ncard = 6) :
    IsWheel M := by
  classical
  have hr := six_rank_lower hb hc hn
  have hd := six_rank_lower (binary_dual hb) ((kConnected_dual 3 M).mpr hc) hn
  change 3 ≤ rank M.dual M.E at hd
  have ht := dual_full_rank M
  obtain ⟨_, A, hA⟩ := hb
  have hv := rank_size_rep (v := A.col) hA
  rw [show rank M M.E = 3 by omega] at hv
  obtain ⟨v,hv⟩ := hv
  obtain ⟨hi,hz⟩ := simple_rep hv hc (by omega)
  let a := (wheelMatrix 3).col
  have hw := wheel_cols_simple (r := 3) le_rfl
  have hnc : (range a).ncard = 6 := by rw [ncard_range_of_injective hw.1]; simp
  obtain ⟨u,hu,hU⟩ := missing_point hnc (fun ⟨i,hi⟩ ↦ hw.2 i hi)
  obtain ⟨w,hw0,hW⟩ := missing_point ((hi.ncard_image).trans hn)
    (fun ⟨i,hi,he⟩ ↦ hz i hi he)
  obtain ⟨g,hg⟩ := regular_action hu hw0
  have hex (i : Fin (3+3)) : ∃ x ∈ M.E, v x = g (a i) := by
    apply (hW _).mpr
    have hgood := (hU _).mp (mem_range_self i)
    exact ⟨(map_ne_zero_iff g g.injective).mpr hgood.1, fun he ↦ hgood.2 (g.injective (he.trans hg.symm))⟩
  choose l hle hl using hex
  have hinj : Function.Injective l := fun x y he ↦ hw.1 (g.injective
    ((hl x).symm.trans ((congrArg v he).trans (hl y))))
  let lab : Fin (3+3) ↪ α := ⟨l, hinj⟩
  have hE : range lab = M.E := by
    apply eq_of_subset_of_ncard_le (range_subset_iff.mpr hle)
    rw [hn, ncard_range_of_injective hinj]
    simp
  exact wheel_of_embedding le_rfl hv lab hE g.toLinearMap g.injective hl

private theorem label_triple {T : Set α} (hT : T.ncard = 3) {x : α} (hx : x ∈ T) :
    ∃ a b, x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ T = {x,a,b} := by
  have := ncard_sdiff_singleton_add_one hx
  obtain ⟨a,b,hab,he⟩ := ncard_eq_two.mp (show (T \ {x}).ncard = 2 by omega)
  have ha : a ∈ T \ {x} := he ▸ mem_insert a {b}
  have hb : b ∈ T \ {x} := he ▸ (show b ∈ ({a,b} : Set α) by simp)
  refine ⟨a,b,Ne.symm ha.2,Ne.symm hb.2,hab, ?_⟩
  rw [← he, insert_sdiff_singleton, insert_eq_of_mem hx]

private theorem essential_both (hc : KConnected 3 M) (hn : 6 ≤ M.E.ncard)
    (hbad : ¬ HasThreeConnectedReduction M) (he : e ∈ M.E) :
    (∃ T, Triangle M T ∧ e ∈ T) ∧ ∃ D, Triangle M.dual D ∧ e ∈ D := by
  have bad {x} (hx : x ∈ M.E) :=
    (not_or.mp (show ¬ (KConnected 3 (M.delete {x}) ∨ KConnected 3 (M.contract {x})) from
      fun h ↦ hbad ⟨x,hx,h⟩))
  have both {P : Matroid α} (hp : KConnected 3 P) (hnP : 6 ≤ P.E.ncard)
      (h : ∀ x ∈ P.E, ¬ KConnected 3 (P.delete {x})) :
      (∃ T, Triangle P T ∧ e ∈ T) → ∃ D, Triangle P.dual D ∧ e ∈ D := by
    rintro ⟨T, ht, heT⟩
    obtain ⟨f, g, hef, heg, hfg, rfl⟩ := label_triple ht.2 heT
    exact triangle_lemma hp hnP ht.1 hef heg hfg (h e (ht.1.subset_ground (by simp)))
      (h f (ht.1.subset_ground (by simp)))
  rcases essential_triangle_or_triad hc hn he (bad he).1 (bad he).2 with h | h
  · exact ⟨h, both hc hn (fun _ hx ↦ (bad hx).1) h⟩
  have h' := both ((kConnected_dual 3 M).mpr hc) hn (fun x hx ↦ by
    rw [← Matroid.dual_contract, kConnected_dual]
    exact (bad hx).2) h
  exact ⟨by simpa using h', h⟩

private theorem triple_of_pair {T : Set α} (ht : T.ncard = 3) {a b : α}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ T = {a,b,c} := by
  have hs := pair_subset ha hb
  have hn := ncard_sdiff_add_ncard_of_subset hs
  rw [ncard_pair hab, ht] at hn
  obtain ⟨c,hc⟩ := ncard_eq_one.mp (show (T \ {a,b}).ncard = 1 by omega)
  have hcT : c ∈ T \ {a,b} := hc ▸ mem_singleton _
  have hc' : c ≠ a ∧ c ≠ b := by simpa using hcT.2
  refine ⟨c,hc'.1,hc'.2,?_⟩
  have he := union_sdiff_cancel hs
  rw [hc] at he
  rw [← he]
  ext x
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

private theorem triple_eq {T : Set α} (ht : T.ncard = 3) {a b c : α}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T = {a,b,c} :=
  (eq_of_subset_of_ncard_le (insert_subset ha (pair_subset hb hc))
    ((ncard_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩).ge.trans' ht.le)).symm

private theorem triangle_sum {a b c : α} (h : VectorRep v M) (ht : M.IsCircuit {a,b,c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : v c = v a + v b := by
  have he := circuit_sum_vectors h ht
  simp only [colSum, toFinset_insert, toFinset_singleton] at he
  rw [Finset.sum_insert (by simp [hab,hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, ← add_assoc] at he
  calc v c = (v a + v b + v c) + v c := by rw [he,zero_add]
       _ = v a + v b := by rw [add_assoc, f2_double, add_zero]

private theorem triangles_eq {T U : Set α} (hb : Binary M) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (ht : Triangle M T) (hu : Triangle M U) {a b : α}
    (ha : a ∈ T ∩ U) (hb' : b ∈ T ∩ U) (hab : a ≠ b) : T = U := by
  obtain ⟨_,A,hA⟩ := hb
  obtain ⟨c,hca,hcb,rfl⟩ := triple_of_pair ht.2 ha.1 hb'.1 hab
  obtain ⟨d,hda,hdb,rfl⟩ := triple_of_pair hu.2 ha.2 hb'.2 hab
  have hv := (triangle_sum (v := A.col) hA ht.1 hab hca.symm hcb.symm).trans
    (triangle_sum (v := A.col) hA hu.1 hab hda.symm hdb.symm).symm
  rw [(simple_rep (v := A.col) hA hc hn).1 (ht.1.subset_ground (by simp))
    (hu.1.subset_ground (by simp)) hv]

private theorem meet_two {T D : Set α} (hb : Binary M) (ht : Triangle M T)
    (hd : Triangle M.dual D) (h : (T ∩ D).Nonempty) : (T ∩ D).ncard = 2 := by
  obtain ⟨_,A,hA⟩ := hb
  obtain ⟨_,l,hl⟩ := (dual_cycle_vectors (v := A.col) hA D).mp (cycle_single hd.1)
  have he : Even (D ∩ T).ncard := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [trace_eval l (fun i hi ↦ hl i (ht.1.subset_ground hi)),
      circuit_sum_vectors (v := A.col) hA ht.1, map_zero]
  rw [inter_comm] at he
  obtain ⟨k,hk⟩ := he
  have := h.ncard_pos
  have := (ncard_le_ncard (inter_subset_left (s := T) (t := D))).trans ht.2.le
  omega

private abbrev Double (M : Matroid α) (x : α) :=
  ∃ T U, Triangle M T ∧ Triangle M U ∧ x ∈ T ∧ x ∈ U ∧ T ≠ U

private theorem double_inter {T U : Set α} (hb : Binary M) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (ht : Triangle M T) (hu : Triangle M U)
    (hx : e ∈ T ∩ U) (hne : T ≠ U) : T ∩ U = {e} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
  intro a ha
  exact Classical.byContradiction fun he ↦ hne (triangles_eq hb hc hn ht hu ha hx he)

private theorem double_union {T U : Set α} (hb : Binary M) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (ht : Triangle M T) (hu : Triangle M U)
    (hx : e ∈ T ∩ U) (hne : T ≠ U) :
    (T ∪ U).ncard = 5 ∧ rank M (T ∪ U) ≤ 3 ∧
    ∀ D, Triangle M.dual D → e ∈ D → D ⊆ T ∪ U := by
  have hi := double_inter hb hc hn ht hu hx hne
  have hcard := ncard_union_add_ncard_inter T U
  rw [hi, ncard_singleton, ht.2, hu.2] at hcard
  have hrs := indep_iff_rank.mp (small_indep hc hn
    (singleton_subset_iff.mpr (ht.1.subset_ground hx.1)) (by simp))
  have hr := rank_submod M T U
  rw [hi, hrs, ncard_singleton] at hr
  have hrt := circuit_rank ht.1
  have hru := circuit_rank hu.1
  rw [ht.2] at hrt
  rw [hu.2] at hru
  refine ⟨by omega, by omega, fun D hd heD ↦ ?_⟩
  have htd := meet_two hb ht hd ⟨e,hx.1,heD⟩
  have hud := meet_two hb hu hd ⟨e,hx.2,heD⟩
  obtain ⟨a,ha,hae⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < (T ∩ D).ncard) e
  obtain ⟨b,hb',hbe⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < (U ∩ D).ncard) e
  have hab : a ≠ b := fun eq ↦ hae (show a ∈ ({e} : Set α) from hi ▸ ⟨ha.1,eq ▸ hb'.1⟩)
  rw [triple_eq hd.2 heD ha.2 hb'.2 hae.symm hbe.symm hab]
  exact insert_subset (Or.inl hx.1) (pair_subset (Or.inl ha.1) (Or.inr hb'.1))

private theorem not_both_double (hb : Binary M) (hc : KConnected 3 M) (hn : 7 ≤ M.E.ncard)
    {x : α} (ht : Double M x) (hd : Double M.dual x) : False := by
  obtain ⟨T,U,ht,hu,hxt,hxu,hne⟩ := ht
  obtain ⟨D,C,hd,hc',hxd,hxc,hn'⟩ := hd
  obtain ⟨hsize,hr,hin⟩ := double_union hb hc (by omega) ht hu ⟨hxt,hxu⟩ hne
  obtain ⟨hsize',hr',_⟩ := double_union (binary_dual hb) ((kConnected_dual 3 M).mpr hc)
    (show 4 ≤ M.E.ncard by omega) hd hc' ⟨hxd,hxc⟩ hn'
  have heq := eq_of_subset_of_ncard_le (union_subset (hin D hd hxd) (hin C hc' hxc))
    (hsize.trans hsize'.symm).le
  rw [heq] at hr'
  have hE := union_subset ht.1.subset_ground hu.1.subset_ground
  have hsizeE := ncard_sdiff_add_ncard_of_subset hE
  have hl := cut_lower hc (j := 2) (by decide) hE (by omega) (by omega)
  have := connectivity_add_ncard M hE
  omega

private abbrev Covered (M : Matroid α) := ∀ x ∈ M.E, ∃ T, Triangle M T ∧ x ∈ T

/-- In a triangle and triad that meet, one of the two common labels is in two triangles.
The dual assertion puts the other common label in two triads. -/
private theorem hit_double (hb : Binary M) (hall : Covered M) {T D : Set α}
    (ht : Triangle M T) (hd : Triangle M.dual D) (hi : (T ∩ D).Nonempty) :
    ∃ x ∈ T ∩ D, Double M x := by
  obtain ⟨a,b,hab,hpair⟩ := ncard_eq_two.mp (meet_two hb ht hd hi)
  have ha : a ∈ T ∩ D := hpair ▸ mem_insert _ _
  have hb' : b ∈ T ∩ D := hpair ▸ (show b ∈ ({a,b} : Set α) by simp)
  obtain ⟨d,hda,hdb,heq⟩ := triple_of_pair hd.2 ha.2 hb'.2 hab
  have hdD : d ∈ D := by simp [heq]
  have hdT : d ∉ T := fun h ↦ (show d ∉ ({a,b} : Set α) by simp [hda,hdb]) (hpair ▸ ⟨h,hdD⟩)
  obtain ⟨U,hu,hdu⟩ := hall d (hd.1.subset_ground hdD)
  have hmeet := meet_two hb hu hd ⟨d,hdu,hdD⟩
  obtain ⟨x,hx,hxd⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < (U ∩ D).ncard) d
  have hxT : x ∈ T := by
    have hxD := hx.2
    rw [heq, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hxD
    rcases hxD with rfl | rfl | rfl
    · exact ha.1
    · exact hb'.1
    · exact (hxd rfl).elim
  exact ⟨x,⟨hxT,hx.2⟩,T,U,ht,hu,hxT,hx.1,fun h ↦ hdT (h ▸ hdu)⟩

omit [Fintype α] in
private theorem other_triangle {D : Set α} {x : α} (hd : Double M x) :
    ∃ C, Triangle M C ∧ x ∈ C ∧ C ≠ D := by
  obtain ⟨U,W,hu,hw,hxu,hxw,hne⟩ := hd
  by_cases h : U = D
  · exact ⟨W,hw,hxw,h ▸ hne.symm⟩
  exact ⟨U,hu,hxu,h⟩

/-- In the nonexceptional case each triangle contains two spokes and one rim. -/
private theorem split_triangle (hb : Binary M) (hc : KConnected 3 M) (hn : 7 ≤ M.E.ncard)
    (hts : Covered M) (hds : Covered M.dual) {T : Set α} (ht : Triangle M T) :
    ∃ a b d, a ≠ b ∧ Double M a ∧ Double M b ∧ Double M.dual d ∧ T = {a,b,d} := by
  obtain ⟨x,hx⟩ := ht.1.nonempty
  obtain ⟨D,hd,hxd⟩ := hds x (ht.1.subset_ground hx)
  obtain ⟨a,ha,ha2⟩ := hit_double hb hts ht hd ⟨x,hx,hxd⟩
  obtain ⟨d,hdi,hd2⟩ := hit_double (binary_dual hb) hds hd (by simpa using ht) ⟨x,hxd,hx⟩
  have had : a ≠ d := fun he ↦ not_both_double hb hc hn (he ▸ ha2) hd2
  obtain ⟨b,hba,hbd,hT⟩ := triple_of_pair ht.2 ha.1 hdi.2 had
  obtain ⟨C,hC,hdC,hne⟩ := other_triangle (D := D) hd2
  obtain ⟨y,hy,hy2⟩ := hit_double hb hts ht hC ⟨d,hdi.2,hdC⟩
  have hyd : y ≠ d := fun he ↦ not_both_double hb hc hn (he ▸ hy2) hd2
  have hya : y ≠ a := fun he ↦ hne (triangles_eq (binary_dual hb) ((kConnected_dual 3 M).mpr hc)
    (show 4 ≤ M.E.ncard by omega) hC hd ⟨he ▸ hy.2,ha.2⟩ ⟨hdC,hdi.1⟩ had)
  have hyb : y = b := by simpa [hT,hya,hyd] using hy.1
  exact ⟨a,b,d,hba.symm,ha2,hyb ▸ hy2,hd2,by rw [hT,pair_comm d b]⟩

private abbrev Spokes (M : Matroid α) := {x : α // Double M x}

private def spokeGraph (M : Matroid α) : SimpleGraph (Spokes M) where
  Adj x y := x ≠ y ∧ ∃ T, Triangle M T ∧ x.val ∈ T ∧ y.val ∈ T
  symm := ⟨fun _ _ ⟨hn,T,ht,hx,hy⟩ ↦ ⟨hn.symm,T,ht,hy,hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem other_spoke (hb : Binary M) (hc : KConnected 3 M) (hn : 7 ≤ M.E.ncard)
    (hts : Covered M) (hds : Covered M.dual) {T : Set α} (ht : Triangle M T)
    (x : Spokes M) : ∃ y : Spokes M, x ≠ y ∧ y.val ∈ T := by
  obtain ⟨a,b,d,hab,ha,hb',_,he⟩ := split_triangle hb hc hn hts hds ht
  by_cases h : x.val = a
  · exact ⟨⟨b,hb'⟩,fun eq ↦ hab (h.symm.trans (congrArg Subtype.val eq)), by simp [he]⟩
  exact ⟨⟨a,ha⟩,fun eq ↦ h (congrArg Subtype.val eq), by simp [he]⟩

private theorem spoke_cycle (hb : Binary M) (hc : KConnected 3 M) (hn : 7 ≤ M.E.ncard)
    (hts : Covered M) (hds : Covered M.dual) :
    ∃ r, 3 ≤ r ∧ Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph r) (spokeGraph M)) := by
  classical
  let G := spokeGraph M
  obtain ⟨u,hu⟩ := (ncard_pos M.E.toFinite).mp (by omega : 0 < M.E.ncard)
  obtain ⟨T,ht,_⟩ := hts u hu
  obtain ⟨a,_,_,_,ha,_⟩ := split_triangle hb hc hn hts hds ht
  have : Nonempty (Spokes M) := ⟨⟨a, ha⟩⟩
  have hdeg (x : Spokes M) : 2 ≤ G.degree x := by
    obtain ⟨T,U,ht,hu,hxt,hxu,hne⟩ := x.property
    obtain ⟨y,hxy,hyt⟩ := other_spoke hb hc hn hts hds ht x
    obtain ⟨z,hxz,hzu⟩ := other_spoke hb hc hn hts hds hu x
    apply Finset.one_lt_card_iff.mpr
    refine ⟨y,z,(G.mem_neighborFinset x y).mpr ⟨hxy,T,ht,hxt,hyt⟩,
      (G.mem_neighborFinset x z).mpr ⟨hxz,U,hu,hxu,hzu⟩, fun heq ↦ ?_⟩
    exact hne (triangles_eq hb hc (by omega) ht hu ⟨hxt,hxu⟩ ⟨hyt,heq ▸ hzu⟩
      (fun h ↦ hxy (Subtype.ext h)))
  have hs : ∑ _ : Spokes M, 2 ≤ ∑ x, G.degree x := Finset.sum_le_sum fun i _ ↦ hdeg i
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hs
  have hcard : Nat.card (Spokes M) ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, ncard_coe_finset]
    omega
  obtain ⟨w,p,hp⟩ := G.exists_isCycle_of_card_le hcard
  exact ⟨p.length,hp.three_le_length,(SimpleGraph.cycleGraph_isContained_iff hp.three_le_length).mpr
    ⟨w,p,hp,rfl⟩⟩

private structure WheelFan (M : Matroid α) (r : ℕ) [NeZero r] where
  s : Fin r ↪ α
  t : Fin r ↪ α
  distinct : ∀ i j, s i ≠ t j
  triangles : ∀ i, M.IsCircuit {s i,s (i+1),t i}
  triads : ∀ i, M.dual.IsCircuit {s i,t i,t (i-1)}

private theorem triad_one_spoke (hb : Binary M) (hc : KConnected 3 M) (hn : 7 ≤ M.E.ncard)
    (hts : Covered M) (hds : Covered M.dual) {D : Set α} (hd : Triangle M.dual D)
    {x y : α} (hx : x ∈ D) (hy : y ∈ D) (hxs : Double M x) (hys : Double M y) : x = y := by
  obtain ⟨a,b,d,_,ha,hb',_,he⟩ := split_triangle (binary_dual hb) ((kConnected_dual 3 M).mpr hc)
    (show 7 ≤ M.E.ncard from hn) hds (by simpa using hts) hd
  have only_spoke (z) (hz : z ∈ D) (hs : Double M z) : z = d := by
    have hza : z ≠ a := fun h ↦ not_both_double hb hc hn (h ▸ hs) ha
    have hzb : z ≠ b := fun h ↦ not_both_double hb hc hn (h ▸ hs) hb'
    simpa [he,hza,hzb] using hz
  exact (only_spoke _ hx hxs).trans (only_spoke _ hy hys).symm

/-- Every cycle in the spoke graph gives an alternating closed fan of triangles and triads. -/
private theorem cycle_fan (hb : Binary M) (hc : KConnected 3 M) (hn : 7 ≤ M.E.ncard)
    (hts : Covered M) (hds : Covered M.dual) {r : ℕ} [NeZero r] (hr : 3 ≤ r)
    (c : SimpleGraph.Copy (SimpleGraph.cycleGraph r) (spokeGraph M)) : Nonempty (WheelFan M r) := by
  classical
  let s : Fin r ↪ α := ⟨fun i ↦ (c i).val, Subtype.val_injective.comp c.injective⟩
  have hs (i) : Double M (s i) := (c i).property
  have hnext i : s i ≠ s (i+1) := fun h ↦ (next_ne hr i).symm (s.injective h)
  have adj (i : Fin r) : (spokeGraph M).Adj (c i) (c (i+1)) := by
    apply c.toHom.map_rel'
    apply SimpleGraph.cycleGraph_adj'.mpr
    right
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have get_rim i : ∃ d, Double M.dual d ∧ Triangle M {s i,s (i+1),d} := by
    obtain ⟨T,ht,hi,hj⟩ := (adj i).2
    obtain ⟨t,hti,htj,hT⟩ := triple_of_pair ht.2 (show s i ∈ T from hi)
      (show s (i+1) ∈ T from hj) (hnext i)
    obtain ⟨a,b,d,_,_,_,hd,he⟩ := split_triangle hb hc hn hts hds ht
    have hdT : d ∈ T := by simp [he]
    have di : d ≠ s i := fun h ↦ not_both_double hb hc hn (hs i) (h ▸ hd)
    have dj : d ≠ s (i+1) := fun h ↦ not_both_double hb hc hn (hs _) (h ▸ hd)
    have eq : d = t := by simpa [hT,di,dj] using hdT
    exact ⟨t,eq ▸ hd,hT ▸ ht⟩
  choose t ht htT using get_rim
  have hst (i j : Fin r) : s i ≠ t j := fun h ↦ not_both_double hb hc hn (h ▸ hs i) (ht j)
  let T (i : Fin r) : Set α := {s i,s (i+1),t i}
  have hpre i : s ⁻¹' T i = {i,i+1} := by
    ext k
    simp [T,s.injective.eq_iff,hst]
  have htinj : Function.Injective t := by
    intro i j he
    have heT : T i = T j := by
      by_contra hne
      exact not_both_double hb hc hn ⟨T i,T j,htT i,htT j,by simp [T],by simp [T,he],hne⟩ (ht i)
    have hpair := (hpre i).symm.trans ((congrArg (preimage s) heT).trans (hpre j))
    apply (Fin.natAdd_inj r).mp
    apply supportEdge_inj hr
    simpa only [supportEdge,Fin.addCases_right] using hpair
  refine ⟨⟨s,⟨t,htinj⟩,hst,fun i ↦ (htT i).1,fun i ↦ ?_⟩⟩
  obtain ⟨D,hd,hi⟩ := hds (s i) ((htT i).1.subset_ground (by simp))
  have inner (j : Fin r) (hinc : s i ∈ T j) : t j ∈ D := by
    have htwo : (T j ∩ D).ncard = 2 := meet_two hb (htT j) hd ⟨s i,hinc,hi⟩
    obtain ⟨z,hz,hzi⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < (T j ∩ D).ncard) (s i)
    have diff (k : Fin r) : z ≠ s k := fun h ↦ hzi (h.trans
      (triad_one_spoke hb hc hn hts hds hd (h ▸ hz.2) hi (hs k) (hs i)))
    have he : z = t j := by simpa [T,diff] using hz.1
    exact he ▸ hz.2
  have hprev : i ≠ i-1 := fun h ↦ next_ne hr i (by
    calc i+1 = (i-1)+1 := congrArg (· +1) h
         _ = i := sub_add_cancel ..)
  have he := triple_eq hd.2 hi (inner i (by simp [T])) (inner (i-1) (by simp [T]))
    (hst i i) (hst i (i-1)) (fun eq ↦ hprev (htinj eq))
  exact he ▸ hd.1

private def WheelFan.label {r : ℕ} [NeZero r] (fan : WheelFan M r) : Fin (r+r) ↪ α where
  toFun := Fin.addCases fan.s fan.t
  inj' := by
    intro x y
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, fan.s.injective.eq_iff,
        fan.t.injective.eq_iff, Fin.castAdd_inj, Fin.natAdd_inj]
    · exact id
    · exact fun h ↦ (fan.distinct _ _ h).elim
    · exact fun h ↦ (fan.distinct _ _ h.symm).elim
    · exact id

omit [Fintype α] in
private theorem WheelFan.label_sp {r : ℕ} [NeZero r] (fan : WheelFan M r) (i : Fin r) :
    fan.label (sp i) = fan.s i := by
  change Fin.addCases (motive := fun _ ↦ α) fan.s fan.t (Fin.castAdd r i) = _
  rw [Fin.addCases_left]

omit [Fintype α] in
private theorem WheelFan.label_rim {r : ℕ} [NeZero r] (fan : WheelFan M r) (i : Fin r) :
    fan.label (rim i) = fan.t i := by
  change Fin.addCases (motive := fun _ ↦ α) fan.s fan.t (Fin.natAdd r i) = _
  rw [Fin.addCases_right]

private theorem WheelFan.ground {r : ℕ} [NeZero r] (fan : WheelFan M r) :
    range fan.label ⊆ M.E := by
  rintro _ ⟨i,rfl⟩
  induction i using Fin.addCases with
  | left i => rw [fan.label_sp]; exact (fan.triangles i).subset_ground (by simp)
  | right i =>
    rw [fan.label_rim]
    exact (fan.triangles i).subset_ground (by simp)

private theorem wheel_spoke_col {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i : Fin r) :
    (wheelMatrix r).col (sp i) = Pi.single i 1 := by
  rw [wheel_col hr]
  ext j
  simp only [supportEdge, sp, Fin.addCases_left, bit, mem_singleton_iff, Pi.single_apply]

/-- The triad coordinates give a left inverse on the span of the fan. They vanish on
all other columns, so positive connectivity forces the fan to cover the ground. -/
private theorem wheel_of_fan (h : VectorRep v M) (hc : KConnected 3 M)
    {r : ℕ} [NeZero r] (hr : 3 ≤ r) (fan : WheelFan M r) : IsWheel M := by
  classical
  let D (i : Fin r) : Set α := {fan.s i,fan.t i,fan.t (i-1)}
  have row (i : Fin r) : ∃ l : V →ₗ[F] F, ∀ x ∈ M.E, bit (D i) x = l (v x) :=
    ((dual_cycle_vectors h (D i)).mp (cycle_single (fan.triads i))).2
  choose l hl using row
  let P := LinearMap.pi l
  let g := Fintype.linearCombination F (fun i ↦ v (fan.s i))
  have hPs (i : Fin r) : P (v (fan.s i)) = Pi.single i 1 := by
    ext j
    change l j (v (fan.s i)) = _
    rw [← hl j _ ((fan.triangles i).subset_ground (by simp))]
    simp only [bit,D,mem_insert_iff,mem_singleton_iff,fan.s.injective.eq_iff,fan.distinct,
      or_false,Pi.single_apply]
    by_cases hh : i = j <;> simp_all [eq_comm]
  have hleft : P.comp g = LinearMap.id := (Pi.basisFun F (Fin r)).ext fun i ↦ by
    simp [g, hPs]
  have left (x) : P (g x) = x := DFunLike.congr_fun hleft x
  have hinj : Function.Injective g := (show Function.LeftInverse P g from left).injective
  have hcol (a : Fin (r+r)) : v (fan.label a) = g ((wheelMatrix r).col a) := by
    induction a using Fin.addCases with
    | left i =>
      rw [fan.label_sp, wheel_spoke_col hr]
      simp [g]
    | right i =>
      rw [fan.label_rim, rim_vector hr, map_add, wheel_spoke_col hr,wheel_spoke_col hr]
      simpa [g] using triangle_sum h (fan.triangles i)
        (fun eq ↦ (next_ne hr i).symm (fan.s.injective eq)) (fan.distinct _ _) (fan.distinct _ _)
  let X := range fan.label
  have hXE : X ⊆ M.E := fan.ground
  have hspan : span F (v '' X) ≤ LinearMap.range g := by
    apply span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,(hcol i).symm⟩
  have htX i : fan.t i ∈ X := ⟨rim i,fan.label_rim i⟩
  have hsX i : fan.s i ∈ X := ⟨sp i,fan.label_sp i⟩
  have hker : span F (v '' (M.E \ X)) ≤ LinearMap.ker P := by
    apply span_le.mpr
    rintro _ ⟨x,⟨hx,hout⟩,rfl⟩
    change P (v x) = 0
    ext i
    change l i (v x) = 0
    rw [← hl i x hx]
    have hs i : x ≠ fan.s i := fun eq ↦ hout (eq ▸ hsX i)
    have ht i : x ≠ fan.t i := fun eq ↦ hout (eq ▸ htX i)
    simp [bit,D,hs,ht]
  have he : span F (v '' X) ⊓ span F (v '' (M.E \ X)) = ⊥ := by
    apply le_antisymm _ bot_le
    rintro y ⟨hy,hy'⟩
    obtain ⟨z,rfl⟩ := hspan hy
    have hz : z = 0 := (left z).symm.trans (hker hy')
    simp [hz]
  have hzero : connectivity M X = 0 := by rw [connectivity_vectors h hXE,he]; simp
  have hE : X = M.E := by
    apply hXE.antisymm
    intro y hy
    by_contra hyX
    have hx : X.Nonempty := ⟨_, hsX 0⟩
    have hy' : (M.E \ X).Nonempty := ⟨y,hy,hyX⟩
    have := cut_lower hc (j := 1) (by decide) hXE hx.ncard_pos hy'.ncard_pos
    omega
  exact wheel_of_embedding hr h fan.label hE g hinj hcol

end Recognition

/-- Tutte's single-element theorem in the binary case. -/
theorem wheelTheorem (M : Matroid α) : WheelTheorem M := by
  intro hb hc hn hnon
  by_contra hbad
  apply hnon
  by_cases h6 : M.E.ncard = 6
  · exact wheel_of_six hb hc h6
  have h7 : 7 ≤ M.E.ncard := by omega
  have hts : Covered M := fun _ he ↦ (essential_both hc hn hbad he).1
  have hds : Covered M.dual := fun _ he ↦ (essential_both hc hn hbad he).2
  obtain ⟨r,hr,⟨c⟩⟩ := spoke_cycle hb hc h7 hts hds
  have : NeZero r := ⟨by omega⟩
  obtain ⟨fan⟩ := cycle_fan hb hc h7 hts hds hr c
  obtain ⟨_,A,hA⟩ := hb
  exact wheel_of_fan (v := A.col) hA hc hr fan

end GroupOptimization.MatroidMinors
