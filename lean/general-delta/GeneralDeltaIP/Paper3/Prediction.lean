import GeneralDeltaChallenges.Paper3Prediction
import GeneralDeltaIP.Binary.Projection

/-!
# Two-disjoint-column-basis prediction (Lemma 3.11)

The two interpolants may differ. Choose one of them separately for each
row. If the first has an error outside both bases, the second has at most
that one error there, since two distinct errors extend both bases. The
chosen predictors lie in a common span of dimension at most r. Correcting
the two sets of basis columns then adds at most 2r to the rank.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Module Matrix Function
open scoped Classical

section
variable {K R C : Type} [Field K] [Fintype R] [Fintype C] (M : Matrix R C K)
  {I : Set R} {A B : Set C}

def interpolates (I : Set R) (A : Set C) : Prop :=
  A.ncard = I.ncard ∧
  ∀ x : C → K, ∃ y ∈ Submodule.span K (M.row '' I), ∀ i ∈ A, y i = x i

omit [Fintype R] [Fintype C] in
theorem extend_basis (ha : interpolates M I A) {j : R} (hj : j ∉ I)
    {y : C → K} (hy : y ∈ Submodule.span K (M.row '' I)) (hm : ∀ i ∈ A, y i = M j i)
    {i : C} (hi : M j i ≠ y i) (hI : I.Finite) (hA : A.Finite) :
    interpolates M (insert j I) (insert i A) := by
  let V := Submodule.span K (M.row '' insert j I)
  have sub : Submodule.span K (M.row '' I) ≤ V :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  have mem : M.row j ∈ V := Submodule.subset_span ⟨j, Set.mem_insert _ _, rfl⟩
  have hn : i ∉ A := fun h ↦ hi (hm i h).symm
  constructor
  · rw [Set.ncard_insert_of_notMem hn hA, Set.ncard_insert_of_notMem hj hI, ha.1]
  intro x
  obtain ⟨z, hz, read⟩ := ha.2 x
  refine ⟨z + ((x i - z i) / (M j i - y i)) • (M.row j - y),
    V.add_mem (sub hz) (V.smul_mem _ (V.sub_mem mem (sub hy))), ?_⟩
  rintro k (rfl | hk)
  · change z k + (x k - z k) / (M j k - y k) * (M j k - y k) = _
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hi), add_sub_cancel]
  change z k + (x i - z i) / (M j i - y i) * (M j k - y k) = _
  rw [hm k hk, sub_self, mul_zero, add_zero, read k hk]

theorem full_rank (h : interpolates M I A) :
    (M.submatrix (Subtype.val : I → R) (Subtype.val : A → C)).rank = I.ncard := by
  let U := Submodule.span K (M.row '' I)
  have eq : project U A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨z, _, hz⟩ := exists_zero_extension A x
    obtain ⟨y, hy, he⟩ := h.2 z
    exact mem_project.mpr ⟨y, hy, (funext fun i : A ↦ he i i.property).trans hz⟩
  have image : Set.range (M.submatrix (Subtype.val : I → R) (Subtype.val : A → C)).row =
      restrictCoords K A '' (M.row '' I) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i.val, i.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [rank_eq_finrank_span_row, image, ← Submodule.map_span]
  change finrank K (project U A) = _
  rw [eq, finrank_top, finrank_pi, ← Nat.card_eq_fintype_card]
  exact h.1

/-- Confining the remaining errors to the two bases and at most one extra
entry can be done simultaneously for all rows. -/
theorem choose_predictors {r₀ : ℕ}
    (hn : ∀ (I : Set R) (A B : Set C), I.ncard = r₀ → Disjoint A B →
      (M.submatrix (Subtype.val : I → R) (Subtype.val : A → C)).rank = r₀ →
      (M.submatrix (Subtype.val : I → R) (Subtype.val : B → C)).rank ≠ r₀) :
    ∃ (I : Set R) (D : Set C), I.ncard < r₀ ∧ D.ncard ≤ 2 * I.ncard ∧
      ∀ j, ∃ y ∈ Submodule.span K (M.row '' I),
        (support (M.row j - y) \ D).ncard ≤ 1 := by
  let F := {I : Set R | I.ncard ≤ r₀ ∧ ∃ A B, Disjoint A B ∧
    interpolates M I A ∧ interpolates M I B}
  have empty : interpolates M ∅ ∅ := ⟨by simp, fun _ ↦ ⟨0, Submodule.zero_mem _, by simp⟩⟩
  have start : ∅ ∈ F := ⟨by simp, ∅, ∅, Set.disjoint_empty _, empty, empty⟩
  obtain ⟨I, ⟨hle, A, B, hd, ha, hb⟩, best⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨_, start⟩
  have hlt : I.ncard < r₀ := lt_of_le_of_ne hle fun h ↦
    hn I A B h hd ((full_rank M ha).trans h) ((full_rank M hb).trans h)
  refine ⟨I, A ∪ B, hlt, ?_, ?_⟩
  · rw [Set.ncard_union_eq hd, ha.1, hb.1, two_mul]
  intro j
  by_cases hj : j ∈ I
  · exact ⟨M.row j, Submodule.subset_span ⟨j, hj, rfl⟩, by simp⟩
  obtain ⟨y, hy, ya⟩ := ha.2 (M.row j)
  obtain ⟨z, hz, zb⟩ := hb.2 (M.row j)
  by_cases h : (support (M.row j - y) \ (A ∪ B)).ncard ≤ 1
  · exact ⟨y, hy, h⟩
  obtain ⟨i, hi, out⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.zero_lt_of_lt (lt_of_not_ge h))
  refine ⟨z, hz, ?_⟩
  have sub : support (M.row j - z) \ (A ∪ B) ⊆ {i} := by
    rintro k ⟨hk, away⟩
    by_contra ne
    have dis : Disjoint (insert i A) (insert k B) := by
      apply Set.disjoint_left.mpr
      rintro t (ti | ti) (tk | tk)
      · exact ne (tk.symm.trans ti)
      · exact out (.inr (ti ▸ tk))
      · exact away (.inl (tk ▸ ti))
      exact Set.disjoint_left.mp hd ti tk
    have large : insert j I ∈ F := by
      refine ⟨by rw [Set.ncard_insert_of_notMem hj]; exact hlt,
        insert i A, insert k B, dis, ?_, ?_⟩
      · exact extend_basis M ha hj hy ya (sub_ne_zero.mp hi) I.toFinite A.toFinite
      exact extend_basis M hb hj hz zb (sub_ne_zero.mp hk) I.toFinite B.toFinite
    have hle' := best _ large
    rw [Set.ncard_insert_of_notMem hj] at hle'
    exact (Nat.lt_irrefl _) hle'
  exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)

theorem correction (I : Set R) (D : Set C)
    (h : ∀ j, ∃ y ∈ Submodule.span K (M.row '' I),
      (support (M.row j - y) \ D).ncard ≤ 1) :
    ∃ E : Matrix R C K, E.rank ≤ I.ncard + D.ncard ∧
      ∀ i, (support ((M - E).row i)).ncard ≤ 1 := by
  choose y hy he using h
  let E := Matrix.of (fun j i ↦ if i ∈ D then M j i else y j i)
  let U := Submodule.span K (M.row '' I)
  let V := LinearMap.ker (restrictCoords K Dᶜ)
  refine ⟨E, ?_, ?_⟩
  · have sub : Submodule.span K (Set.range E.row) ≤ U ⊔ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine Submodule.mem_sup.mpr ⟨y j, hy j, E.row j - y j, ?_, add_sub_cancel _ _⟩
      apply LinearMap.mem_ker.mpr
      funext i
      change (if i.val ∈ D then M j i else y j i) - y j i = 0
      rw [ite_eq_right i.property, sub_self]
    have hu : finrank K U ≤ I.ncard :=
      (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
    have hv : finrank K V ≤ D.ncard := by
      have hm := finrank_sectionSpace_eq_finrank_inf_ker (⊤ : Submodule K (C → K)) D
      rw [top_inf_eq] at hm
      unfold V
      rw [← hm]
      have ht := (sectionSpace (⊤ : Submodule K (C → K)) D).finrank_le
      rw [finrank_pi, ← Nat.card_eq_fintype_card] at ht
      exact ht
    rw [rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono sub).trans ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq U V
    omega
  intro j
  refine (Set.ncard_le_ncard ?_).trans (he j)
  intro i hi
  change M j i - (if i ∈ D then M j i else y j i) ≠ 0 at hi
  by_cases h : i ∈ D
  · simp [h] at hi
  rw [ite_eq_right h] at hi
  exact ⟨hi, h⟩

end

theorem prediction : Prediction := by
  intro K R C _ _ _ M r₀ hn
  obtain ⟨I, D, hi, hd, h⟩ := choose_predictors M hn
  obtain ⟨E, hr, he⟩ := correction M I D h
  exact ⟨E, by omega, he⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
