import GeneralDeltaChallenges.AstraDiskBlocks
import GeneralDeltaIP.Paper3.Prediction

/-! # A simultaneous choice of disjoint column extensions -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Module Matrix Function Paper.S3
open scoped Classical Function

variable {K R C : Type} [Field K] [Fintype R] [Fintype C] {q t : ℕ}

private theorem union_size {C : Type} [Finite C] (S : Fin q → Set C)
    (hs : ∀ j, (S j).ncard ≤ t) : (⋃ j, S j).ncard ≤ q*t := by
  induction q with
  | zero => simp
  | succ q ih =>
    have eq : (⋃ j, S j) = S 0 ∪ ⋃ i : Fin q, S i.succ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.cases
        · exact Or.inl hi
        · exact Or.inr ⟨_,hi⟩
      · rintro (h|⟨i,hi⟩)
        · exact ⟨0,h⟩
        · exact ⟨i.succ,hi⟩
    rw [eq, Nat.succ_mul, add_comm (q*t)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hs 0)
      (ih (fun i ↦ S i.succ) fun i ↦ hs i.succ))

private theorem choose_fresh {C : Type} [Finite C] (S : Fin q → Set C)
    (hs : ∀ j, q ≤ (S j).ncard) : ∃ d : Fin q → C, Injective d ∧ ∀ i, d i ∈ S i := by
  induction q with
  | zero => exact ⟨Fin.elim0, isEmptyElim, isEmptyElim⟩
  | succ q ih =>
    obtain ⟨d, hd, h⟩ := ih (fun j ↦ S j.succ) fun i ↦ Nat.le_of_succ_le (hs i.succ)
    obtain ⟨a, ha, out⟩ : ∃ a ∈ S 0, a ∉ Set.range d := by
      by_contra! bad
      have le := Set.ncard_le_ncard (show S 0 ⊆ Set.range d from fun a ha ↦ bad a ha)
      rw [Set.ncard_range_of_injective hd, Nat.card_fin] at le
      exact Nat.not_succ_le_self _ ((hs 0).trans le)
    refine ⟨Fin.cons a d, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · intro e
        exact (out ⟨_, (Fin.cons_succ _ _ _).symm.trans (e.symm.trans (Fin.cons_zero _ _))⟩).elim
      · intro e
        exact (out ⟨_, (Fin.cons_succ _ _ _).symm.trans (e.trans (Fin.cons_zero _ _))⟩).elim
      · simp [hd.eq_iff]
    intro i
    cases i using Fin.cases
    · simpa using ha
    · simpa using h _

private theorem lower (A B : Matrix R C K) (hb : ∀ i, (support (B.row i)).ncard < q)
    (I : Set R) (S : Fin q → Set C) (hd : Pairwise (Disjoint on S))
    (hr : ∀ j, (A.submatrix (Subtype.val : I → R) (Subtype.val : S j → C)).rank = I.ncard) :
    I.ncard ≤ q * (A-B).rank := by
  let D := fun j ↦ {i ∈ I | ∀ c ∈ S j, B i c = 0}
  have cover : I ⊆ ⋃ j, D j := by
    intro i hi
    apply Set.mem_iUnion.mpr
    by_contra h
    have miss : ∀ j, ∃ c ∈ S j, B i c ≠ 0 := by
      intro j
      by_contra! bad
      exact h ⟨j, hi, bad⟩
    choose f hf hn using miss
    have inj : Injective f := by
      intro j k e
      by_contra ne
      exact Set.disjoint_left.mp (hd ne) (hf j) (e.symm ▸ hf k)
    have le := Set.ncard_le_ncard (show Set.range f ⊆ support (B.row i) by
      rintro _ ⟨j, rfl⟩; exact hn j)
    rw [Set.ncard_range_of_injective inj, Nat.card_fin] at le
    exact (hb i).not_ge le
  refine (Set.ncard_le_ncard cover).trans (union_size D ?_)
  intro j
  let M := A.submatrix (Subtype.val : I → R) (Subtype.val : S j → C)
  let N := (A-B).submatrix (Subtype.val : D j → R) (Subtype.val : S j → C)
  have surj : Surjective M.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi, ← Nat.card_eq_fintype_card]
    exact hr j
  have all : LinearMap.range N.mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨v, hv⟩ := surj fun i ↦ if hi : i.val ∈ D j then x ⟨i.val, hi⟩ else 0
    refine ⟨v, ?_⟩
    funext i
    have he := congrFun hv ⟨i.val, i.property.1⟩
    rw [dite_eq_left i.property] at he
    rw [← he, mulVecLin_apply, mulVecLin_apply]
    unfold mulVec
    apply congrArg (fun w ↦ dotProduct w v)
    funext c
    change A i.val c.val - B i.val c.val = A i.val c.val
    rw [i.property.2 c c.property, sub_zero]
  have eq : N.rank = (D j).ncard := by
    change finrank K (LinearMap.range N.mulVecLin) = _
    rw [all, finrank_top, finrank_pi, ← Nat.card_eq_fintype_card]
    rfl
  exact eq.ge.trans (rank_submatrix_le _ _ _)

private theorem interpolate (A : Matrix R C K) (I : Set R) (S : Set C)
    (size : S.ncard = I.ncard)
    (hr : (A.submatrix (Subtype.val : I → R) (Subtype.val : S → C)).rank = I.ncard) :
    interpolates A I S := by
  refine ⟨size, ?_⟩
  let U := Submodule.span K (A.row '' I)
  have image : Set.range (A.submatrix (Subtype.val : I → R) (Subtype.val : S → C)).row =
      restrictCoords K S '' (A.row '' I) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i.val, i.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [rank_eq_finrank_span_row, image, ← Submodule.map_span] at hr
  have eq : project U S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, size]
    exact hr
  intro x
  obtain ⟨y, hy, he⟩ := mem_project.mp (show restrictCoords K S x ∈ project U S by simp [eq])
  exact ⟨y, hy, fun c hc ↦ congrFun he ⟨c,hc⟩⟩

private theorem correct (M : Matrix R C K) (q : ℕ) (I : Set R) (D : Set C)
    (h : ∀ j, ∃ y ∈ Submodule.span K (M.row '' I),
      (support (M.row j - y) \ D).ncard < q) :
    ∃ E : Matrix R C K, E.rank ≤ I.ncard + D.ncard ∧
      ∀ i, (support ((M - E).row i)).ncard < q := by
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
  refine (Set.ncard_le_ncard ?_).trans_lt (he j)
  intro i hi
  change M j i - (if i ∈ D then M j i else y j i) ≠ 0 at hi
  by_cases h : i ∈ D
  · simp [h] at hi
  rw [ite_eq_right h] at hi
  exact ⟨hi, h⟩


theorem disjointBlocks : DisjointBlocks := by
  rintro K R C _ _ _ A q t hq ⟨I,S,rfl,hd,hfull⟩
  constructor
  · exact fun B hb ↦ lower A B hb I S hd fun i ↦ (hfull i).2
  intro hmax
  let D := ⋃ j, S j
  have hs : D.ncard ≤ q * I.ncard := union_size S fun j ↦ (hfull j).1.le
  have good : ∀ j, interpolates A I (S j) :=
    fun j ↦ interpolate A I _ (hfull j).1 (hfull j).2
  have pred : ∀ i, ∃ y ∈ Submodule.span K (A.row '' I),
      (support (A.row i - y) \ D).ncard < q := by
    intro i
    by_cases hi : i ∈ I
    · exact ⟨A.row i, Submodule.subset_span ⟨i, hi, rfl⟩, by simpa using (show 0 < q from hq)⟩
    choose y hy he using fun j ↦ (good j).2 (A.row i)
    by_contra! bad
    obtain ⟨d, inj, err⟩ := choose_fresh (fun j ↦ support (A.row i - y j) \ D)
      fun j ↦ bad _ (hy j)
    apply hmax
    have card := Set.ncard_insert_of_notMem hi I.toFinite
    refine ⟨insert i I, fun j ↦ insert (d j) (S j), card, ?_, ?_⟩
    · intro j k ne
      apply Set.disjoint_left.mpr
      rintro x (rfl|hj) (hk|hk)
      · exact ne (inj hk)
      · exact (err j).2 (Set.mem_iUnion.mpr ⟨k,hk⟩)
      · exact (err k).2 (Set.mem_iUnion.mpr ⟨j,hk ▸ hj⟩)
      exact Set.disjoint_left.mp (hd ne) hj hk
    intro j
    have bigger := extend_basis A (good j) hi (hy j) (he j) (sub_ne_zero.mp (err j).1)
      I.toFinite (S j).toFinite
    exact ⟨bigger.1.trans card, (full_rank A bigger).trans card⟩
  obtain ⟨E, rank, sparse⟩ := correct A q I D pred
  refine ⟨A-E, sparse, ?_⟩
  rw [sub_sub_cancel, Nat.succ_mul, add_comm]
  exact rank.trans (Nat.add_le_add_left hs _)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
