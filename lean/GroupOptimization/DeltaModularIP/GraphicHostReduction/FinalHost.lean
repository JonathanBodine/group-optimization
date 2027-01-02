import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SidesOfSumTree
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SignedSumTrees
import GroupOptimization.DeltaModularIP.GraphicHostReduction.AbsorptionHelpers.Labels
import GroupOptimization.DeltaModularIP.GraphicHostReduction.CographicRank
import GroupOptimization.DeltaModularIP.GraphicHostReduction.FinalHostHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.Binary BinaryMatroids

variable {m : ℕ} (H : Host m)

private def finalHost_aux_binary := H.C.map (Int.castRingHom (ZMod 2))

private theorem finalHost_aux_rank (X : Finset (Fin H.h)) :
    rankOf (overQ H.C) X = finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((finalHost_aux_binary H).col '' (X : Set (Fin H.h)))) := by
  let M := findingSeparations_aux_matroid (overQ H.C)
  have rep : BinaryMatroids.Represents (finalHost_aux_binary H) M := by
    intro S hS
    exact (((exists_column_matroid (overQ H.C) Set.univ).exists.choose_spec.2) S hS).trans
      (((propertiesOfTUMatrices H.C).2.2.2 H.tu).2.1 S)
  rw [← findingSeparations_aux_rank]
  exact rank_columns rep (by rw [show M.E = _ from findingSeparations_aux_ground _]; simp)

private theorem finalHost_aux_size (X : Finset (Fin H.h)) :
    X.card + 1 ≤ 2 ^ rankOf (overQ H.C) X := by
  let C := finalHost_aux_binary H
  let V := Submodule.span (ZMod 2) (C.col '' (X : Set (Fin H.h)))
  have nz (i) : C.col i ≠ 0 := by
    have h := ((propertiesOfTUMatrices H.C).2.2.2 H.tu).2.1 {i}
    exact (linearIndepOn_singleton_iff (ZMod 2)).mp
      (h.mp ((linearIndepOn_singleton_iff ℚ).mpr absorption_aux_nz))
  let f : Option ↥X → V := fun j ↦ match j with
    | none => 0
    | some j => ⟨C.col j.val,Submodule.subset_span ⟨_,j.property,rfl⟩⟩
  have inj : Function.Injective f := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (nz j.val (congrArg Subtype.val h.symm)).elim
    · exact (nz i.val (congrArg Subtype.val h)).elim
    congr 1
    apply Subtype.ext
    by_contra ne
    exact ((propertiesOfTUMatrices H.C).2.2.2 H.tu).2.2.1 _ _ (H.nonzero _) (H.nonzero _)
      (H.simple ne) (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_option,Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at h
  rw [finalHost_aux_rank]
  exact h

/-- The dimension of the projected binary cocycle space is the rank on the
chosen columns. Compute the complementary nullity by extending vectors by zero. -/
private theorem finalHost_aux_proj (X : Finset (Fin H.h)) :
    finrank (ZMod 2) (project (Shared.Binary.dual (binaryCycles H.C))
      (X : Set (Fin H.h))) = rankOf (overQ H.C) X := by
  let S := (X : Set (Fin H.h))
  let T := (finalHost_aux_binary H).submatrix id (Subtype.val : S → Fin H.h)
  let U := binaryCycles H.C
  have off (y : Fin H.h → ZMod 2) (hy : restrictCoords (ZMod 2) Sᶜ y = 0) :
      finalHost_aux_binary H *ᵥ y = T *ᵥ restrictCoords (ZMod 2) S y :=
    funext fun i ↦ dotProduct_restrictCoords S (finalHost_aux_binary H i) y hy
  have ker : LinearMap.ker T.mulVecLin = sectionSpace U S := by
    ext x
    rw [mem_sectionSpace]
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := exists_zero_extension S x
      exact ⟨y,(off y hy).trans hx,hy,rfl⟩
    rintro ⟨y,hm,hy,rfl⟩
    exact (off y hy).symm.trans hm
  have ran : finrank (ZMod 2) (LinearMap.range T.mulVecLin) = rankOf (overQ H.C) X := by
    rw [range_mulVecLin,finalHost_aux_rank]
    have e : Set.range T.col = (finalHost_aux_binary H).col '' (X : Set (Fin H.h)) := by
      change Set.range ((finalHost_aux_binary H).col ∘ (Subtype.val : S → Fin H.h)) = _
      rw [Set.range_comp,Subtype.range_val]
    rw [e]
  have a := T.mulVecLin.finrank_range_add_finrank_ker
  rw [ran,ker,finrank_pi] at a
  have c := finrank_project_dual_add_finrank U S
  rw [← finrank_sectionSpace_add_finrank_project U S,← a] at c
  exact Nat.add_right_cancel (by simpa only [add_assoc] using c)

private theorem finalHost_aux_conn (X : Finset (Fin H.h)) :
    conn (GroupOptimization.DeltaModularIP.dual (binaryCycles H.C)) (X : Set (Fin H.h)) =
      finrank ℚ (shared H X) := by
  let U := binaryCycles H.C
  let V := Shared.Binary.dual U
  have d : finrank (ZMod 2) V = H.d := by
    have top : spanOf (overQ H.C) Finset.univ = ⊤ := by
      have t := coordinatesAtASeparation_aux_top H Finset.univ
      have le : spanOf (overQ H.C) (Finset.univᶜ) ≤ spanOf (overQ H.C) Finset.univ :=
        Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_univ _)))
      rwa [sup_eq_left.mpr le] at t
    have z := finalHost_aux_proj H Finset.univ
    rw [rankOf,top,finrank_top,finrank_pi,Fintype.card_fin,Finset.coe_univ] at z
    have inj : Function.Injective (restrictCoords (ZMod 2) (Set.univ : Set (Fin H.h))) :=
      fun _ _ e ↦ funext fun i ↦ congrFun e ⟨i,Set.mem_univ i⟩
    have h := finrank_map_add_finrank_inf_ker V
      (restrictCoords (ZMod 2) (Set.univ : Set (Fin H.h)))
    rw [LinearMap.ker_eq_bot.mpr inj,inf_bot_eq,finrank_bot,add_zero] at h
    exact h.symm.trans z
  have t := cutOrder_add_finrank V (X : Set (Fin H.h))
  rw [d,← Finset.coe_compl] at t
  change cutOrder V _ + H.d = finrank _ (project (Shared.Binary.dual (binaryCycles H.C)) _) +
    finrank _ (project (Shared.Binary.dual (binaryCycles H.C)) _) at t
  rw [finalHost_aux_proj,finalHost_aux_proj] at t
  have p := Submodule.finrank_sup_add_finrank_inf_eq (spanOf (overQ H.C) X) (spanOf (overQ H.C) Xᶜ)
  rw [coordinatesAtASeparation_aux_top,finrank_top,finrank_pi,Fintype.card_fin] at p
  rw [conn_eq,dual_eq]
  exact (Nat.add_left_cancel (p.trans t.symm |>.trans (Nat.add_comm _ _))).symm

end

section

variable {m b l : ℕ} {H : Host m}

private theorem finalHost_aux_noEdge (final : NoneBelow (overQ H.C) 3)
    (T : SumTree (Fin H.h) b l) (proper : T.Proper) (j : Fin l)
    (side : let c := conn (dual (binaryCycles H.C)) (T.shore j true)
      (T.size j = 0 → c = 0) ∧ (T.size j = 1 → c = 1) ∧ (T.size j = 3 → c = 2)) : False := by
  let X := (T.shore j true).toFinset
  let k := conn (dual (binaryCycles H.C)) (T.shore j true)
  have ar : (T.size j = 0 ∧ k = 0) ∨ (T.size j = 1 ∧ k = 1) ∨ (T.size j = 3 ∧ k = 2) :=
    (T.arity j).imp (fun e ↦ ⟨e,side.1 e⟩)
      (Or.imp (fun e ↦ ⟨e,side.2.1 e⟩) (fun e ↦ ⟨e,side.2.2 e⟩))
  have ex : (X : Set (Fin H.h)) = T.shore j true := Set.coe_toFinset _
  have ey : (↑(Xᶜ) : Set (Fin H.h)) = T.shore j false := by
    rw [Finset.coe_compl,ex]
    ext i
    simp [SumTree.shore,SumTree.subtree]
  have large (Z : Finset (Fin H.h)) (s : Bool) (ez : (Z : Set _) = T.shore j s) :
      k + 1 ≤ rankOf (overQ H.C) Z := by
    have count := proper.2 j s
    rw [← ez,Set.ncard_coe_finset] at count
    have small := finalHost_aux_size H Z
    by_contra h
    have bound := small.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show rankOf (overQ H.C) Z ≤ k by omega))
    rcases ar with a|a|a <;> rw [a.2] at bound <;> omega
  refine final k (by omega) X ⟨?_,large X true ex,large Xᶜ false ey⟩
  change finrank ℚ (shared H X) = k
  rw [← finalHost_aux_conn,ex]

private theorem finalHost_aux_root {n : ℕ} (T : SumTree (Fin n) b l) (no : IsEmpty (Fin l))
    (u : Fin b) : T.tree.root = u :=
  T.tree.connected (fun i ↦ T.tree.root = i) rfl (fun j ↦ (no.false j).elim) u

private theorem finalHost_aux_alone {n : ℕ} (T : SumTree (Fin n) 1 0) :
    Function.Bijective (fun c ↦ Fin.cast (congrArg T.cols (Fin.eq_zero _)) (T.real c).2) := by
  have eq (c : Fin n) : (⟨0,Fin.cast (congrArg T.cols (Fin.eq_zero _)) (T.real c).2⟩ :
      Σ u, Fin (T.cols u)) = T.real c := by
    generalize T.real c = p
    rcases p with ⟨i,j⟩
    obtain rfl := Fin.eq_zero i
    rfl
  constructor
  · intro c d h
    have t : T.real c = T.real d := (eq c).symm.trans
      ((congrArg (fun i ↦ (⟨0,i⟩ : Σ u, Fin (T.cols u))) h).trans (eq d))
    exact Sum.inl.inj (T.placement.1 (a₁ := .inl c) (a₂ := .inl d) t)
  intro i
  obtain ⟨c|⟨j,_⟩,h⟩ := T.placement.2 ⟨0,i⟩
  · exact ⟨c,eq_of_heq (Sigma.mk.inj ((eq c).trans h)).2⟩
  exact Fin.elim0 j

end

section

variable {n m : ℕ}

private def finalHost_aux_index (T : SumTree (Fin n) 1 0) : Fin n ≃ Fin (T.cols 0) :=
  Equiv.ofBijective _ (finalHost_aux_alone T)

private theorem finalHost_aux_read (T : SumTree (Fin n) 1 0) {R : Type}
    (y : ∀ u, Fin (T.cols u) → R) (i : Fin n) :
    y (T.real i).1 (T.real i).2 = y 0 (finalHost_aux_index T i) := by
  change _ = y 0 (Fin.cast (congrArg T.cols (Fin.eq_zero (T.real i).1)) (T.real i).2)
  generalize T.real i = p
  rcases p with ⟨j,c⟩
  obtain rfl := Fin.eq_zero j
  rfl

private theorem finalHost_aux_kernel {H : Host m} (S : SignedSumTree H.h 1 0) (valid : S.Valid H.C)
    (x : Fin H.h → ℤ) :
    H.C *ᵥ x = 0 ↔ S.A 0 *ᵥ (x ∘ (finalHost_aux_index S.toSumTree).symm) = 0 := by
  let e := finalHost_aux_index S.toSumTree
  rw [valid.2.2.2.2.2.1]
  constructor
  · rintro ⟨y,hy,h,_⟩
    have eq : y 0 = x ∘ e.symm := by
      ext c
      obtain ⟨i,rfl⟩ := e.surjective c
      rw [Function.comp_apply,Equiv.symm_apply_apply]
      exact (finalHost_aux_read S.toSumTree y i).symm.trans (h i)
    exact eq ▸ hy 0
  intro h
  let y : ∀ j, Fin (S.cols j) → ℤ := fun j ↦
    (x ∘ e.symm) ∘ Fin.cast (congrArg S.cols (Fin.eq_zero j))
  refine ⟨y,?_,?_,fun j ↦ Fin.elim0 j⟩
  · intro j
    obtain rfl := Fin.eq_zero j
    exact h
  intro i
  rw [finalHost_aux_read S.toSumTree y i]
  exact congrArg x (e.symm_apply_apply i)

private theorem finalHost_aux_reduced {H : Host m} (S : SignedSumTree H.h 1 0) (valid : S.Valid H.C)
    {x : Fin H.h → ZMod 2} (hx : x ∈ binaryCycles H.C) :
    x ∘ (finalHost_aux_index S.toSumTree).symm ∈ S.cycles 0 := by
  let e := finalHost_aux_index S.toSumTree
  obtain ⟨y,h⟩ := (valid.2.1 x).mp hx
  have eq : y 0 = x ∘ e.symm := by
    ext c
    obtain ⟨i,rfl⟩ := e.surjective c
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact (finalHost_aux_read S.toSumTree y i).symm.trans (h.2.1 i trivial)
  exact eq ▸ h.1 0 trivial

private theorem finalHost_aux_weight (v : Fin 5 → ZMod 2) (h : (Function.support v).ncard = 3) :
    ∑ i, v i = 1 := by
  let s := (Function.support v).toFinset
  have hs : s.card = 3 := (Set.ncard_eq_toFinset_card' _).symm.trans h
  have e : ∑ i, v i = ∑ _i ∈ s, (1 : ZMod 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (f := v)
      (by intro i _ hi; simpa [s,Function.mem_support] using hi)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have ne : v i ≠ 0 := (Set.mem_toFinset.mp hi : i ∈ Function.support v)
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ ne
  rw [e,Finset.sum_const,hs]
  decide

end

section

variable {m : ℕ} (H : Host m)

private theorem finalHost_aux_lift (i j : Fin m) (h : i < j) :
    ∃ v : Fin H.d → ℤ, (fun t ↦ (v t : ℚ)) = H.ω (difference i j) ∧
      (fun t ↦ (v t : ZMod 2)) = (finalHost_aux_binary H).col (H.anchor i j h) := by
  rcases H.anchored i j h with e|e
  · exact ⟨H.C.col _,e.symm,rfl⟩
  refine ⟨-H.C.col (H.anchor i j h),?_,?_⟩
  · rw [e]
    ext t
    exact Int.cast_neg _
  ext t
  change ((-H.C t (H.anchor i j h) : ℤ) : ZMod 2) = _
  rw [Int.cast_neg,ZMod.neg_eq_self_mod_two]
  rfl

private theorem finalHost_aux_odd (many : 3 ≤ m) :
    ∃ x ∈ binaryCycles H.C, ∑ c, x c = 1 := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have ij : i < j := by exact Nat.zero_lt_one
  have jk : j < k := by exact Nat.lt_succ_self 1
  obtain ⟨a,ha,ea⟩ := finalHost_aux_lift H i j ij
  obtain ⟨b,hb,eb⟩ := finalHost_aux_lift H j k jk
  obtain ⟨c,hc,ec⟩ := finalHost_aux_lift H i k (ij.trans jk)
  have sum : a + b = c := by
    have e := coordinatesAtASeparation_aux_add H i j k
    rw [← ha,← hb,← hc] at e
    ext t
    apply Int.cast_injective (α := ℚ)
    rw [Pi.add_apply,Int.cast_add]
    exact congrFun e t
  refine ⟨Pi.single (H.anchor i j ij) 1 + Pi.single (H.anchor j k jk) 1 -
    Pi.single (H.anchor i k (ij.trans jk)) 1,?_,?_⟩
  · change finalHost_aux_binary H *ᵥ (_ + _ - _) = 0
    rw [mulVec_sub,mulVec_add,mulVec_single_one,mulVec_single_one,mulVec_single_one,
      ← ea,← eb,← ec,← sum]
    ext t
    simp
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,Pi.single_apply]

private theorem finalHost_aux_notTen {H : Host m} (many : 3 ≤ m)
    (S : SignedSumTree H.h 1 0) (valid : S.Valid H.C)
    (f : Fin (S.cols 0) → Fin 5 → ZMod 2) (h : S.model 0 = .rTen f) : False := by
  have bag := (valid.2.2.2.2.2.2 0).2.2
  rw [h] at bag
  obtain ⟨_,range,cycles⟩ := bag
  obtain ⟨x,hx,odd⟩ := finalHost_aux_odd H many
  let e := finalHost_aux_index S.toSumTree
  let y := x ∘ e.symm
  have row : ∑ c, y c • f c = 0 := (cycles _).mp (finalHost_aux_reduced S valid hx)
  have weight (c) : ∑ i, f c i = 1 :=
    finalHost_aux_weight _ (show f c ∈ {v : Fin 5 → ZMod 2 | (Function.support v).ncard = 3} by
      rw [← range]; exact Set.mem_range_self c)
  have z := congrArg (fun v : Fin 5 → ZMod 2 ↦ ∑ i, v i) row
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Finset.sum_const_zero] at z
  rw [Finset.sum_comm] at z
  simp_rw [← Finset.mul_sum,weight,mul_one] at z
  have same : ∑ c, y c = 1 := (Equiv.sum_comp e.symm x).trans odd
  exact one_ne_zero (same.symm.trans z)

end

section

variable {m v : ℕ} {H : Host m}

private theorem finalHost_aux_eq {i j k l : Fin m} (ne : i ≠ j)
    (eq : difference i j = difference k l) : i = k ∧ j = l := by
  have hi := congrArg (fun x : zeroSum m ↦ x.val i) eq
  have hj := congrArg (fun x : zeroSum m ↦ x.val j) eq
  simp only [difference,Pi.sub_apply,Pi.single_apply,ite_eq_right ne,ite_eq_right ne.symm] at hi hj
  constructor
  · by_contra h
    simp [h] at hi
    split at hi <;> norm_num at hi
  · by_contra h
    simp [h] at hj
    split at hj <;> norm_num at hj

private theorem finalHost_aux_labels {i j k l : Fin m} (a : i < j) (b : k < l)
    (eq : H.anchor i j a = H.anchor k l b) : i = k ∧ j = l := by
  have hi := H.anchored i j a
  have hk := H.anchored k l b
  dsimp only at hi hk
  rw [eq] at hi
  have rev (e : H.ω (difference i j) = -H.ω (difference k l)) : i = k ∧ j = l := by
    rw [← coordinatesAtASeparation_aux_rev] at e
    obtain ⟨rfl,rfl⟩ := finalHost_aux_eq a.ne (H.injective e)
    exact (a.asymm b).elim
  rcases hi with h|h <;> rcases hk with t|t
  · exact finalHost_aux_eq a.ne (H.injective (h.trans t.symm))
  · apply rev; rw [h,t,neg_neg]
  · apply rev; rw [h,t]
  exact finalHost_aux_eq a.ne (H.injective (h.trans t.symm))

/-- Restrict to four terminals. Their six distinct anchors are spanned by the
three differences to a fixed terminal. -/
private theorem finalHost_aux_six (H : Host m) (many : 4 ≤ m) :
    ∃ A : Finset (Fin H.h), A.card = 6 ∧ rankOf (overQ H.C) A ≤ 3 ∧
      ∀ c ∈ A, ∃ (i j : Fin m) (a : i < j), H.anchor i j a = c := by
  let f := Fin.castLE many
  let P := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let label : P → Fin H.h := fun i ↦ H.anchor (f i.val.1) (f i.val.2) i.property
  have inj : Function.Injective label := by
    intro i j h
    have e := finalHost_aux_labels (H := H) (i := f i.val.1) (j := f i.val.2)
      (k := f j.val.1) (l := f j.val.2) i.property j.property h
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (Fin.val (n := m)) e.1)) (Fin.ext (congrArg (Fin.val (n := m)) e.2)))
  let A := Finset.univ.image label
  refine ⟨A,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    change Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6
    decide
  · let t : Fin 3 → Fin H.d → ℚ := fun i ↦ H.ω (difference (f i.castSucc) (f 3))
    let W := Submodule.span ℚ (Set.range t)
    have mem (i : Fin 4) : H.ω (difference (f i) (f 3)) ∈ W := by
      by_cases h : i.val < 3
      · exact Submodule.subset_span ⟨⟨i.val,h⟩,rfl⟩
      have e : i = 3 := Fin.ext (by change i.val = 3; omega)
      rw [e, show difference (f 3) (f 3) = 0 from Subtype.ext (sub_self _),map_zero]
      exact W.zero_mem
    have sub : spanOf (overQ H.C) A ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,hc,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      have h := W.add_mem (mem i.val.1) (W.neg_mem (mem i.val.2))
      rw [← coordinatesAtASeparation_aux_rev,coordinatesAtASeparation_aux_add] at h
      rcases H.anchored (f i.val.1) (f i.val.2) i.property with e|e <;> rw [e] at h
      · exact h
      exact (W.neg_mem_iff).mp h
    exact (Submodule.finrank_mono sub).trans (by
      simpa [W,Set.finrank] using finrank_range_le_card t (R := ℚ))
  intro c hc
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨f p.val.1,f p.val.2,p.property,rfl⟩

private theorem finalHost_aux_short (H : Host m) {A : Finset (Fin H.h)} (h : 4 ≤ A.card) :
    3 ≤ rankOf (overQ H.C) A := by
  by_contra small
  have e := (finalHost_aux_size H A).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show rankOf (overQ H.C) A ≤ 2 by omega))
  omega

/-- If the shared space lies in a triangle plane and the other side has rank
at least three, absence of small separations forces the entire first side into the
plane. Its three nonzero binary points are already occupied by the triangle. -/
private theorem finalHost_aux_full (final : NoneBelow (overQ H.C) 3)
    (X D : Finset (Fin H.h)) (room : 4 ≤ Xᶜ.card)
    (sz : D.card = 3) (dis : Disjoint X D) (low : rankOf (overQ H.C) D ≤ 2)
    (cut : shared H X ≤ spanOf (overQ H.C) D) : X = ∅ := by
  have small : finrank ℚ (shared H X) ≤ 2 := (Submodule.finrank_mono cut).trans low
  have le : spanOf (overQ H.C) X ≤ spanOf (overQ H.C) D := by
    have eq : shared H X = spanOf (overQ H.C) X := by
      apply Submodule.eq_of_le_of_finrank_le inf_le_left
      by_contra! bad
      exact final _ (by omega : finrank ℚ (shared H X) < 3) X
        ⟨rfl,bad,le_trans (by omega) (finalHost_aux_short H room)⟩
    exact eq ▸ cut
  have union : spanOf (overQ H.C) (X ∪ D) ≤ spanOf (overQ H.C) D := by
    simp only [spanOf,Finset.coe_union,Set.image_union,Submodule.span_union,sup_le_iff]
    exact ⟨le,le_rfl⟩
  have h := finalHost_aux_size H (X ∪ D)
  rw [Finset.card_union_of_disjoint dis] at h
  have t := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Submodule.finrank_mono union).trans low))
  exact Finset.card_eq_zero.mp (by omega)

end

section

variable {m h d v : ℕ}

private theorem finalHost_aux_supported (C : Matrix (Fin d) (Fin h) ℚ)
    (A : Finset (Fin h)) (x : Fin d → ℚ) :
    x ∈ spanOf C A ↔ ∃ y, C *ᵥ y = x ∧ ∀ c ∉ A, y c = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c,hc,rfl⟩ := hw
      refine ⟨Pi.single c 1,mulVec_single_one _ _,fun j hj ↦ ?_⟩
      exact Pi.single_eq_of_ne (show j ≠ c by rintro rfl; exact hj hc) _
    | zero => exact ⟨0,mulVec_zero _,fun _ _ ↦ rfl⟩
    | add u w _ _ hu hw =>
      obtain ⟨a,rfl,ha⟩ := hu
      obtain ⟨b,rfl,hb⟩ := hw
      exact ⟨a+b,mulVec_add _ _ _,fun c hc ↦ by simp [ha c hc,hb c hc]⟩
    | smul t w _ hw =>
      obtain ⟨a,rfl,ha⟩ := hw
      exact ⟨t • a,mulVec_smul _ _ _,fun c hc ↦ by simp [ha c hc]⟩
  rintro ⟨y,rfl,hy⟩
  rw [show C *ᵥ y = ∑ i, y i • C.col i by
    ext j; simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i ∈ A
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hi,rfl⟩)
  rw [hy i hi,zero_smul]
  exact Submodule.zero_mem _

private theorem finalHost_aux_count {U : Type} [Fintype U] (many : 4 ≤ Fintype.card U)
    (A : Finset (Fin h)) (sz : A.card = 6) (a b : Fin h → U) (D : U → Finset (Fin h))
    (mem : ∀ u c, c ∈ D u ↔ c ∈ A ∧ (a c = u ∨ b c = u))
    (min : ∀ u, 3 ≤ (D u).card) (q : U) : (D q).card = 3 := by
  have ub : ∑ u, (D u).card ≤ 12 := by
    have each (u) : (D u).card ≤ (A.filter (fun c ↦ a c = u)).card +
        (A.filter (fun c ↦ b c = u)).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro c hc
      simpa only [Finset.mem_union,Finset.mem_filter,← and_or_left] using (mem u c).mp hc
    have sum (f : Fin h → U) : ∑ u, (A.filter (fun c ↦ f c = u)).card = 6 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      simp [sz]
    exact (Finset.sum_le_sum (fun u _ ↦ each u)).trans (by
      rw [Finset.sum_add_distrib,sum,sum])
  have lb := Finset.sum_le_sum (s := Finset.univ.erase q) (fun u _ ↦ min u)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ q),
    Finset.card_univ] at lb
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q)] at ub
  have := min q
  omega

private theorem finalHost_aux_cut {H : Host m} (Γ : ArcEndpoints (Fin v) (Fin H.h))
    (connected : Γ.Connected)
    (tensions : ∀ x, H.C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ.head c) - φ (Γ.tail c))
    (P : Fin v → Prop) (u w : Fin v) (hu : P u) (hw : ¬ P w)
    (D : Finset (Fin H.h)) (closed : ∀ c ∉ D, P (Γ.tail c) ↔ P (Γ.head c)) :
    3 ≤ D.card ∧ rankOf (overQ H.C) D < D.card := by
  let φ := fun i ↦ if P i then (1 : ℚ) else 0
  let x := fun c ↦ φ (Γ.head c) - φ (Γ.tail c)
  have mem : x ∈ supportedKernel H D := by
    refine ⟨(cographicRank_aux_tensions _ _ tensions x).mpr ⟨φ,fun _ ↦ rfl⟩,
      LinearMap.mem_ker.mpr ?_⟩
    ext c
    change x c.val = 0
    simp [x,φ,closed _ (Finset.mem_compl.mp c.property)]
  have nz : x ≠ 0 := by
    intro he
    obtain ⟨p⟩ := connected.preconnected u w
    have eq : φ u = φ w := by
      refine cographicRank_aux_constant φ ?_ p
      have edge (c) : φ (Γ.head c) = φ (Γ.tail c) := sub_eq_zero.mp (congrFun he c)
      rintro _ _ ⟨_,⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩⟩
      · exact (edge c).symm
      exact edge c
    simp [φ,hu,hw] at eq
  have pos : 0 < finrank ℚ (supportedKernel H D) :=
    finrank_pos_iff.mpr ⟨⟨⟨x,mem⟩,0,fun e ↦ nz (congrArg Subtype.val e)⟩⟩
  have lt : rankOf (overQ H.C) D < D.card := by
    have := cographicRank_aux_nullity H D
    omega
  refine ⟨?_,lt⟩
  by_contra bad
  exact lt.ne (coordinatesAtASeparation_aux_rank _ D
    (absorption_aux_simple H _ (by rw [Set.ncard_coe_finset]; omega)))

end

section

variable {m v : ℕ} {H : Host m}

/-- Truncate a potential outside a part. On internal edges it still produces
the original tension, and the only remaining terms are on the boundary. -/
private theorem finalHost_aux_truncate (Γ : ArcEndpoints (Fin v) (Fin H.h))
    (tensions : ∀ x, H.C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ.head c) - φ (Γ.tail c))
    (P : Fin v → Prop) (X D : Finset (Fin H.h))
    (inside : ∀ c ∈ X, P (Γ.tail c) ∧ P (Γ.head c))
    (outside : ∀ c ∉ X, c ∉ D → ¬ P (Γ.tail c) ∧ ¬ P (Γ.head c)) :
    shared H X ≤ spanOf (overQ H.C) D := by
  let C := overQ H.C
  intro x hx
  obtain ⟨y,hy,hys⟩ := (finalHost_aux_supported C X x).mp hx.1
  obtain ⟨z,hz,hzs⟩ := (finalHost_aux_supported C Xᶜ x).mp hx.2
  have ker : y-z ∈ kernel H.C := by
    change C *ᵥ (y-z) = 0
    rw [mulVec_sub,hy,hz,sub_self]
  obtain ⟨φ,hφ⟩ := (cographicRank_aux_tensions _ _ tensions _).mp ker
  let ψ := fun i ↦ if P i then φ i else 0
  let t := fun c ↦ ψ (Γ.head c) - ψ (Γ.tail c)
  have ht : C *ᵥ t = 0 := (cographicRank_aux_tensions _ _ tensions t).mpr ⟨ψ,fun _ ↦ rfl⟩
  refine (finalHost_aux_supported C D x).mpr ⟨y-t,by rw [mulVec_sub,hy,ht,sub_zero],?_⟩
  intro c hc
  by_cases mem : c ∈ X
  · obtain ⟨a,b⟩ := inside c mem
    have h := hφ c
    rw [Pi.sub_apply,hzs c (by simpa using mem),sub_zero] at h
    simp [t,ψ,a,b,h]
  obtain ⟨a,b⟩ := outside c mem hc
  simp [t,ψ,a,b,hys c mem]

/-- Delete the six anchors. Equation (F.4) gives at least four parts. Each
part needs at least three incident anchors, so every part has exactly three.
The boundary plane argument then excludes every remaining edge. -/
private theorem finalHost_aux_all {b : Block} (K : Configuration b)
    (final : NoneBelow (overQ K.H.C) 3) (Γ : ArcEndpoints (Fin v) (Fin K.H.h))
    (connected : Γ.Connected) (loopless : Γ.Loopless)
    (tensions : ∀ x, K.H.C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ.head c) - φ (Γ.tail c)) :
    ∀ c, ∃ (i j : Fin b.m) (a : i < j), K.H.anchor i j a = c := by
  obtain ⟨A,sz,low,anchors⟩ := finalHost_aux_six K.H b.many
  let G := deleteArcs Γ A
  let U := G.ConnectedComponent
  let _ := Fintype.ofFinite U
  let q : Fin v → U := G.connectedComponentMk
  have many : 4 ≤ Fintype.card U := by
    have h := (cographicRank K final Γ connected loopless tensions A).2
    change (rankOf (overQ K.H.C) A : ℤ) = (A.card : ℤ) + 1 - (Nat.card U : ℤ) at h
    rw [Nat.card_eq_fintype_card] at h
    omega
  have same (c) (hc : c ∉ A) : q (Γ.tail c) = q (Γ.head c) :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨loopless c,Or.inl ⟨c,hc,rfl,rfl⟩⟩
  let D := fun u ↦ A.filter (fun c ↦ q (Γ.tail c) = u ∨ q (Γ.head c) = u)
  have mem (u c) : c ∈ D u ↔ c ∈ A ∧ (q (Γ.tail c) = u ∨ q (Γ.head c) = u) :=
    Finset.mem_filter
  have cut (u) : 3 ≤ (D u).card ∧ rankOf (overQ K.H.C) (D u) < (D u).card := by
    have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w,ne⟩ := exists_ne u
    have sur : Function.Surjective q := by
      intro t
      induction t using SimpleGraph.ConnectedComponent.ind with
      | _ a => exact ⟨a,rfl⟩
    obtain ⟨a,ha⟩ := sur u
    obtain ⟨d,hd⟩ := sur w
    refine finalHost_aux_cut (H := K.H) Γ connected tensions (fun i ↦ q i = u)
      a d ha (fun t ↦ ne (hd.symm.trans t)) (D u) ?_
    intro c hc
    by_cases h : c ∈ A
    · exact iff_of_false (fun e ↦ hc ((mem _ _).mpr ⟨h,.inl e⟩))
        (fun e ↦ hc ((mem _ _).mpr ⟨h,.inr e⟩))
    rw [same c h]
  intro c
  apply anchors
  by_contra hc
  let u := q (Γ.tail c)
  let X := Aᶜ.filter (fun e ↦ q (Γ.tail e) = u)
  have dd := finalHost_aux_count many A sz (q ∘ Γ.tail) (q ∘ Γ.head) D mem (fun i ↦ (cut i).1) u
  have sub : A ⊆ Xᶜ := fun e he ↦ Finset.mem_compl.mpr fun hx ↦
    Finset.mem_compl.mp (Finset.mem_filter.mp hx).1 he
  have dis : Disjoint X (D u) := Finset.disjoint_left.mpr fun e he hd ↦
    Finset.mem_compl.mp (Finset.mem_filter.mp he).1 ((mem _ _).mp hd).1
  have bound := (cut u).2
  have empty : X = ∅ := by
    refine finalHost_aux_full final X (D u) (le_trans (by omega) (Finset.card_le_card sub))
      dd dis (by omega) (finalHost_aux_truncate Γ tensions (fun i ↦ q i = u) X (D u) ?_ ?_)
    · intro e he
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp he
      exact ⟨h2,(same e (Finset.mem_compl.mp h1)).symm.trans h2⟩
    intro e he hd
    by_cases h : e ∈ A
    · exact ⟨fun t ↦ hd ((mem _ _).mpr ⟨h,.inl t⟩),fun t ↦ hd ((mem _ _).mpr ⟨h,.inr t⟩)⟩
    have ne : q (Γ.tail e) ≠ u := fun t ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h,t⟩)
    exact ⟨ne,fun t ↦ ne ((same e h).trans t)⟩
  have h : c ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hc,rfl⟩
  simp [empty] at h

end

section

variable {m v h : ℕ} {H : Host m}

private def finalHost_aux_P (Γ : ArcEndpoints (Fin v) (Fin h)) :
    Matrix (Fin v) (Fin h) ℚ := Matrix.of fun i c ↦ χ Γ c i

private def finalHost_aux_ok (H : Host m) (Γ : ArcEndpoints (Fin v) (Fin H.h)) :=
  (∀ i, ∃ c, Γ.tail c = i ∨ Γ.head c = i) ∧
  ∀ x, overQ H.C *ᵥ x = 0 ↔ finalHost_aux_P Γ *ᵥ x = 0

private def finalHost_aux_Y (H : Host m) (Γ : ArcEndpoints (Fin v) (Fin H.h)) :=
  (finalHost_aux_P Γ).submatrix id (finalHost_aux_J H)

/-- Read the images of the unit columns to construct Υ. Equality of kernels
proves both the factorization and injectivity. -/
private theorem finalHost_aux_factor {Γ : ArcEndpoints (Fin v) (Fin H.h)}
    (ok : finalHost_aux_ok H Γ) :
    Function.Injective (finalHost_aux_Y H Γ).mulVecLin ∧
      ∀ c, finalHost_aux_Y H Γ *ᵥ (overQ H.C).col c = χ Γ c := by
  let C := overQ H.C
  let P := finalHost_aux_P Γ
  let Y := finalHost_aux_Y H Γ
  let B : Matrix (Fin H.h) (Fin H.d) ℚ := (1 : Matrix (Fin H.h) (Fin H.h) ℚ).submatrix id
    (finalHost_aux_J H)
  have cB : C * B = 1 := by
    ext i j
    have e : B.col j = Pi.single (finalHost_aux_J H j) 1 := by
      ext k; simp [B,Matrix.one_apply,Pi.single_apply]
    change (C * B).col j i = _
    rw [col_mul_eq_mulVec_col,e,mulVec_single_one,show C.col _ = _ from finalHost_aux_unit H j]
    simp [Pi.single_apply,Matrix.one_apply]
  have pB : P * B = Y := by
    ext i j
    simp [Matrix.mul_apply,B,Y,finalHost_aux_Y,P,Matrix.one_apply]
  constructor
  · intro x y he
    change Y *ᵥ x = Y *ᵥ y at he
    have h := (ok.2 (B *ᵥ (x-y))).mpr (by
      change P *ᵥ _ = 0
      rw [mulVec_mulVec,pB,mulVec_sub,he,sub_self])
    change C *ᵥ _ = 0 at h
    rwa [mulVec_mulVec,cB,one_mulVec,sub_eq_zero] at h
  intro c
  have h := (ok.2 (B *ᵥ C.col c - Pi.single c 1)).mp (by
    change C *ᵥ _ = 0
    rw [mulVec_sub,mulVec_mulVec,cB,one_mulVec,mulVec_single_one,sub_self])
  change P *ᵥ _ = 0 at h
  rw [mulVec_sub,mulVec_mulVec,pB,mulVec_single_one,sub_eq_zero] at h
  exact h

private theorem finalHost_aux_loop {Γ : ArcEndpoints (Fin v) (Fin H.h)}
    (ok : finalHost_aux_ok H Γ) : Γ.Loopless := by
  intro c h
  obtain ⟨inj,inc⟩ := finalHost_aux_factor ok
  apply absorption_aux_nz (H := H) (c := c)
  apply inj
  rw [map_zero,mulVecLin_apply,inc,χ,h,sub_self]

private theorem finalHost_aux_simple {Γ : ArcEndpoints (Fin v) (Fin H.h)}
    (ok : finalHost_aux_ok H Γ) : Function.Injective (ends Γ) := by
  intro i j e
  obtain ⟨inj,inc⟩ := finalHost_aux_factor ok
  by_contra ne
  refine H.simple ne ⟨absorption_aux_nz,absorption_aux_nz,?_⟩
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨1,inj ?_⟩
    rw [one_smul,mulVecLin_apply,mulVecLin_apply,inc,inc,χ,χ,a,b]
  refine ⟨-1,inj ?_⟩
  rw [neg_one_smul,map_neg,mulVecLin_apply,mulVecLin_apply,inc,inc,χ,χ,a,b,neg_sub]

private theorem finalHost_aux_connGraph {Γ : ArcEndpoints (Fin v) (Fin H.h)}
    (final : NoneBelow (overQ H.C) 3) (ok : finalHost_aux_ok H Γ) (ne : Nonempty (Fin H.h)) :
    Γ.Connected := by
  let G := SimpleGraph.fromRel fun u w ↦ ∃ c, Γ.tail c = u ∧ Γ.head c = w
  let q := G.connectedComponentMk
  have same (c) : q (Γ.tail c) = q (Γ.head c) :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨finalHost_aux_loop ok c,Or.inl ⟨c,rfl,rfl⟩⟩
  obtain ⟨a⟩ := ne
  have : Nonempty (Fin v) := ⟨Γ.tail a⟩
  refine ⟨?_⟩
  intro u w
  by_contra h
  have diff : q w ≠ q u := fun e ↦ h (SimpleGraph.ConnectedComponent.exact e.symm)
  let X := Finset.univ.filter fun c ↦ q (Γ.tail c) = q u
  have pos (A : Finset (Fin H.h)) (c : Fin H.h) (hc : c ∈ A) :
      1 ≤ rankOf (overQ H.C) A := by
    have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨c,hc⟩)
    have b := finalHost_aux_size H A
    by_contra small
    rw [show rankOf (overQ H.C) A = 0 by omega] at b
    omega
  obtain ⟨i,hi⟩ := ok.1 u
  obtain ⟨j,hj⟩ := ok.1 w
  have pin (c r) (e : Γ.tail c = r ∨ Γ.head c = r) : q (Γ.tail c) = q r :=
    e.elim (congrArg q) (fun t ↦ (same c).trans (congrArg q t))
  have xi : i ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pin i u hi⟩
  have xj : j ∈ Xᶜ := Finset.mem_compl.mpr fun t ↦
    diff ((pin j w hj).symm.trans (Finset.mem_filter.mp t).2)
  refine final 0 (by decide) X ⟨?_,pos X i xi,pos Xᶜ j xj⟩
  obtain ⟨inj,inc⟩ := finalHost_aux_factor ok
  let L := (finalHost_aux_Y H Γ).mulVecLin
  have vanish (A : Finset (Fin H.h)) (r : Fin v) (off : ∀ c ∈ A, q (Γ.tail c) ≠ q r)
      (x) (hx : x ∈ spanOf (overQ H.C) A) : L x r = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c,hc,rfl⟩ := hy
      have t : r ≠ Γ.tail c := fun e ↦ off c hc (congrArg q e.symm)
      have s : r ≠ Γ.head c := fun e ↦ off c hc ((same c).trans (congrArg q e.symm))
      simp [L,inc,χ,t,s]
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]
  suffices shared H X = ⊥ by change finrank ℚ (shared H X) = 0; rw [this,finrank_bot]
  refine eq_bot_iff.mpr fun x hx ↦ show x = 0 from inj ?_
  rw [map_zero]
  ext r
  by_cases e : q r = q u
  · exact vanish Xᶜ r (fun c hc t ↦ Finset.mem_compl.mp hc
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.trans e⟩)) x hx.2
  exact vanish X r (fun c hc t ↦ e (t.symm.trans (Finset.mem_filter.mp hc).2)) x hx.1

end

section

variable {m v h : ℕ} {H : Host m}

private theorem finalHost_aux_pos {a b i : Fin v} (p : (difference a b).val i = 1) : i = a := by
  by_contra h
  simp [difference,Pi.single_apply,h] at p
  split at p <;> norm_num at p

/-- If the difference of two signed incidences is an incidence, their two
positive ends or their two negative ends coincide. -/
private theorem finalHost_aux_meet {a b c d i j : Fin v} (ab : a ≠ b) (cd : c ≠ d)
    (e : difference a b - difference c d = difference i j) : a = c ∨ b = d := by
  by_contra! bad
  have x := congrArg (fun y : zeroSum v ↦ y.val a) e
  have y := congrArg (fun y : zeroSum v ↦ y.val d) e
  change (difference a b).val a - (difference c d).val a = (difference i j).val a at x
  change (difference a b).val d - (difference c d).val d = (difference i j).val d at y
  by_cases ad : a = d
  · subst d
    simp [difference,Pi.single_apply,ab,cd.symm] at x
    split_ifs at x <;> norm_num at x
  have ax : a = i := finalHost_aux_pos (by
    rw [← x]; simp [difference,ab,bad.1,ad])
  have dx : d = i := finalHost_aux_pos (by
    rw [← y]; simp [difference,Ne.symm ad,bad.2.symm,cd.symm])
  exact ad (ax.trans dx.symm)

private theorem finalHost_aux_triple {a b c : Fin v} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ∃ f : Fin 3 ↪ Fin v, f 0 = a ∧ f 1 = b ∧ f 2 = c := by
  refine ⟨⟨![a,b,c],?_⟩,rfl,rfl,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ab,ac,bc,ab.symm,ac.symm,bc.symm]

private theorem finalHost_aux_triangle {Γ : ArcEndpoints (Fin v) (Fin H.h)}
    (ok : finalHost_aux_ok H Γ) (T : Finset (Fin H.h)) (tri : GraphicHost.Triangle H.C T) :
    ∃ f : Fin 3 ↪ Fin v,
      T.image (ends Γ) = {s(f 0,f 1),s(f 1,f 2),s(f 2,f 0)} := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp tri.1
  obtain ⟨s,t,rel⟩ := ((propertiesOfTUMatrices H.C).2.2.2 H.tu).2.2.2 a b c tri
  let Y := finalHost_aux_Y H Γ
  have inc := (finalHost_aux_factor ok).2
  have edge (r : ℤˣ) (k : Fin H.h) :
      ∃ i j : Fin v, i ≠ j ∧ ends Γ k = s(i,j) ∧
        Y *ᵥ ((r.val : ℚ) • (overQ H.C).col k) = (difference i j).val := by
    change ∃ i j : Fin v, i ≠ j ∧ ends Γ k = s(i,j) ∧
        finalHost_aux_Y H Γ *ᵥ ((r.val : ℚ) • (overQ H.C).col k) = (difference i j).val
    rw [mulVec_smul,inc]
    rcases Int.units_eq_one_or r with rfl|rfl
    · exact ⟨_,_,finalHost_aux_loop ok k,rfl,by simp; rfl⟩
    exact ⟨_,_,(finalHost_aux_loop ok k).symm,Sym2.eq_swap,by simp [χ,neg_sub,difference]⟩
  obtain ⟨i,j,ij,ha,ea⟩ := edge s a
  obtain ⟨k,l,kl,hb,eb⟩ := edge (-t) b
  let p := Γ.tail c
  let q := Γ.head c
  have eq : difference i j - difference k l = difference p q := by
    apply Subtype.ext
    change (difference i j).val - (difference k l).val = χ Γ c
    rw [← ea,← eb,← inc,← mulVec_sub]
    apply congrArg (fun x ↦ Y *ᵥ x)
    ext r
    change (s.val : ℚ) * (H.C.col a r : ℚ) - ((-t).val : ℚ) * (H.C.col b r : ℚ) =
      (H.C.col c r : ℚ)
    rw [rel]
    simp
  have pq : p ≠ q := finalHost_aux_loop ok c
  simp only [Finset.image_insert,Finset.image_singleton,ha,hb,show ends Γ c = s(p,q) from rfl]
  rcases finalHost_aux_meet ij kl eq with rfl|rfl
  · have he : difference p q = difference l j := eq.symm.trans (by
      apply Subtype.ext
      simp only [Submodule.coe_sub,difference]
      abel)
    obtain ⟨rfl,rfl⟩ := finalHost_aux_eq pq he
    obtain ⟨f,h₀,h₁,h₂⟩ := finalHost_aux_triple ij pq.symm kl
    refine ⟨f,?_⟩
    rw [h₀,h₁,h₂]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind [Sym2.eq_swap]
  have he : difference p q = difference i k := eq.symm.trans (by
    apply Subtype.ext
    simp only [Submodule.coe_sub,difference]
    abel)
  obtain ⟨rfl,rfl⟩ := finalHost_aux_eq pq he
  obtain ⟨f,h₀,h₁,h₂⟩ := finalHost_aux_triple ij kl.symm pq
  refine ⟨f,?_⟩
  rw [h₀,h₁,h₂]
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  grind [Sym2.eq_swap]

end

section

variable {m v : ℕ} {H : Host m} {Γ : ArcEndpoints (Fin v) (Fin H.h)}

private def finalHost_aux_flip (Γ : ArcEndpoints (Fin v) (Fin H.h)) :
    ArcEndpoints (Fin v) (Fin H.h) := ⟨Γ.head,Γ.tail⟩

private theorem finalHost_aux_reverse (ok : finalHost_aux_ok H Γ) :
    finalHost_aux_ok H (finalHost_aux_flip (H := H) Γ) := by
  have eq : finalHost_aux_P (finalHost_aux_flip (H := H) Γ) = -finalHost_aux_P Γ := by
    ext i c
    simp [finalHost_aux_P,χ,finalHost_aux_flip]
  refine ⟨fun i ↦ (ok.1 i).imp fun _ h ↦ h.symm,fun x ↦ ?_⟩
  rw [ok.2,eq,neg_mulVec,neg_eq_zero]

private def finalHost_aux_F (H : Host m) (Γ : ArcEndpoints (Fin v) (Fin H.h)) :=
  (finalHost_aux_Y H Γ).mulVecLin.comp H.ω

private def finalHost_aux_face (H : Host m) (Γ : ArcEndpoints (Fin v) (Fin H.h))
    (z : Fin m) :=
  ∃ a, ∀ j, z < j → finalHost_aux_F H Γ (difference z j) a = 1

private theorem finalHost_aux_edge (ok : finalHost_aux_ok H Γ) (i j : Fin m) (lt : i < j) :
    ∃ a b : Fin v, a ≠ b ∧ finalHost_aux_F H Γ (difference i j) = (difference a b).val := by
  let c := H.anchor i j lt
  have n := finalHost_aux_loop ok c
  change ∃ a b : Fin v, a ≠ b ∧ finalHost_aux_Y H Γ *ᵥ H.ω (difference i j) = _
  have inc := (finalHost_aux_factor ok).2
  rcases H.anchored i j lt with e|e
  · exact ⟨_,_,n,by rw [e,inc]; rfl⟩
  exact ⟨_,_,n.symm,by rw [e,mulVec_neg,inc,χ,neg_sub]; rfl⟩

/-- The ordered differences from z share an end with the same sign. Reverse
all arcs if that common sign is negative. -/
private theorem finalHost_aux_orient (ok : finalHost_aux_ok H Γ) (z : Fin m) (more : ∃ j, z < j) :
    finalHost_aux_face H Γ z ∨ finalHost_aux_face H (finalHost_aux_flip (H := H) Γ) z := by
  let J := {j : Fin m // z < j}
  choose a b ne eq using fun j : J ↦ finalHost_aux_edge ok z j.val j.property
  have meet (i j : J) : a i = a j ∨ b i = b j := by
    rcases lt_trichotomy j.val i.val with lt|same|gt
    · obtain ⟨p,q,_,h⟩ := finalHost_aux_edge ok _ _ lt
      refine finalHost_aux_meet (ne i) (ne j) (i := p) (j := q) ?_
      apply Subtype.ext
      simp only [Submodule.coe_sub,← eq,← h,← map_sub]
      exact congrArg (finalHost_aux_F H Γ) (Subtype.ext (by
        simp only [Submodule.coe_sub,difference]; abel))
    · exact .inl (congrArg a (Subtype.ext same.symm))
    obtain ⟨p,q,_,h⟩ := finalHost_aux_edge ok _ _ gt
    refine finalHost_aux_meet (ne i) (ne j) (i := q) (j := p) ?_
    apply Subtype.ext
    rw [show (difference q p).val = -(difference p q).val from (neg_sub _ _).symm]
    simp only [Submodule.coe_sub,← eq,← h,← map_sub,← map_neg]
    exact congrArg (finalHost_aux_F H Γ) (Subtype.ext (by
      simp only [Submodule.coe_sub,Submodule.coe_neg,difference]; abel))
  by_cases all : ∀ i j : J, a i = a j
  · left
    obtain ⟨j,h⟩ := more
    let i : J := ⟨j,h⟩
    refine ⟨a i,fun k lt ↦ ?_⟩
    let l : J := ⟨k,lt⟩
    change finalHost_aux_F H Γ (difference z l.val) (a i) = 1
    rw [eq l,all i l]
    simp [difference,ne l]
  right
  push Not at all
  obtain ⟨i,j,n⟩ := all
  have same (k : J) : b i = b k := by
    rcases meet i k with t|t
    · exact ((meet i j).resolve_left n).trans ((meet j k).resolve_left (fun s ↦ n (t.trans s.symm)))
    exact t
  refine ⟨b i,fun k h ↦ ?_⟩
  have rev : finalHost_aux_Y H (finalHost_aux_flip (H := H) Γ) = -finalHost_aux_Y H Γ := by
    ext u l
    simp [finalHost_aux_Y,finalHost_aux_P,χ,finalHost_aux_flip]
  let r : J := ⟨k,h⟩
  have e : finalHost_aux_Y H Γ *ᵥ H.ω (difference z k) = (difference (a r) (b r)).val := eq r
  rw [finalHost_aux_F,LinearMap.comp_apply,mulVecLin_apply,rev,neg_mulVec,e,same r]
  simp [difference,(ne r).symm]

end

section

variable {m v : ℕ} {H : Host m} {Γ : ArcEndpoints (Fin v) (Fin H.h)}

private def finalHost_aux_zero (many : 4 ≤ m) : Fin m := ⟨0,by omega⟩

private theorem finalHost_aux_second (many : 4 ≤ m) :
    ∃ j, finalHost_aux_zero many < j := ⟨⟨1,by omega⟩,Nat.zero_lt_one⟩

private theorem finalHost_aux_pi (many : 4 ≤ m) (ok : finalHost_aux_ok H Γ)
    (face : finalHost_aux_face H Γ (finalHost_aux_zero many)) :
    ∃ π : Fin m ↪ Fin v, ∀ j, finalHost_aux_F H Γ (difference (finalHost_aux_zero many) j) =
      (difference (π (finalHost_aux_zero many)) (π j)).val := by
  let z := finalHost_aux_zero many
  obtain ⟨a,ha⟩ := face
  let F := finalHost_aux_F H Γ
  have ex (j : Fin m) : ∃ b, F (difference z j) = (difference a b).val := by
    by_cases eq : j = z
    · exact ⟨a,by rw [eq,show difference z z = 0 from Subtype.ext (sub_self _),map_zero]
                  exact (sub_self _).symm⟩
    have lt : z < j := lt_of_le_of_ne (Nat.zero_le j.val) (Ne.symm eq)
    obtain ⟨u,w,_,h⟩ := finalHost_aux_edge ok z j lt
    have e : a = u := finalHost_aux_pos ((congrFun h a).symm.trans (ha j lt))
    exact ⟨w,e.symm ▸ h⟩
  choose p hp using ex
  have inj : Function.Injective p := by
    intro i j h
    have he := (hp i).trans ((congrArg (fun w ↦ (difference a w).val) h).trans (hp j).symm)
    have eq := H.injective ((finalHost_aux_factor ok).1 he)
    have e := congrArg (fun x : zeroSum m ↦ x.val i) eq
    by_contra ne
    simp [difference,Pi.single_apply,ne] at e
  have e : p z = a := by
    have hz := hp z
    rw [show difference z z = 0 from Subtype.ext (sub_self _),map_zero] at hz
    by_contra ne
    have t := congrFun hz a
    simp [difference,Ne.symm ne] at t
  exact ⟨⟨p,inj⟩,fun j ↦ show F (difference z j) = (difference (p z) (p j)).val by
    rw [e,hp]⟩

private def finalHost_aux_real (many : 4 ≤ m) (final : NoneBelow (overQ H.C) 3)
    (ok : finalHost_aux_ok H Γ) (face : finalHost_aux_face H Γ (finalHost_aux_zero many)) :
    GraphicRealization H where
  v := v
  Γ := Γ
  connected := finalHost_aux_connGraph final ok (by
    obtain ⟨j,hj⟩ := finalHost_aux_second many
    exact ⟨H.anchor _ _ hj⟩)
  loopless := finalHost_aux_loop ok
  simple := finalHost_aux_simple ok
  e := Equiv.refl _
  Υ := finalHost_aux_Y H Γ
  injective := (finalHost_aux_factor ok).1
  incidence := (finalHost_aux_factor ok).2
  π := (finalHost_aux_pi many ok face).choose
  triangles := finalHost_aux_triangle ok
  traces := by
    intro ξ
    let z := finalHost_aux_zero many
    let π := (finalHost_aux_pi many ok face).choose
    let F := finalHost_aux_F H Γ
    have zero : ∑ i, ξ.val i = 0 := ξ.property
    have e : ξ = ∑ i, ξ.val i • difference i z := by
      apply Subtype.ext
      change ξ.val = (zeroSum m).subtype (∑ i, ξ.val i • difference i z)
      rw [map_sum]
      simp_rw [map_smul]
      ext j
      simp [difference,Finset.sum_apply,mul_sub,Finset.sum_sub_distrib,
        Pi.single_apply,zero]
    have eq (j) : F (difference j z) = (difference (π j) (π z)).val := by
      rw [show difference j z = -difference z j from Subtype.ext (neg_sub _ _).symm,map_neg]
      exact (congrArg Neg.neg ((finalHost_aux_pi many ok face).choose_spec j)).trans (neg_sub _ _)
    change F ξ = ∑ j, ξ.val j • Pi.single (π j) (1 : ℚ)
    conv => lhs; rw [e,map_sum]
    simp_rw [map_smul,eq,difference,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      zero,zero_smul,sub_zero]

end

section

variable {m v h : ℕ}

private def finalHost_aux_data (Γ : ArcEndpoints (Fin v) (Fin h)) : Value :=
  .pair (.idx v) (.pair (.indices (fun i ↦ (Γ.tail i).val)) (.indices (fun i ↦ (Γ.head i).val)))

private theorem finalHost_aux_diff {H : Host m} {Γ : ArcEndpoints (Fin v) (Fin H.h)}
    (many : 4 ≤ m) (ok : finalHost_aux_ok H Γ) (face : finalHost_aux_face H Γ (finalHost_aux_zero many))
    (i j : Fin m) :
    let p := (finalHost_aux_pi many ok face).choose
    finalHost_aux_F H Γ (difference i j) = (difference (p i) (p j)).val := by
  let z := finalHost_aux_zero many
  have e : difference i j = difference z j - difference z i := by
    apply Subtype.ext
    simp only [Submodule.coe_sub,difference]
    abel
  rw [e,map_sub,(finalHost_aux_pi many ok face).choose_spec,(finalHost_aux_pi many ok face).choose_spec]
  simp only [difference]
  abel

end

section

variable {Ω : Type} {E : Env Ω} {m v : Ω → ℕ} {H : ∀ u, Host (m u)}
  {Γ : ∀ u, ArcEndpoints (Fin (v u)) (Fin (H u).h)}

private theorem finalHost_aux_readDiff {i j : ∀ u, Fin (m u)}
    (hh : SP E (fun u ↦ (H u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .rats ((H u).ω (difference (i u) (j u)))) := by
  have lt : SP E (fun u ↦ .bit (decide (i u < j u))) := hi.lt hj
  refine lt.branchOn (fun F l ↦ ?_) (fun F l ↦ ?_)
  · exact absorption_aux_anchorRead (hh.pull l) (hi.pull l) (hj.pull l) (fun u ↦ u.property)
  have gt : SP F (fun u ↦ .bit (decide (j u.val < i u.val))) := (hj.pull l).lt (hi.pull l)
  refine gt.branchOn (fun G r ↦ ?_) (fun G r ↦ ?_)
  · let p := r.trans l
    exact (absorption_aux_negRun (absorption_aux_anchorRead (hh.pull p) (hj.pull p) (hi.pull p)
      (fun u ↦ u.property))).congr fun u ↦ congrArg Value.rats
        (coordinatesAtASeparation_aux_rev _ _ _).symm
  have d : SP G (fun u ↦ .idx (H u.val.val).d) := (hh.pull (r.trans l)).snd.fst.len
  have z : SP G (fun u ↦ .rats (0 : Fin (H u.val.val).d → ℚ)) :=
    d.vector fun _ _ _ ↦ Run.zeroQ _
  exact z.congr fun u ↦ by
    rw [le_antisymm (not_lt.mp u.property) (not_lt.mp u.val.property),
      show difference (j u.val.val) (j u.val.val) = 0 from Subtype.ext (sub_self _),map_zero]

private theorem finalHost_aux_JRun (hh : SP E (fun u ↦ (H u).input)) :
    SP E (fun u ↦ .indices fun i ↦ (finalHost_aux_J (H u) i).val) := by
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  refine hc.len.vec fun F l hi ↦ ?_
  let R := fun i : Steps (fun u ↦ (H u).d) ↦ fun c ↦ (overQ (H i.1).C).col c = Pi.single i.2 1
  have ex (i) : ∃ c, R i c := ⟨_,finalHost_aux_unit _ _⟩
  have ht : SP F (fun i ↦ .rats (Pi.single i.2 1 : Fin (H i.1).d → ℚ)) := by
    refine (hc.len.pull l).vector fun G r hj ↦ ?_
    exact ((hj.eq (hi.pull r)).iteQ (Run.oneQ G) (Run.zeroQ G)).congr fun j ↦ by
      simp [Pi.single_apply,Fin.val_inj]
  refine ((hh.fst.pull l).selectIndex (R := R) ex ?_).congr fun i ↦ ?_
  · intro G r hj
    exact absorption_aux_eqRun ((hc.pull (r.trans l)).matrixColumn hj) (ht.pull r)
  have eq := (show (overQ (H i.1).C).col (pick (ex i)) = _ from pick_spec (ex i)).trans
    (finalHost_aux_unit (H i.1) i.2).symm
  have t : pick (ex i) = finalHost_aux_J (H i.1) i.2 := by
    by_contra ne
    exact (H i.1).simple ne ⟨absorption_aux_nz,absorption_aux_nz,1,by rw [one_smul,eq]⟩
  rw [t]

private theorem finalHost_aux_YRun (hh : SP E (fun u ↦ (H u).input))
    (hg : SP E (fun u ↦ finalHost_aux_data (Γ u))) :
    SP E (fun u ↦ .mat (finalHost_aux_Y (H u) (Γ u))) := by
  have hp : SP E (fun u ↦ .mat (finalHost_aux_P (Γ u))) := by
    refine hg.fst.vec fun F l hi ↦ (hh.fst.pull l).vector fun G r hc ↦ ?_
    let w := (hg.snd.pull (r.trans l))
    have a := ((hi.pull r).eq (w.fst.indexAt hc)).iteQ (Run.oneQ G) (Run.zeroQ G)
    have b := ((hi.pull r).eq (w.snd.indexAt hc)).iteQ (Run.oneQ G) (Run.zeroQ G)
    exact (a.subQ b).congr fun i ↦ by simp [finalHost_aux_P,χ,Pi.single_apply,Fin.val_inj]
  exact hp.pickColumns (finalHost_aux_JRun hh)

end

section

variable {Ω : Type} {E : Env Ω} {m v : Ω → ℕ} {H : ∀ u, Host (m u)}
  {Γ : ∀ u, ArcEndpoints (Fin (v u)) (Fin (H u).h)}

private theorem finalHost_aux_faceRun (many : ∀ u, 4 ≤ m u) (hh : SP E (fun u ↦ (H u).input))
    (hy : SP E (fun u ↦ .mat (finalHost_aux_Y (H u) (Γ u)))) :
    SP E (fun u ↦ .bit (decide (finalHost_aux_face (H u) (Γ u) (finalHost_aux_zero (many u))))) := by
  let z := fun u ↦ finalHost_aux_zero (many u)
  have hn : SP E (fun u ↦ .idx (m u)) := hh.snd.snd.len
  let R := fun u a ↦ ∀ j, z u < j → finalHost_aux_F (H u) (Γ u) (difference (z u) j) a = 1
  refine (hy.len.any (R := R) ?_).iff fun _ ↦ Iff.rfl
  intro F l hi
  refine ((hn.pull l).all (R := fun i j ↦ z i.1 < j →
    finalHost_aux_F (H i.1) (Γ i.1) (difference (z i.1) j) i.2 = 1) ?_).iff fun _ ↦ Iff.rfl
  intro G r hj
  let p := r.trans l
  have hv := finalHost_aux_readDiff (E := G) (i := fun j ↦ z j.1.1) (j := Sigma.snd) (hh.pull p)
    (Run.zero G) hj
  exact ((Run.zero G).lt hj).imp
    ((((hy.pull p).mulVec hv).entry (hi.pull r)).eqQ (Run.oneQ G))

private theorem finalHost_aux_realRun (many : ∀ u, 4 ≤ m u)
    (final : ∀ u, NoneBelow (overQ (H u).C) 3) (ok : ∀ u, finalHost_aux_ok (H u) (Γ u))
    (face : ∀ u, finalHost_aux_face (H u) (Γ u) (finalHost_aux_zero (many u)))
    (hh : SP E (fun u ↦ (H u).input)) (hg : SP E (fun u ↦ finalHost_aux_data (Γ u))) :
    SP E (fun u ↦ (finalHost_aux_real (many u) (final u) (ok u) (face u)).encode) := by
  let π := fun u ↦ (finalHost_aux_pi (many u) (ok u) (face u)).choose
  have hn : SP E (fun u ↦ .idx (m u)) := hh.snd.snd.len
  have hy := finalHost_aux_YRun hh hg
  have hp : SP E (fun u ↦ .indices fun i ↦ (π u i).val) := by
    refine hn.vec fun F l hi ↦ ?_
    let R := fun i : Steps m ↦ fun a ↦ ∃ j,
      finalHost_aux_F (H i.1) (Γ i.1) (difference i.2 j) a = 1
    have ex (i) : ∃ a, R i a := by
      have : Nontrivial (Fin (m i.1)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; have := many i.1; omega)
      obtain ⟨j,ne⟩ := exists_ne i.2
      refine ⟨π i.1 i.2,j,?_⟩
      rw [finalHost_aux_diff (many i.1) (ok i.1) (face i.1)]
      simp [π,difference,ne.symm]
    refine ((hg.fst.pull l).selectIndex (R := R) ex ?_).congr fun i ↦ ?_
    · intro G r ha
      refine (hn.pull (r.trans l)).any fun D s hj ↦ ?_
      let p := s.trans (r.trans l)
      have hv := finalHost_aux_readDiff (E := D) (i := fun j ↦ j.1.1.2) (j := Sigma.snd)
        (hh.pull p) (hi.pull (s.trans r)) hj
      exact (((hy.pull p).mulVec hv).entry (ha.pull s)).eqQ (Run.oneQ D)
    obtain ⟨j,h⟩ := pick_spec (ex i)
    rw [finalHost_aux_diff (many i.1) (ok i.1) (face i.1)] at h
    exact congrArg (fun a : Fin (v i.1) ↦ Value.idx a.val) (finalHost_aux_pos h)
  have he : SP E (fun u ↦ .vec (H u).h fun c ↦ .idx c.val) :=
    hh.fst.vec fun _ _ hi ↦ hi
  have ha : SP E (fun u ↦ .vec (H u).h fun c ↦ .endpoints ((Γ u).tail c,(Γ u).head c)) :=
    hh.fst.vec fun _ l hi ↦ ((hg.snd.fst.pull l).indexAt hi).both
      ((hg.snd.snd.pull l).indexAt hi)
  exact hg.fst.both (ha.both (he.both (hy.both hp)))

private theorem finalHost_aux_finish (many : ∀ u, 4 ≤ m u)
    (final : ∀ u, NoneBelow (overQ (H u).C) 3) (ok : ∀ u, finalHost_aux_ok (H u) (Γ u))
    (hh : SP E (fun u ↦ (H u).input)) (hg : SP E (fun u ↦ finalHost_aux_data (Γ u))) :
    ∃ G : ∀ u, GraphicRealization (H u), SP E (fun u ↦ (G u).encode) := by
  let P := fun u ↦ finalHost_aux_face (H u) (Γ u) (finalHost_aux_zero (many u))
  have no (u) (n : ¬ P u) :=
    (finalHost_aux_orient (ok u) _ (finalHost_aux_second (many u))).resolve_left n
  let G := fun u ↦ if t : P u then finalHost_aux_real (many u) (final u) (ok u) t
    else finalHost_aux_real (many u) (final u) (finalHost_aux_reverse (ok u)) (no u t)
  have test : SP E (fun u ↦ .bit (decide (P u))) :=
    finalHost_aux_faceRun many hh (finalHost_aux_YRun hh hg)
  refine ⟨G,test.branchOn (fun F l ↦ ?_) (fun F l ↦ ?_)⟩
  · exact (finalHost_aux_realRun (E := F) (Γ := fun i ↦ Γ i.val) (H := fun i ↦ H i.val) (fun i ↦ many i.val) (fun i ↦ final i.val) (fun i ↦ ok i.val)
      (fun i ↦ i.property) (hh.pull l) (hg.pull l)).congr fun i ↦ by unfold G; rw [dite_eq_left i.property]
  have rev := hg.fst.both (hg.snd.snd.both hg.snd.fst)
  exact (finalHost_aux_realRun (E := F) (H := fun i ↦ H i.val) (Γ := fun i ↦ finalHost_aux_flip (H := H i.val) (Γ i.val)) (fun i ↦ many i.val) (fun i ↦ final i.val)
    (fun i ↦ finalHost_aux_reverse (ok i.val)) (fun i ↦ no i.val i.property)
    (hh.pull l) (rev.pull l)).congr fun i ↦ by unfold G; rw [dite_eq_right i.property]

end

section

variable {m v : ℕ} {H : Host m}

private def finalHost_aux_anchorOnly (H : Host m) :=
  ∀ c, ∃ (i j : Fin m) (a : i < j), H.anchor i j a = c

private theorem finalHost_aux_pair (all : finalHost_aux_anchorOnly H) (c) :
    ∃ i j, H.ω (difference i j) = (overQ H.C).col c := by
  obtain ⟨i,j,a,rfl⟩ := all c
  rcases H.anchored i j a with e|e
  · exact ⟨i,j,e⟩
  exact ⟨j,i,by rw [coordinatesAtASeparation_aux_rev,e,neg_neg]⟩

private def finalHost_aux_complete (all : finalHost_aux_anchorOnly H) :
    ArcEndpoints (Fin m) (Fin H.h) :=
  ⟨fun c ↦ (finalHost_aux_pair all c).choose,fun c ↦ (finalHost_aux_pair all c).choose_spec.choose⟩

private theorem finalHost_aux_ident (all : finalHost_aux_anchorOnly H) {i j c}
    (e : H.ω (difference i j) = (overQ H.C).col c) :
    i = (finalHost_aux_complete all).tail c ∧ j = (finalHost_aux_complete all).head c := by
  have n : i ≠ j := by
    rintro rfl
    rw [show difference i i = 0 from Subtype.ext (sub_self _),map_zero] at e
    exact absorption_aux_nz e.symm
  exact finalHost_aux_eq n (H.injective
    (e.trans (finalHost_aux_pair all c).choose_spec.choose_spec.symm))

private theorem finalHost_aux_completeOk (many : 4 ≤ m) (all : finalHost_aux_anchorOnly H) :
    finalHost_aux_ok H (finalHost_aux_complete all) := by
  let Γ := finalHost_aux_complete all
  have hit (i j : Fin m) (lt : i < j) :
      let c := H.anchor i j lt
      (Γ.tail c = i ∧ Γ.head c = j) ∨ (Γ.tail c = j ∧ Γ.head c = i) := by
    rcases H.anchored i j lt with e|e
    · exact .inl ((finalHost_aux_ident all e).imp Eq.symm Eq.symm)
    exact .inr ((finalHost_aux_ident all (i := j) (j := i) (c := H.anchor i j lt)
      (by rw [coordinatesAtASeparation_aux_rev,e,neg_neg])).imp Eq.symm Eq.symm)
  constructor
  · intro i
    have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    obtain ⟨j,hj⟩ := exists_ne i
    rcases lt_or_gt_of_ne hj with lt|lt
    · exact ⟨_,(hit j i lt).elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.1)⟩
    exact ⟨_,(hit i j lt).elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.2)⟩
  intro x
  let y := ∑ c, x c • difference (Γ.tail c) (Γ.head c)
  have he (c) : H.ω (difference (Γ.tail c) (Γ.head c)) = (overQ H.C).col c :=
    (finalHost_aux_pair all c).choose_spec.choose_spec
  have a : H.ω y = overQ H.C *ᵥ x := by
    unfold y
    rw [map_sum]
    simp_rw [map_smul,he]
    ext i
    simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
  have b : y.val = finalHost_aux_P Γ *ᵥ x := by
    change (zeroSum m).subtype y = _
    unfold y
    rw [map_sum]
    simp_rw [map_smul]
    ext i
    simp [finalHost_aux_P,mulVec,dotProduct,Finset.sum_apply,χ,difference,mul_comm]
  rw [← a,← b]
  exact ⟨fun h ↦ congrArg Subtype.val (H.injective (h.trans (map_zero H.ω).symm)),
    fun h ↦ by rw [show y = 0 from Subtype.ext h,map_zero]⟩

end

section

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {H : ∀ u, Host (m u)}

private theorem finalHost_aux_completeRun (all : ∀ u, finalHost_aux_anchorOnly (H u))
    (hh : SP E (fun u ↦ (H u).input)) :
    SP E (fun u ↦ finalHost_aux_data (finalHost_aux_complete (all u))) := by
  have hn : SP E (fun u ↦ .idx (m u)) := hh.snd.snd.len
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  let Γ := fun u ↦ finalHost_aux_complete (all u)
  have tail : SP E (fun u ↦ .indices fun c ↦ ((Γ u).tail c).val) := by
    refine hh.fst.vec fun F l ht ↦ ?_
    let R := fun c : Steps (fun u ↦ (H u).h) ↦ fun i ↦
      ∃ j, (H c.1).ω (difference i j) = (overQ (H c.1).C).col c.2
    have ex (c) : ∃ i, R c i := finalHost_aux_pair (all c.1) c.2
    refine ((hn.pull l).selectIndex (R := R) ex ?_).congr fun c ↦ ?_
    · intro G r hi
      refine (hn.pull (r.trans l)).any fun D s hj ↦ ?_
      let p := s.trans (r.trans l)
      exact absorption_aux_eqRun (finalHost_aux_readDiff (hh.pull p) (hi.pull s) hj)
        (((hc.pull l).matrixColumn ht).pull (s.trans r))
    obtain ⟨j,hj⟩ := pick_spec (ex c)
    exact congrArg (fun i : Fin (m c.1) ↦ Value.idx i.val) (finalHost_aux_ident (all c.1) hj).1
  refine hn.both (tail.both (hh.fst.vec fun F l ht ↦ ?_))
  let R := fun c : Steps (fun u ↦ (H u).h) ↦ fun j ↦
    (H c.1).ω (difference ((Γ c.1).tail c.2) j) = (overQ (H c.1).C).col c.2
  have ex (c) : ∃ j, R c j := (finalHost_aux_pair (all c.1) c.2).choose_spec
  refine ((hn.pull l).selectIndex (R := R) ex ?_).congr fun c ↦ ?_
  · intro G r hj
    exact absorption_aux_eqRun (finalHost_aux_readDiff (E := G) (i := fun i ↦ (Γ i.1.1).tail i.1.2)
      (hh.pull (r.trans l)) (((tail.pull l).indexAt ht).pull r) hj)
      (((hc.pull l).matrixColumn ht).pull r)
  exact congrArg (fun j : Fin (m c.1) ↦ Value.idx j.val)
    (finalHost_aux_ident (all c.1) (pick_spec (ex c))).2

end

section

variable {m v h n : ℕ} {H : Host m}

/-- Use the incident vertex list from the indexed graph in Theorem 6.4. -/
private def finalHost_aux_vertices (G : Polyhedra.Digraph v h) :=
  (List.ofFn G.tail ++ List.ofFn G.head).eraseDups

private theorem finalHost_aux_nodup (l : List (Fin v)) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp [List.mem_eraseDups],finalHost_aux_nodup _⟩
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem finalHost_aux_mem (G : Polyhedra.Digraph v h) (i : Fin v) :
    i ∈ finalHost_aux_vertices G ↔ (∃ c, G.tail c = i) ∨ ∃ c, G.head c = i := by
  simp only [finalHost_aux_vertices,List.mem_eraseDups,List.mem_append,List.mem_ofFn]

private def finalHost_aux_pack (G : Polyhedra.Digraph v h) :
    Polyhedra.Digraph (finalHost_aux_vertices G).length h :=
  let L := finalHost_aux_vertices G
  ⟨fun c ↦ ⟨L.idxOf (G.tail c),List.idxOf_lt_length_of_mem
      ((finalHost_aux_mem G _).mpr (.inl ⟨c,rfl⟩))⟩,
    fun c ↦ ⟨L.idxOf (G.head c),List.idxOf_lt_length_of_mem
      ((finalHost_aux_mem G _).mpr (.inr ⟨c,rfl⟩))⟩⟩

private theorem finalHost_aux_graphData (G : Polyhedra.Digraph v h) (c : Fin h) :
    indexedGraph G.tail G.head = finalHost_aux_data (finalHost_aux_pack G) := by
  have pos : 1 ≤ (finalHost_aux_vertices G).length :=
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ((finalHost_aux_pack G).tail c).isLt)
  have size := max_eq_right ((min_le_right v 1).trans pos)
  unfold indexedGraph
  change Value.pair (.idx (max (min v 1) (finalHost_aux_vertices G).length)) _ = _
  rw [size]
  rfl

private theorem finalHost_aux_incident (G : Polyhedra.Digraph v h)
    (i : Fin (finalHost_aux_vertices G).length) :
    ∃ c, (finalHost_aux_pack G).tail c = i ∨ (finalHost_aux_pack G).head c = i := by
  let L := finalHost_aux_vertices G
  have nd : L.Nodup := finalHost_aux_nodup _
  rcases (finalHost_aux_mem G _).mp (L.get_mem i) with ⟨c,e⟩|⟨c,e⟩
  · refine ⟨c,.inl (Fin.ext ?_)⟩
    change L.idxOf (G.tail c) = i.val
    rw [e,List.get_idxOf nd]
  refine ⟨c,.inr (Fin.ext ?_)⟩
  change L.idxOf (G.head c) = i.val
  rw [e,List.get_idxOf nd]

private theorem finalHost_aux_packOut (G : Polyhedra.Digraph v h) (x : Fin h → ℤ) :
    G.outflow x = 0 ↔ (finalHost_aux_pack G).outflow x = 0 := by
  let Γ := finalHost_aux_pack G
  let L := finalHost_aux_vertices G
  let f := L.get
  have nd : L.Nodup := finalHost_aux_nodup _
  have inj : Function.Injective f := fun _ _ e ↦ nd.get_inj_iff.mp e
  have t (c) : f (Γ.tail c) = G.tail c := List.idxOf_get _
  have s (c) : f (Γ.head c) = G.head c := List.idxOf_get _

  have eq (i) : G.outflow x (f i) = Γ.outflow x i := by
    simp only [ArcEndpoints.outflow,GroupConstrainedIP.contribution,Pi.sub_apply,← t,← s,
      show ∀ a b, f a = f b ↔ a = b from fun _ _ ↦ inj.eq_iff]
  constructor
  · intro e
    exact funext fun i ↦ (eq i).symm.trans (congrFun e _)
  intro e
  ext i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    exact (eq j).trans (congrFun e j)
  push Not at h
  simp [ArcEndpoints.outflow,GroupConstrainedIP.contribution,← t,← s,h]

private theorem finalHost_aux_graphOk (Γ : Polyhedra.Digraph v H.h)
    (hit : ∀ i, ∃ c, Γ.tail c = i ∨ Γ.head c = i)
    (h : ∀ x, H.C *ᵥ x = 0 ↔ Γ.outflow x = 0) :
    finalHost_aux_ok H Γ := by
  refine ⟨hit,?_⟩
  intro x
  obtain ⟨r,hr,z,hz⟩ := cographicRank_aux_clear x
  have cast {n : ℕ} (A : Matrix (Fin n) (Fin H.h) ℚ) (y : Fin n → ℤ)
      (e : A *ᵥ (fun i ↦ (z i : ℚ)) = fun i ↦ (y i : ℚ)) :
      A *ᵥ x = 0 ↔ y = 0 := by
    rw [hz,mulVec_smul] at e
    have iff : r • (A *ᵥ x) = 0 ↔ y = 0 := by rw [e]; simp [funext_iff]
    simpa [hr] using iff
  have a : overQ H.C *ᵥ x = 0 ↔ H.C *ᵥ z = 0 := by
    apply cast
    ext i
    simp [overQ,mulVec,dotProduct]
  rw [a,h]
  symm
  apply cast
  ext i
  simp [finalHost_aux_P,χ,mulVec,dotProduct,Pi.single_apply,ArcEndpoints.outflow,
    GroupConstrainedIP.contribution,sub_mul,Finset.sum_sub_distrib,eq_comm]

end

section

variable {m n v : ℕ} {H : Host m}

private def finalHost_aux_relabel (S : SignedSumTree n 1 0)
    (G : Polyhedra.Digraph v (S.cols 0)) : Polyhedra.Digraph v n :=
  ⟨G.tail ∘ finalHost_aux_index S.toSumTree,G.head ∘ finalHost_aux_index S.toSumTree⟩

private theorem finalHost_aux_graphic (S : SignedSumTree H.h 1 0) (valid : S.Valid H.C)
    (G : Polyhedra.Digraph v (S.cols 0)) (h : S.model 0 = .graphic v G) :
    finalHost_aux_ok H (finalHost_aux_relabel S (finalHost_aux_pack G)) := by
  have bag := (valid.2.2.2.2.2.2 0).2.2
  rw [h] at bag
  obtain ⟨_,ker,_⟩ := bag
  let e := finalHost_aux_index S.toSumTree
  let A := finalHost_aux_pack G
  apply finalHost_aux_graphOk
  · intro i
    obtain ⟨c,hc⟩ := finalHost_aux_incident G i
    obtain ⟨k,rfl⟩ := e.surjective c
    exact ⟨k,hc⟩
  intro x
  rw [finalHost_aux_kernel S valid,ker,finalHost_aux_packOut]
  have eq : A.outflow (x ∘ e.symm) = (finalHost_aux_relabel S A).outflow x := by
    ext i
    simp only [ArcEndpoints.outflow,Pi.sub_apply,GroupConstrainedIP.contribution]
    congr 1 <;> rw [← Equiv.sum_comp e] <;>
      simp only [Function.comp_apply,Equiv.symm_apply_apply,finalHost_aux_relabel,e] <;> rfl
  exact iff_of_eq (congrArg (· = 0) eq)

private def finalHost_aux_isGraph (S : SignedSumTree n 1 0) :=
  ∃ (v : ℕ) (G : Polyhedra.Digraph v (S.cols 0)), S.model 0 = .graphic v G

private theorem finalHost_aux_other {b : Block} (K : Configuration b)
    (final : NoneBelow (overQ K.H.C) 3) (S : SignedSumTree K.H.h 1 0)
    (valid : S.Valid K.H.C) (no : ¬ finalHost_aux_isGraph S) : finalHost_aux_anchorOnly K.H := by
  have bag := (valid.2.2.2.2.2.2 0).2.2
  cases h : S.model 0 with
  | graphic v G => exact (no ⟨_,_,h⟩).elim
  | rTen f => exact (finalHost_aux_notTen (le_trans (by decide) b.many) S valid f h).elim
  | cographic v G =>
    rw [h] at bag
    obtain ⟨conn,loop,ker,_⟩ := bag
    let e := finalHost_aux_index S.toSumTree
    let Γ := finalHost_aux_relabel S G
    have same : (fun i j ↦ ∃ c, Γ.tail c = i ∧ Γ.head c = j) =
        fun i j ↦ ∃ c, G.tail c = i ∧ G.head c = j := by
      funext i j
      apply propext
      constructor
      · rintro ⟨c,hc⟩
        exact ⟨e c,hc⟩
      rintro ⟨c,hc⟩
      obtain ⟨k,rfl⟩ := e.surjective c
      exact ⟨k,hc⟩
    refine finalHost_aux_all K final Γ ?_ (fun c ↦ loop (e c)) ?_
    · unfold ArcEndpoints.Connected
      rw [same]
      exact conn
    intro x
    rw [finalHost_aux_kernel S valid,ker]
    refine exists_congr fun φ ↦ ⟨fun hx c ↦ ?_,fun hx c ↦ ?_⟩
    · simpa only [Γ,finalHost_aux_relabel,e,Function.comp_apply,Equiv.symm_apply_apply] using hx (e c)
    obtain ⟨k,rfl⟩ := e.surjective c
    simpa only [Γ,finalHost_aux_relabel,e,Function.comp_apply,Equiv.symm_apply_apply] using hx k

end

section

variable {Ω : Type} {E : Env Ω} {n v : Ω → ℕ} {S : ∀ u, SignedSumTree (n u) 1 0}

private theorem finalHost_aux_tag (hs : SP E (fun u ↦ (S u).indexedEncode)) :
    SP E (fun u ↦ .bit (decide (finalHost_aux_isGraph (S u)))) := by
  have code : SP E (fun u ↦ SignedSumTree.indexedModelCode ((S u).model 0)) :=
    (hs.snd.fst.get (i := fun _ ↦ 0) (Run.zero E)).snd.snd
  let tag := fun {c : ℕ} (a : BagModel c) ↦ match a with
    | .graphic _ _ => 0
    | .cographic _ _ => 1
    | .rTen _ => 2
  have first : SP E (fun u ↦ .idx (tag ((S u).model 0))) := by
    let rest := fun {c : ℕ} (a : BagModel c) ↦ match a with
      | .graphic _ G => indexedGraph G.tail G.head
      | .cographic _ G => indexedGraph G.tail G.head
      | .rTen f => Value.vec c fun j ↦ .vec 5 fun i ↦ .bit (decide (f j i ≠ 0))
    have pair : SP E (fun u ↦ .pair (.idx (tag ((S u).model 0))) (rest ((S u).model 0))) :=
      code.congr fun u ↦ by cases (S u).model 0 <;> rfl
    exact pair.fst
  refine (first.eq (Run.zero E)).iff fun u ↦ ?_
  unfold finalHost_aux_isGraph
  cases (S u).model 0 <;> simp [tag]

private theorem finalHost_aux_slot {f : ∀ u, Fin ((S u).cols 0) → Fin (v u)}
    (hs : SP E (fun u ↦ (S u).indexedEncode)) (hf : SP E (fun u ↦ .indices fun i ↦ (f u i).val)) :
    SP E (fun u ↦ .indices fun i ↦ (f u (finalHost_aux_index (S u).toSumTree i)).val) := by
  refine hs.snd.snd.fst.len.vec fun F l hi ↦ ?_
  exact (hf.pull l).get (i := fun i : Steps n ↦ finalHost_aux_index (S i.1).toSumTree i.2)
    (((hs.snd.snd.fst.pull l).get (i := Sigma.snd) hi).snd)

private theorem finalHost_aux_graphRun {G : ∀ u, Polyhedra.Digraph (v u) ((S u).cols 0)}
    (hs : SP E (fun u ↦ (S u).indexedEncode)) (h : ∀ u, (S u).model 0 = .graphic (v u) (G u))
    (c : ∀ u, Fin (n u)) :
    SP E (fun u ↦ finalHost_aux_data (finalHost_aux_relabel (S u) (finalHost_aux_pack (G u)))) := by
  have code : SP E (fun u ↦ .pair (.idx 0) (finalHost_aux_data (finalHost_aux_pack (G u)))) := by
    refine (hs.snd.fst.get (i := fun _ ↦ 0) (Run.zero E)).snd.snd.congr fun u ↦ ?_
    rw [h,← finalHost_aux_graphData _ (finalHost_aux_index (S u).toSumTree (c u))]
    rfl
  let A := fun u ↦ finalHost_aux_pack (G u)
  exact code.snd.fst.both ((finalHost_aux_slot (f := fun u ↦ (A u).tail) hs code.snd.snd.fst).both
    (finalHost_aux_slot (f := fun u ↦ (A u).head) hs code.snd.snd.snd))

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {S : ∀ u, SignedSumTree (K u).H.h 1 0}

/-- The sole bag yields either a directed graph or the complete anchor set.
In both cases postprocessing uses the same incidence and terminal construction. -/
private theorem finalHost_aux_post (final : ∀ u, NoneBelow (overQ (K u).H.C) 3)
    (valid : ∀ u, (S u).Valid (K u).H.C)
    (hh : SP E (fun u ↦ (K u).H.input)) (hs : SP E (fun u ↦ (S u).indexedEncode)) :
    ∃ G : ∀ u, GraphicRealization (K u).H, SP E (fun u ↦ (G u).encode) := by
  let P := fun u ↦ finalHost_aux_isGraph (S u)
  let I := {u // P u}
  let J := {u // ¬ P u}
  have yes : ∃ G : ∀ i : I, GraphicRealization (K i.val).H,
      SP (E.on P) (fun i ↦ (G i).encode) := by
    have graphic (i : I) : ∃ (v : ℕ) (G : Polyhedra.Digraph v ((S i.val).cols 0)),
        (S i.val).model 0 = .graphic v G := i.property
    choose v G h using graphic
    have real (i : I) : Nonempty (Fin (K i.val).H.h) := by
      obtain ⟨j,hj⟩ := finalHost_aux_second (b i.val).many
      exact ⟨(K i.val).H.anchor _ _ hj⟩
    have run := finalHost_aux_graphRun (E := E.on P) (S := fun i ↦ S i.val) (G := G)
      (hs.pull (E.on_lift P)) h (fun i ↦ Classical.choice (real i))
    exact finalHost_aux_finish (E := E.on P) (H := fun i ↦ (K i.val).H)
      (Γ := fun i ↦ finalHost_aux_relabel (S i.val) (finalHost_aux_pack (G i)))
      (fun i ↦ (b i.val).many) (fun i ↦ final i.val)
      (fun i ↦ finalHost_aux_graphic (S i.val) (valid i.val) (G i) (h i))
      (hh.pull (E.on_lift P)) run
  have no : ∃ G : ∀ i : J, GraphicRealization (K i.val).H,
      SP (E.on fun u ↦ ¬ P u) (fun i ↦ (G i).encode) := by
    have all (i : J) := finalHost_aux_other (K i.val) (final i.val) (S i.val) (valid i.val) i.property
    let D := E.on fun u ↦ ¬ P u
    have h := hh.pull (E.on_lift fun u ↦ ¬ P u)
    exact finalHost_aux_finish (E := D) (H := fun i ↦ (K i.val).H)
      (Γ := fun i ↦ finalHost_aux_complete (all i))
      (fun i ↦ (b i.val).many) (fun i ↦ final i.val)
      (fun i ↦ finalHost_aux_completeOk (b i.val).many (all i)) h
      (finalHost_aux_completeRun (E := D) (H := fun i ↦ (K i.val).H) all h)
  obtain ⟨A,ha⟩ := yes
  obtain ⟨B,hb⟩ := no
  refine ⟨fun u ↦ if t : P u then A ⟨u,t⟩ else B ⟨u,t⟩,(finalHost_aux_tag hs).branch ?_ ?_⟩
  · exact ha.congr fun i ↦ by simp only [dite_eq_left i.property]
  exact hb.congr fun i ↦ by simp only [dite_eq_right i.property]

end

private theorem finalHost_aux_sizes {m b l : ℕ} (H : Host m)
    (final : NoneBelow (overQ H.C) 3) (S : SignedSumTree H.h b l) (valid : S.Valid H.C)
    (side : ∀ j, let c := conn (dual (binaryCycles H.C)) (S.shore j true)
      (S.size j = 0 → c = 0) ∧ (S.size j = 1 → c = 1) ∧ (S.size j = 3 → c = 2)) :
    b = 1 ∧ l = 0 := by
  have none : IsEmpty (Fin l) := ⟨fun j ↦ finalHost_aux_noEdge final S.toSumTree valid.1 j (side j)⟩
  have one : Unique (Fin b) := ⟨⟨S.tree.root⟩,fun i ↦ (finalHost_aux_root S.toSumTree none i).symm⟩
  constructor
  · simpa only [Fintype.card_fin] using Fintype.card_unique (α := Fin b)
  simpa only [Fintype.card_fin] using Fintype.card_eq_zero (α := Fin l)

section

variable {Ω : Type} {E : Env Ω} {x y z : Ω → Value}

private theorem finalHost_aux_runTree {q : Program} {d e : ℕ} {s : Ω → ℕ}
    {n k : Ω → ℕ} {C : ∀ u, Matrix (Fin (k u)) (Fin (n u)) ℤ}
    (hs : Time E.N s)
    (pre : finalHost_aux_runs E (fun u ↦ start (E.src u)) (fun u ↦ start (x u)))
    (run : ∀ u, StrongRun q d e (s u) (x u)
      (fun out ↦ ∃ S : SignedSumTree (n u) 1 0, S.Valid (C u) ∧ out = S.indexedEncode)) :
    ∃ S : ∀ u, SignedSumTree (n u) 1 0, (∀ u, (S u).Valid (C u)) ∧
      finalHost_aux_runs E (fun u ↦ start (E.src u)) (fun u ↦ (S u).indexedEncode) := by
  choose t out he hc ht hb good using run
  choose S valid eq using good
  have width := (finalHost_aux_out pre).2
  refine ⟨S,valid,finalHost_aux_comp pre ?_⟩
  rw [← show out = _ from funext eq]
  exact ⟨q,t,he,hc,((hs.add (.const 2)).pow d).mono ht,
    (((hs.of_time.add width).add (.const 2)).pow e).mono hb⟩

end

/-- Lemma F.7 (The final host). With no separation of order 0, 1 or 2, compute
in polynomial time a connected simple directed graph, a bijection to its arcs and
the injections Υ and π. Host columns become incidence vectors, traces go to their
specified vertices and triangles become triangles on three distinct vertices. -/
theorem finalHost :
    ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b),
      NoneBelow (overQ K.H.C) 3 →
      BitRun q a e (K.H.h + K.H.d + b.m) K.H.input fun out ↦
        ∃ G : GraphicRealization K.H, out = G.encode := by
  let Ω := Σ b : Block, {K : Configuration b // NoneBelow (overQ K.H.C) 3}
  let K := fun u : Ω ↦ u.2.val
  let H := fun u ↦ (K u).H
  let N := fun u ↦ (H u).h + (H u).d + u.1.m
  let x := fun u ↦ Value.pair (.idx (H u).h) (.integerMatrix (H u).C)
  have final (u) : NoneBelow (overQ (H u).C) 3 := u.2.property
  have hm : Time N (fun u ↦ u.1.m) := Small.base.mono fun u ↦ by unfold N; omega
  have hd : Time N (fun u ↦ (H u).d) := Small.base.mono fun u ↦ by unfold N; omega
  have hh : Time N (fun u ↦ (H u).h) := Small.base.mono fun u ↦ by unfold N; omega
  let E : Env Ω := ⟨fun _ ↦ silent,N,fun u ↦ (H u).input,
    fun u B ↦ (start (H u).input).width ≤ B,coordinatesAtASeparation_aux_words hm hd hh,
    Small.budget fun _ _ h ↦ le_trans (le_max_right _ _) h⟩
  have arg : SP E (fun u ↦ (H u).input) := Run.arg E
  have seed : SP E (fun _ ↦ .pair (.idx 1) (.rat 1)) := (Run.one E).both (Run.oneQ E)
  have pre : SP E (fun u ↦ start (x u)) := seed.both (arg.fst.both arg.snd.fst)
  obtain ⟨q,d,e,build⟩ := signedSumTrees
  have run (u : Ω) : StrongRun q d e ((H u).h + (H u).d) (x u)
      (fun out ↦ ∃ S : SignedSumTree (H u).h 1 0, S.Valid (H u).C ∧ out = S.indexedEncode) := by
    obtain ⟨j,hj⟩ := finalHost_aux_second u.1.many
    have pos : 1 ≤ (H u).h := Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (Nat.zero_le _) ((H u).anchor _ _ hj).isLt)
    obtain ⟨t,out,hq,hc,ht,hb,b,l,S,valid,eq⟩ := build (H u).C pos (H u).tu
    have side (j : Fin l) :=
      (sidesOfSumTree S.toSumTree (binaryCycles (H u).C) valid.2.1 valid.1.1 j).2.2.2
    obtain ⟨rfl,rfl⟩ := finalHost_aux_sizes (H u) (final u) S valid side
    exact ⟨t,out,hq,hc,ht,hb,S,valid,eq⟩
  obtain ⟨S,valid,hs⟩ := finalHost_aux_runTree (E := E) (C := fun u ↦ (H u).C) (x := x)
    (hh.add hd) (finalHost_aux_seed (fun _ ↦ rfl) pre) run
  obtain ⟨wt,bt⟩ := finalHost_aux_out hs
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,fun u ↦ .pair (H u).input (S u).indexedEncode,E.pre,
    (E.words.add wt).add (.const 1),E.width.max bt⟩
  obtain ⟨G,hg⟩ := finalHost_aux_post (E := D) (K := K) (S := S) final valid
    (Run.arg D).fst (Run.arg D).snd
  have input : finalHost_aux_runs E (fun u ↦ start (E.src u)) (fun u ↦ start (D.src u)) :=
    finalHost_aux_both (finalHost_aux_seed (fun _ ↦ rfl) seed)
      (finalHost_aux_both (finalHost_aux_seed (fun _ ↦ rfl) arg) hs)
  have post : finalHost_aux_runs E (fun u ↦ start (D.src u)) (fun u ↦ (G u).encode) :=
    finalHost_aux_seed (E := D) (fun _ ↦ rfl) hg
  obtain ⟨p,t,he,hc,⟨a,ht⟩,f,hb⟩ := finalHost_aux_comp input post
  refine ⟨p,a,f,?_⟩
  intro b A h
  let u : Ω := ⟨b,A,h⟩
  exact ⟨t u,_,he u,hc u,ht u (start A.H.input).width trivial,hb u _ le_rfl,G u,rfl⟩

end GroupOptimization.DeltaModularIP
end
