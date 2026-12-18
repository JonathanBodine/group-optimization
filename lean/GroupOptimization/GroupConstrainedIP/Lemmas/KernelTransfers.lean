import GroupOptimization.GroupConstrainedIP.Lemmas.TraceInterpolation

/-!
# Unit steps in a totally unimodular kernel

Move a rational point to the boundary of its box until the remaining coordinates
are uniquely determined. Total unimodularity makes that point integral.
-/

noncomputable section

namespace GroupOptimization.Ports.Kernel
open Polyhedra Matrix Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℤ}

private abbrev ι := Int.castRingHom ℚ

private theorem integral (hA : TotallyUnimodular A)
    (b : I → ℤ) (x : J → ℚ) (hx : A.map ι *ᵥ x = ι ∘ b)
    (hk : ∀ v, A.map ι *ᵥ v = 0 → v = 0) :
    ∃ u : J → ℤ, ι ∘ u = x := by
  let H := A.map ι
  have hker : LinearMap.ker H.mulVecLin = ⊥ :=
    eq_bot_iff.mpr fun v hv ↦ hk v hv
  obtain ⟨T, hT, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ H.row) (Set.empty_subset Set.univ)
  have he := le_antisymm (Submodule.span_mono (R := ℚ) (Set.image_mono hT))
    (Submodule.span_le.mpr hspan)
  rw [Set.image_univ] at he
  have hc : Fintype.card T = Fintype.card J := by
    have e := linearIndependent_iff_card_eq_finrank_span.mp hli
    have hr : Set.range (T.domRestrict H.row) = H.row '' T := by
      ext a
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, eq⟩ ↦ ⟨⟨i, hi⟩, eq⟩⟩
    change _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (T.domRestrict H.row))) at e
    rw [hr, he, ← H.rank_eq_finrank_span_row] at e
    have hd := H.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hd
    exact e.trans hd
  let e := Fintype.equivOfCardEq hc.symm
  let r : J → I := (↑) ∘ e
  let B := A.submatrix r id
  have hi : LinearIndependent ℚ (B.map ι).row := hli.comp e e.injective
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  have hn : B.det ≠ 0 := by
    intro h
    apply hd
    exact (ι.map_det B).symm.trans (by rw [h, map_zero])
  have hu : IsUnit B.det := by
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp hA J r id
    change (s : ℤ) = B.det at hs
    rw [← hs] at hn ⊢
    cases s <;> revert hn <;> decide
  refine ⟨B⁻¹ *ᵥ (b ∘ r), (B.map ι).mulVec_injective_of_det_ne_zero hd ?_⟩
  ext i
  change (B.map ι *ᵥ (ι ∘ (B⁻¹ *ᵥ (b ∘ r)))) i = (A.map ι *ᵥ x) (r i)
  rw [← ι.map_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, hx]
  rfl

private def free (l u : J → ℤ) (x : J → ℚ) :=
  univ.filter fun j ↦ (l j : ℚ) < x j ∧ x j < (u j : ℚ)

theorem box_cost (hA : TotallyUnimodular A) (l u : J → ℤ)
    (b₀ : I → ℤ) (c x : J → ℚ) (hx : A.map ι *ᵥ x = ι ∘ b₀)
    (hb : ∀ j, (l j : ℚ) ≤ x j ∧ x j ≤ (u j : ℚ)) :
    ∃ y : J → ℤ, A *ᵥ y = b₀ ∧ c ⬝ᵥ (ι ∘ y) ≤ c ⬝ᵥ x ∧ ∀ j, l j ≤ y j ∧ y j ≤ u j := by
  let S := free l u x
  let R := {j // j ∉ S}
  let r : I ⊕ R → I ⊕ J := Sum.map id Subtype.val
  let B := (A.fromRows 1).submatrix r id
  have hB : TotallyUnimodular B :=
    ((fromRows_one_isTotallyUnimodular_iff A).mpr hA).submatrix r id
  have eq (y : J → ℚ) (j : R) : (B.map ι *ᵥ y) (.inr j) = y j.val := by
    change (Matrix.map (1 : Matrix J J ℤ) ι *ᵥ y) j.val = _
    change (ι.mapMatrix (1 : Matrix J J ℤ) *ᵥ y) j.val = _
    rw [map_one, one_mulVec]
  by_cases hk : ∀ v, B.map ι *ᵥ v = 0 → v = 0
  · let b : I ⊕ R → ℤ := Sum.elim b₀ fun j ↦ if x j.val = l j.val then l j.val else u j.val
    have he : B.map ι *ᵥ x = ι ∘ b := by
      ext (i | j)
      · change (A.map ι *ᵥ x) i = ι (b₀ i)
        exact congrFun hx i
      · rw [eq]
        have hn := j.property
        simp only [S, free, mem_filter, mem_univ, true_and] at hn
        simp only [Function.comp_apply, b, Sum.elim_inr, ι, Int.coe_castRingHom]
        split_ifs with h
        · exact h
        · have := hb j.val
          exact le_antisymm this.2 (le_of_not_gt fun hu ↦ hn ⟨lt_of_le_of_ne this.1 (Ne.symm h),hu⟩)
    obtain ⟨y,rfl⟩ := integral hB b x he hk
    refine ⟨y, ?_, le_rfl, fun j ↦ ?_⟩
    · have heq : ι ∘ (A *ᵥ y) = ι ∘ b₀ := funext fun i ↦ (ι.map_mulVec A y i).trans (congrFun hx i)
      ext i
      exact_mod_cast (show ((A *ᵥ y) i : ℚ) = b₀ i from congrFun heq i)
    · exact_mod_cast (show (l j : ℚ) ≤ y j ∧ (y j : ℚ) ≤ u j from hb j)
  push Not at hk
  obtain ⟨v,hv,hv0,hd⟩ : ∃ v, B.map ι *ᵥ v = 0 ∧ v ≠ 0 ∧ c ⬝ᵥ v ≤ 0 := by
    obtain ⟨v,hv,hn⟩ := hk
    rcases le_total (c ⬝ᵥ v) 0 with h | h
    · exact ⟨v,hv,hn,h⟩
    exact ⟨-v, by rw [mulVec_neg,hv,neg_zero], neg_ne_zero.mpr hn,
      by rw [dotProduct_neg]; exact neg_nonpos.mpr h⟩
  have hAv : A.map ι *ᵥ v = 0 := funext fun i ↦ congrFun hv (.inl i)
  have hs (j) (hj : v j ≠ 0) : j ∈ S := by
    by_contra hn
    exact hj ((eq v ⟨j,hn⟩).symm.trans (congrFun hv _))
  let D := univ.filter fun j ↦ v j ≠ 0
  let dist (j) := if 0 < v j then ((u j : ℚ) - x j) / v j else ((l j : ℚ) - x j) / v j
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  obtain ⟨k,hk',hm⟩ := D.exists_min_image dist ⟨i,mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hvk := (mem_filter.mp hk').2
  have hb' := (mem_filter.mp (hs k hvk)).2
  have ht : 0 ≤ dist k := by
    unfold dist
    split_ifs with hp
    · exact div_nonneg (sub_nonneg.mpr hb'.2.le) hp.le
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr hb'.1.le) (le_of_not_gt hp)
  let y := x + dist k • v
  have hy (j) : y j = x j + dist k * v j := rfl
  have hAy : A.map ι *ᵥ y = ι ∘ b₀ := by
    unfold y; rw [mulVec_add, mulVec_smul, hAv, hx, smul_zero, add_zero]
  have hby (j) : (l j : ℚ) ≤ y j ∧ y j ≤ (u j : ℚ) := by
    rw [hy]
    obtain ⟨hl,hu⟩ := hb j
    by_cases hj : v j = 0
    · simp [hj, hl, hu]
    have he := hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    change dist k ≤ if 0 < v j then _ else _ at he
    split_ifs at he with hp
    · exact ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg ht hp.le)), by linarith [(le_div_iff₀ hp).mp he]⟩
    · have hn : v j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hj
      exact ⟨by linarith [(le_div_iff_of_neg hn).mp he], (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hn.le)).trans hu⟩
  have hlt : (free l u y).card < (free l u x).card := by
    apply card_lt_card
    refine ssubset_iff_of_subset ?_ |>.mpr ⟨k, hs k hvk, ?_⟩
    · intro j hj
      by_cases h : v j = 0
      · simpa only [free, mem_filter, hy, h, mul_zero, add_zero] using hj
      exact hs j h
    · simp only [free, mem_filter, mem_univ, true_and, hy, dist]
      split <;> rw [div_mul_cancel₀ _ hvk] <;> intro h <;> linarith
  obtain ⟨z,hz,hc,hu⟩ := box_cost hA l u b₀ c y hAy hby
  refine ⟨z,hz,hc.trans ?_,hu⟩
  rw [show y = x + dist k • v from rfl,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hd)
termination_by (free l u x).card
decreasing_by exact hlt

private theorem box (hA : TotallyUnimodular A) (l u : J → ℤ)
    (x : J → ℚ) (hx : A.map ι *ᵥ x = 0)
    (hb : ∀ j, (l j : ℚ) ≤ x j ∧ x j ≤ (u j : ℚ)) :
    ∃ y : J → ℤ, A *ᵥ y = 0 ∧ ∀ j, l j ≤ y j ∧ y j ≤ u j := by
  obtain ⟨y,hy,_,hb⟩ := box_cost hA l u 0 0 x (by simpa using hx) hb
  exact ⟨y,hy,hb⟩

theorem unit_step (hA : TotallyUnimodular A) {z : J → ℤ}
    (hn : z ≠ 0) (hk : A *ᵥ z = 0) :
    ∃ y : J → ℤ, y ≠ 0 ∧ A *ᵥ y = 0 ∧ (∀ j, |y j| ≤ 1) ∧ Within y z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨k, _, hm⟩ := univ.exists_max_image (fun j ↦ |z j|) ⟨i, mem_univ _⟩
  have hd : 0 < |z k| := lt_of_lt_of_le (abs_pos.mpr hi) (hm i (mem_univ i))
  let d : ℚ := (|z k| : ℤ)
  have hd' : 0 < d := by dsimp [d]; exact_mod_cast hd
  let x := d⁻¹ • (ι ∘ z)
  have hx (j) : x j = (z j : ℚ) / d := by simp [x, ι, div_eq_inv_mul]
  have hAx : A.map ι *ᵥ x = 0 := by
    unfold x
    rw [mulVec_smul]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hk, Pi.zero_apply, map_zero, mul_zero]
  obtain ⟨y,hy,hu⟩ := box hA (fun j ↦ ⌊x j⌋) (fun j ↦ ⌈x j⌉) x hAx
    (fun j ↦ ⟨Int.floor_le _,Int.le_ceil _⟩)
  have ht (j) : |y j| ≤ 1 := by
    have hb : |(z j : ℚ)| ≤ d := by dsimp [d]; exact_mod_cast hm j (mem_univ j)
    obtain ⟨hl, hh⟩ := abs_le.mp hb
    have hl' : (-1 : ℤ) ≤ ⌊x j⌋ := Int.le_floor.mpr (by rw [hx, le_div_iff₀ hd']; norm_num; linarith)
    have hh' : ⌈x j⌉ ≤ (1 : ℤ) := Int.ceil_le.mpr (by rw [hx, div_le_iff₀ hd']; norm_num; linarith)
    exact abs_le.mpr ⟨hl'.trans (hu j).1, (hu j).2.trans hh'⟩
  refine ⟨y, ?_, hy, ht, ?_⟩
  · intro he
    have hk' := hu k
    rw [he, Pi.zero_apply, hx] at hk'
    rcases le_total 0 (z k) with hp | hp
    · have hdv : d = (z k : ℚ) := congrArg Int.cast (abs_of_nonneg hp)
      rw [← hdv, div_self hd'.ne'] at hk'
      norm_num at hk'
    · have hdv : (z k : ℚ) = -d := by dsimp [d]; rw [abs_of_nonpos hp, Int.cast_neg, neg_neg]
      rw [hdv, neg_div, div_self hd'.ne'] at hk'
      norm_num at hk'
  · intro j
    have h₁ (hj : z j ≤ 0) : y j ≤ 0 := by
      apply (hu j).2.trans (Int.ceil_nonpos.mpr ?_)
      rw [hx]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) hd'.le
    have h₂ (hj : 0 ≤ z j) : 0 ≤ y j := by
      apply le_trans (Int.floor_nonneg.mpr ?_) (hu j).1
      rw [hx]
      exact div_nonneg (by exact_mod_cast hj) hd'.le
    have := abs_le.mp (ht j)
    omega

end GroupOptimization.Ports.Kernel
