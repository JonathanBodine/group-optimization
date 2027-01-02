import GroupOptimization.DeltaModularIP.SignedSumTrees.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

/-! ## Numbered statements -/

section Reference

open Set
open SignedSums (CutBlocks partitionEquiv oldTable PathMinor right_colored_path rank_fromRows_units)
open private rank_with_units rank_above_zero splitKernel tu_entry_unit
  coords_for_minor pivoted pivot_certificate from GroupOptimization.TU.SignedFactorization

variable {n k p q : ℕ} {M : Matroid (Fin n)} {A : Matrix (Fin k) (Fin n) ℤ}
  {B : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ}

/-- Restricting equal row spaces to a set of labels gives the same column rank. -/
private theorem referencePairSign_aux_rank (hm : ColumnMatroid A M)
    (hr : row B = row A) (Z : Set (Fin n)) [Fintype Z] :
    BinaryMatroids.rank M Z =
      ((overQ B).submatrix id (Subtype.val : Z → Fin n)).rank := by
  let L := LinearMap.funLeft ℚ ℚ (Subtype.val : Z → Fin n)
  have h := congrArg (Submodule.map L) hr
  unfold row at h
  rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at h
  rw [BinaryMatroids.rank_columns hm.2 (hm.1 ▸ subset_univ _), image_eq_range]
  change Module.finrank ℚ (Submodule.span ℚ
    (range ((overQ A).submatrix id (Subtype.val : Z → Fin n)).col)) = _
  rw [← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  exact congrArg (fun U : Submodule ℚ (Z → ℚ) ↦ Module.finrank ℚ U) h.symm

set_option maxHeartbeats 900000 in
/-- Package the given standard form with the inherited ranks on its two shores. -/
private def referencePairSign_aux_blocks (X : Finset (Fin n)) (hm : ColumnMatroid A M)
    (hr : row B = row A) (ht : TU B) (J : (Fin p ⊕ Fin q) ↪ Fin n)
    (hj : B.submatrix id J = 1)
    (hx : ∀ i, J (.inl i) ∈ X) (hy : ∀ i, J (.inr i) ∉ X)
    (hz : ∀ i, ∀ j ∈ X, B (.inr i) j = 0) :
    CutBlocks (B.submatrix finSumFinEquiv.symm id) M X := by
  let D := B.submatrix Sum.inl (Subtype.val : ↥X → Fin n)
  let C := B.submatrix Sum.inl (Subtype.val : ↥(Xᶜ) → Fin n)
  let E := B.submatrix Sum.inr (Subtype.val : ↥(Xᶜ) → Fin n)
  let xb (i) : ↥X := ⟨_,hx i⟩
  let yb (i) : ↥(Xᶜ) := ⟨_,Finset.mem_compl.mpr (hy i)⟩
  have ent (i j) : B i (J j) = if i = j then 1 else 0 := by
    simpa only [submatrix_apply, id_eq, Matrix.one_apply] using congrFun (congrFun hj i) j
  have hd : D.submatrix id xb = 1 := by
    ext i j
    simp [D,xb,ent,Matrix.one_apply]
  have hc : C.submatrix id yb = 0 := by
    ext i j
    simp [C,yb,ent]
  have he : E.submatrix id yb = 1 := by
    ext i j
    simp [E,yb,ent,Matrix.one_apply]
  have htab : B.submatrix id (partitionEquiv X) = fromBlocks D C 0 E := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact hz i _ j.property
    · rfl
  let f := Int.castRingHom ℚ
  have hgr : BinaryMatroids.rank M M.E = p + q := by
    have hrow : (overQ B).rank = (overQ A).rank := by
      rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
      exact congrArg (fun U : RationalSpace (Fin n) ↦ Module.finrank ℚ U) hr
    rw [BinaryMatroids.rank_columns hm.2 Subset.rfl, hm.1, image_univ, ← rank_eq_finrank_span_cols,
      ← hrow]
    have heq : (overQ B).submatrix id J = 1 := by
      change (B.submatrix id J).map f = 1
      rw [hj]
      simp [f]
    have hl := (overQ B).rank_submatrix_le id J
    rw [heq, rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hl
    exact le_antisymm (by simpa using (overQ B).rank_le_card_height) hl
  let W := B.submatrix finSumFinEquiv.symm id
  have hw : W.submatrix finSumFinEquiv (partitionEquiv X) = fromBlocks D C 0 E := by
    rw [← htab]
    ext i j
    simp [W]
  refine ⟨p,q,D,C,E,xb,yb,hd,hc,he,htab ▸ ht.submatrix _ _,hgr,?_,?_,?_,?_⟩
  · intro Z _
    have heq : oldTable X (fromBlocks D C 0 E) = B := by
      rw [← htab]
      ext i j
      simp [oldTable]
    rw [heq]
    exact referencePairSign_aux_rank hm hr Z
  · have hx' := referencePairSign_aux_rank hm hr (X : Set _)
    have hy' := referencePairSign_aux_rank hm hr (↑(Xᶜ : Finset _) : Set _)
    have hxrep : (overQ B).submatrix id (Subtype.val : ↥X → _) =
        (D.map f).fromRows (0 : Matrix (Fin q) ↥X ℚ) := by
      ext (i | i) j
      · rfl
      · change f (B (.inr i) j.val) = 0
        simp [hz i _ j.property]
    have hyrep : (overQ B).submatrix id (Subtype.val : ↥(Xᶜ) → _) =
        (C.map f).fromRows (E.map f) := by ext (i | i) j <;> rfl
    have castUnits {a b : ℕ} {I : Type} (V : Matrix (Fin a) I ℤ) (l : Fin b → I)
        (W : Matrix (Fin a) (Fin b) ℤ) (hs : V.submatrix id l = W) :
        (V.map f).submatrix id l = W.map f := congrArg (Matrix.map · f) hs
    change BinaryMatroids.rank M X = ((overQ B).submatrix id (Subtype.val : ↥X → _)).rank at hx'
    change BinaryMatroids.rank M (↑(Xᶜ : Finset _) : Set _) =
      ((overQ B).submatrix id (Subtype.val : ↥(Xᶜ) → _)).rank at hy'
    rw [hxrep, rank_above_zero, rank_with_units _ xb (by simpa [f] using castUnits D xb 1 hd)] at hx'
    rw [hyrep, rank_fromRows_units _ _ yb (by simpa [f] using castUnits C yb 0 hc)
      (by simpa [f] using castUnits E yb 1 he)] at hy'
    have hcompl : M.E \ (X : Set _) = ↑(Xᶜ : Finset _) := by ext; simp [hm.1]
    unfold BinaryMatroids.connectivity
    rw [hcompl,hx',hy',hgr]
    change (C.map f).rank = p + ((C.map f).rank + q) - (p+q)
    omega
  · exact splitKernel D C E W finSumFinEquiv hw
  · intro z
    let g := Int.castRingHom (ZMod 2)
    apply splitKernel (D.map g) (C.map g) (E.map g) _ finSumFinEquiv
    change ((W.submatrix finSumFinEquiv (partitionEquiv X)).map g) = _
    rw [hw]
    ext (i | i) (j | j) <;> simp [fromBlocks, g]

/-- A lower pivot, retaining the row labels of the standard form. -/
private theorem referencePairSign_aux_pivot (ht : TU B) (i : Fin q) (j : Fin n)
    (hu : IsUnit (B (.inr i) j)) :
    ∃ B', TU B' ∧ LowerPivot B B' ∧
      ∀ u v, B' u v = if u = .inr i then B (.inr i) j * B (.inr i) v
        else B u v - B u j * B (.inr i) j * B (.inr i) v := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let W := B.submatrix e.symm id
  have hw (u v) : W (e u) v = B u v := by simp [W]
  obtain ⟨_,_,_,hp⟩ := pivot_certificate W (e (.inr i)) j (ht.submatrix e.symm id)
    (by rw [hw]; exact hu.ne_zero)
  have he (u v) : (pivoted W (e (.inr i)) j).submatrix e id u v =
      if u = .inr i then B (.inr i) j * B (.inr i) v
      else B u v - B u j * B (.inr i) j * B (.inr i) v := by
    simp [pivoted, hw]
  exact ⟨_,hp.submatrix e id,⟨i,j,hu,he⟩,he⟩

set_option maxHeartbeats 1200000 in
/-- Carry the first colour down a chordless path. Later rows are untouched,
and all path columns strictly beyond the current one still have their old values. -/
private theorem referencePairSign_aux_walk {I : Type} {E : Matrix (Fin q) I ℤ}
    (ht : TU B) {X : Set (Fin n)} (hz : ∀ i, ∀ j ∈ X, B (.inr i) j = 0)
    (c : I → Fin n) (hE : ∀ i j, B (.inr i) (c j) = E i j)
    (P : PathMinor E) (u : Fin p → ℤ) (a : ℤˣ)
    (h0 : ∀ i, B (.inl i) (c (P.col 0)) = a.val * u i)
    (hmid : ∀ j, j ≠ 0 → j ≠ Fin.last _ → ∀ i, B (.inl i) (c (P.col j)) = 0)
    (t : Fin (P.length + 1)) :
    ∃ (W : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ) (b : ℤˣ), TU W ∧
      Relation.ReflTransGen LowerPivot B W ∧ (∀ i, ∀ j ∈ X, W i j = B i j) ∧
      (∀ r : Fin P.length, t.val ≤ r.val → ∀ j, W (.inr (P.row r)) j = B (.inr (P.row r)) j) ∧
      (∀ j, t < j → ∀ i, W i (c (P.col j)) = B i (c (P.col j))) ∧
      ∀ i, W (.inl i) (c (P.col t)) = b.val * u i +
        if t = Fin.last _ then B (.inl i) (c (P.col t)) else 0 := by
  induction t using Fin.induction with
  | zero =>
    have hn : (0 : Fin (P.length + 1)) ≠ Fin.last _ := ne_of_apply_ne Fin.val (Nat.ne_of_lt P.positive)
    exact ⟨B,a,ht,.refl,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,
      fun i ↦ by rw [ite_eq_right hn,add_zero,h0]⟩
  | succ t ih =>
    obtain ⟨W,b,hw,hs,hx,hr,hl,hcol⟩ := ih
    let k := P.row t
    let j := c (P.col t.castSucc)
    have rowk (l) : W (.inr k) l = B (.inr k) l := hr t le_rfl l
    have hj : IsUnit (W (.inr k) j) := by
      rw [rowk,show j = c (P.col t.castSucc) from rfl,hE]
      exact P.leftUnit t
    have hn : IsUnit (W (.inr k) (c (P.col t.succ))) := by
      rw [rowk,hE]; exact P.rightUnit t
    obtain ⟨W',ht',hp,he⟩ := referencePairSign_aux_pivot hw k j hj
    have hne : t.castSucc ≠ Fin.last (P.length) := ne_of_apply_ne Fin.val (Nat.ne_of_lt t.isLt)
    refine ⟨W', -b * hj.unit * hn.unit, ht',hs.tail hp,?_,?_,?_,?_⟩
    · intro i l h
      have hki : W (.inr k) l = 0 := (rowk l).trans (hz k l h)
      rw [he,hki]
      split
      · rename_i hi; rw [hi,hz k l h,mul_zero]
      · rw [mul_zero,sub_zero,hx i l h]
    · intro r h l
      change t.val + 1 ≤ r.val at h
      have htr : t.castSucc.val ≤ r.val := Nat.le_of_succ_le h
      have hzero : W (.inr (P.row r)) j = 0 := by
        rw [hr r htr,show j = c (P.col t.castSucc) from rfl,hE]
        exact P.off r _ (ne_of_apply_ne Fin.val (Nat.ne_of_lt h))
          (ne_of_apply_ne Fin.val (Nat.ne_of_lt (Nat.lt_succ_of_le htr)))
      have hdiff : Sum.inr (P.row r) ≠ (Sum.inr k : Fin p ⊕ Fin q) := by
        intro h
        rw [h] at hzero
        exact hj.ne_zero hzero
      rw [he,ite_eq_right hdiff,hzero,zero_mul,zero_mul,sub_zero,hr r htr]
    · intro l h i
      have hzero : W (.inr k) (c (P.col l)) = 0 := by
        rw [rowk,hE]; exact P.off t _ (ne_of_gt (lt_trans Fin.castSucc_lt_succ h)) (ne_of_gt h)
      have old := hl l (lt_trans Fin.castSucc_lt_succ h)
      rw [he,hzero]
      split
      · rename_i heq; rw [heq,← old,hzero,mul_zero]
      · rw [mul_zero,sub_zero,old]
    · intro i
      have hwj : W (.inl i) j = b.val * u i := by
        rw [show j = c (P.col t.castSucc) from rfl,hcol,ite_eq_right hne,add_zero]
      rw [he,ite_eq_right (by simp),hwj,hl _ Fin.castSucc_lt_succ]
      simp only [Units.val_mul,Units.val_neg,IsUnit.unit_spec]
      split
      · ring
      · rename_i h
        rw [hmid _ (Fin.succ_ne_zero _) h]
        ring

private theorem referencePairSign_aux_coords {I : Type} [Fintype I] (C : Matrix (Fin p) I ℤ)
    (ht : TU C) (hr : (overQ C).rank = 2)
    (u v : Fin p → ℤ) (c d : I) (hc : ∀ i, C i c = u i) (hd : ∀ i, C i d = v i)
    (hind : LinearIndependent ℚ ![fun i ↦ (u i : ℚ), fun i ↦ (v i : ℚ)]) :
    ∃ V : Matrix (Fin 2) I ℤ, TU V ∧ ∀ i j, C i j = u i * V 0 j + v i * V 1 j := by
  let f := Int.castRingHom ℚ
  let sel := ![c,d]
  let U := C.submatrix id sel
  have he : (U.map f).col = ![fun i ↦ (u i : ℚ), fun i ↦ (v i : ℚ)] := by
    funext j i
    fin_cases j <;> simp [U,f,sel,hc,hd]
  obtain ⟨rows,hn⟩ := (BinaryMatroids.independent_iff_square (U.map f)).mp (he.symm ▸ hind)
  let H := C.submatrix rows sel
  change (f.mapMatrix H).det ≠ 0 at hn
  rw [← RingHom.map_det] at hn
  have hu : IsUnit H.det := by
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype C).mp ht (Fin 2) rows sel
    change (s : ℤ) = H.det at hs
    rw [← hs] at hn ⊢
    cases s <;> simp at hn ⊢
  let V := H⁻¹ * C.submatrix rows id
  obtain ⟨hprod,hV,_⟩ := coords_for_minor C ht hr rows sel hu
  refine ⟨V,hV,fun i j ↦ ?_⟩
  change C = U * V at hprod
  have h := congrFun (congrFun hprod i) j
  simpa [Matrix.mul_apply,Fin.sum_univ_two,U,sel,hc,hd] using h

set_option maxHeartbeats 1000000 in
private theorem referencePairSign_aux_expose {X : Finset (Fin n)}
    {𝒟 : Set (Set (Fin n))} (K : CutBlocks A M X)
    (hg : M.E = univ) (hd : Separators M 𝒟) (hcut : RankTwoCut M 𝒟 X)
    (W : Matrix (Fin K.topSize ⊕ Fin K.bottomSize) (Fin n) ℤ)
    (hw : TU W) (hz : ∀ i, ∀ j ∈ X, W (.inr i) j = 0)
    (hC : ∀ i (j : ↥(Xᶜ)), W (.inl i) j.val = K.C i j)
    (hE : ∀ i (j : ↥(Xᶜ)), W (.inr i) j.val = K.E i j)
    (u v : Fin K.topSize → ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (ht : TU V)
    (hv : ∀ i j, K.C i j = u i * V 0 j + v i * V 1 j) :
    ∃ (η : ℤˣ) (W' : Matrix (Fin K.topSize ⊕ Fin K.bottomSize) (Fin n) ℤ), TU W' ∧
      Relation.ReflTransGen LowerPivot W W' ∧ (∀ i, ∀ j ∈ X, W' (.inl i) j = W (.inl i) j) ∧
      ∃ (j : Fin n) (ε : ℤˣ), ∀ i, W' (.inl i) j = ε.val * (u i + η.val * v i) := by
  have combine (a b : ℤˣ) (i) :
      a.val * u i + b.val * v i = a.val * (u i + (a⁻¹ * b).val * v i) := by
    rw [mul_add,Units.val_mul,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]
  by_cases hm : ∃ j, V 0 j ≠ 0 ∧ V 1 j ≠ 0
  · obtain ⟨j,h0,h1⟩ := hm
    let a := (tu_entry_unit ht h0).unit
    let b := (tu_entry_unit ht h1).unit
    refine ⟨a⁻¹*b,W,hw,.refl,fun _ _ _ ↦ rfl,j.val,a,fun i ↦ ?_⟩
    rw [hC,hv,← combine]
    exact congrArg₂ (· + ·) (mul_comm ..) (mul_comm ..)
  let red := {j | V 0 j ≠ 0}
  let blue := {j | V 1 j ≠ 0}
  have dis : Disjoint red blue := disjoint_left.mpr fun j ha hb ↦ hm ⟨j,ha,hb⟩
  have l (j) (hj : j ∉ blue) (i) : K.C i j = u i * V 0 j := by
    rw [hv,not_not.mp hj,mul_zero,add_zero]
  have r' (j) (hj : j ∉ red) (i) : K.C i j = v i * V 1 j := by
    rw [hv,not_not.mp hj,mul_zero,zero_add]
  obtain ⟨P,hfirst,hlast,hmid⟩ := right_colored_path K hg hd
    (referencePairSign_aux_cut hd hcut) red blue dis u v (V 0) (V 1) l r'
  let a := (tu_entry_unit ht (show V 0 (P.col 0) ≠ 0 from hfirst)).unit
  let b := (tu_entry_unit ht (show V 1 (P.col (Fin.last _)) ≠ 0 from hlast)).unit
  obtain ⟨W',d,ht',hp,hx,_,_,hcol⟩ := referencePairSign_aux_walk hw (X := ↑X) hz
    Subtype.val hE P u a (fun i ↦ by
      rw [hC,l _ (disjoint_left.mp dis hfirst)]
      exact mul_comm ..) (fun j h₁ h₂ i ↦ by
      obtain ⟨h₀,h₁'⟩ := hmid j h₁ h₂
      rw [hC,l _ h₁',not_not.mp h₀,mul_zero]) (Fin.last _)
  refine ⟨d⁻¹*b,W',ht',hp,fun i ↦ hx (.inl i),(P.col (Fin.last _)).val,d,fun i ↦ ?_⟩
  rw [hcol,ite_eq_left rfl,hC,r' _ (disjoint_right.mp dis hlast),← combine]
  exact congrArg (_ + ·) (mul_comm ..)

end Reference

set_option maxHeartbeats 1100000 in
/-- Claim B.P (the reference pair, proof of Lemma B.17). Assume the rank-two case,
its TU standard form B with the row space of A, and two independent columns u₁,u₂
of C. Lower-row pivots preserving [I Q₁] expose ±(u₁ + ηu₂) for some sign η. -/
theorem referencePairSign {k n p q : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (M : Matroid (Fin n)) (𝒟 : Set (Set (Fin n))) (X : Set (Fin n))
    (B : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ) (u₁ u₂ : Fin p → ℤ)
    (hA : FullTU A) (hM : ColumnMatroid A M) (h𝒟 : Separators M 𝒟)
    (hcut : RankTwoCut M 𝒟 X) (hB : TU B) (hrow : row B = row A) (hform : StandardForm B X)
    (h₁ : ∃ j ∈ Xᶜ, ∀ i, B (.inl i) j = u₁ i)
    (h₂ : ∃ j ∈ Xᶜ, ∀ i, B (.inl i) j = u₂ i)
    (hind : LinearIndependent ℚ ![fun i ↦ (u₁ i : ℚ), fun i ↦ (u₂ i : ℚ)]) :
    ∃ (η : ℤˣ) (B' : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ), TU B' ∧
      Relation.ReflTransGen LowerPivot B B' ∧ (∀ i, ∀ j ∈ X, B' (.inl i) j = B (.inl i) j) ∧
      ∃ (j : Fin n) (ε : ℤˣ), ∀ i, B' (.inl i) j = ε.val * (u₁ i + η.val * u₂ i) := by
  clear hA
  obtain ⟨⟨J,hJ,hx,hy⟩,hz⟩ := hform
  obtain ⟨j,hj,hu⟩ := h₁
  obtain ⟨l,hl,hv⟩ := h₂
  let Y := X.toFinset
  let K := referencePairSign_aux_blocks Y hM hrow hB J hJ
    (fun i ↦ Set.mem_toFinset.mpr (hx i)) (fun i h ↦ hy i (Set.mem_toFinset.mp h))
    (fun i j h ↦ hz i j (Set.mem_toFinset.mp h))
  have hY : (Y : Set (Fin n)) = X := Set.coe_toFinset _
  have hcut' : RankTwoCut M 𝒟 Y := hY.symm ▸ hcut
  have ht : TU K.C := K.tu.submatrix Sum.inl Sum.inr
  have hr : (overQ K.C).rank = 2 := K.cutRank.trans hcut'.2.2.2.2.1
  let c : ↥(Yᶜ) := ⟨j, Finset.mem_compl.mpr fun h ↦ hj (Set.mem_toFinset.mp h)⟩
  let d : ↥(Yᶜ) := ⟨l, Finset.mem_compl.mpr fun h ↦ hl (Set.mem_toFinset.mp h)⟩
  obtain ⟨V,htV,hV⟩ := referencePairSign_aux_coords K.C ht hr u₁ u₂ c d hu hv hind
  obtain ⟨η,W,htW,hp,hX,hend⟩ := referencePairSign_aux_expose K hM.1 h𝒟 hcut' B hB
    (fun i j h ↦ hz i j (Set.mem_toFinset.mp h)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u₁ u₂ V htV hV
  exact ⟨η,W,htW,hp,fun i j h ↦ hX i j (Set.mem_toFinset.mpr h),hend⟩

end GroupOptimization.DeltaModularIP
end
