import GroupOptimization.GroupConstrainedIP.Lemmas.FewMinorValues

/-! # Row bases, bounded Bézout exchange and an integral right inverse -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix Polyhedra Certificates MinorBounds
open scoped Classical

section

variable {p n r : ℕ} {A : Mat ℤ p n} {H : Mat ℤ r n}

/-- Retaining a row basis preserves the homogeneous equations. -/
theorem MinorExchange.rows (I : Fin r → Fin p) (hr : (overQ A).rank = r)
    (hi : LinearIndependent ℚ (overQ A ∘ I)) :
    (overQ (A.submatrix I id)).rank = r ∧
      ∀ x, A *ᵥ x = 0 ↔ A.submatrix I id *ᵥ x = 0 := by
  let B := overQ (A.submatrix I id)
  have hb : B.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card
      (show LinearIndependent ℚ B.row from hi), Fintype.card_fin]
  have hker : LinearMap.ker (overQ A).mulVecLin = LinearMap.ker B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      exact show B *ᵥ x = 0 from funext fun i ↦
        congrFun (show overQ A *ᵥ x = 0 from hx) (I i)
    have h := (overQ A).mulVecLin.finrank_range_add_finrank_ker
    have k := B.mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at hr hb
    omega
  refine ⟨hb, fun x ↦ ⟨fun h ↦ funext fun i ↦ congrFun h (I i), fun h ↦ ?_⟩⟩
  have h' : intVec ℚ x ∈ LinearMap.ker B.mulVecLin := by
    change overQ (A.submatrix I id) *ᵥ intVec ℚ x = 0
    rw [overQ, ← cast_mulVec, h]
    ext; simp [intVec]
  rw [← hker] at h'
  change overQ A *ᵥ intVec ℚ x = 0 at h'
  rw [overQ, ← cast_mulVec] at h'
  exact funext fun i ↦ Int.cast_eq_zero.mp (congrFun h' i)

def MinorExchange.alt (H : Mat ℤ r n) (J : Fin r → Fin n) (i : Fin r) (j : Fin n) :=
  let y := (H.submatrix id (Function.update J i j)).det
  y ≠ 0 ∧ |y| ≠ |(H.submatrix id J).det|

theorem MinorExchange.swap (J : Fin r → Fin n) (i : Fin r) (j : Fin n) :
    (H.submatrix id (Function.update J i j)).det =
      ((H.submatrix id J).adjugate *ᵥ H.col j) i := by
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  congr 1
  ext a b
  by_cases h : b = i <;> simp [h]

/-- The one-column exchanges are the entries of the normalized matrix, scaled by
the basis determinant. When all nonzero magnitudes agree, the entries are signs.
A minor of magnitude two would give two allowed magnitudes in ratio two. -/
theorem MinorExchange.normalize {a : ℤ} (ha : PermittedParameter a)
    (hH : ∀ K, InMinorSet a (H.submatrix id K).det) (J : Fin r → Fin n)
    (hB : (H.submatrix id J).det ≠ 0) (hn : ¬∃ i j, MinorExchange.alt H J i j) :
    ∃ Y : Mat ℤ r n, H.submatrix id J * Y = H ∧ TotallyUnimodular Y := by
  let B := H.submatrix id J
  have h (i : Fin r) (j : Fin n) : ∃ t : ℤ, |t| ≤ 1 ∧
      B.det * t = (B.adjugate *ᵥ H.col j) i := by
    change ∃ t : ℤ, |t| ≤ 1 ∧ B.det * t = ((H.submatrix id J).adjugate *ᵥ H.col j) i
    rw [← MinorExchange.swap]
    by_cases hz : (H.submatrix id (Function.update J i j)).det = 0
    · exact ⟨0, by norm_num, by rw [hz, mul_zero]⟩
    have he : |(H.submatrix id (Function.update J i j)).det| = |B.det| :=
      by_contra fun e ↦ hn ⟨i,j,hz,e⟩
    rcases abs_eq_abs.mp he with h|h
    · exact ⟨1, by norm_num, by rw [mul_one,h]⟩
    exact ⟨-1, by norm_num, by rw [h,mul_neg_one]⟩
  choose y hy he using h
  let Y : Mat ℤ r n := Matrix.of y
  have hY : B.det • Y = B.adjugate * H := Matrix.ext he
  have eq : B * Y = H := by
    have hm := congrArg (B * ·) hY
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul] at hm
    exact smul_right_injective _ hB hm
  have hj : Y.submatrix id J = 1 := by
    have e := congrArg (fun M : Mat ℤ r n ↦ M.submatrix id J) eq
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id] at e
    have t := congrArg (B.adjugate * ·) (e.trans (Matrix.mul_one B).symm)
    simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at t
    exact smul_right_injective _ hB t
  refine ⟨Y, eq, Affine.tuFromObstruction ?_ hy⟩
  intro k f g bad
  have hf : Function.Injective f := by
    by_contra h
    obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp h
    rw [det_zero_of_row_eq ne (show Y.submatrix f g i = Y.submatrix f g j from funext fun t ↦ by simp [hij])] at bad
    norm_num at bad
  have ht : Yᵀ.submatrix J id = 1 := by rw [← transpose_submatrix, hj, transpose_one]
  obtain ⟨K,hK⟩ := Affine.complete_minor ht g f hf
  rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose] at hK
  have e : (H.submatrix id K).det = B.det * (Y.submatrix f g).det := by
    conv_lhs => rw [← eq, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
      det_mul, hK]
  have h1 := hH J
  have h2 := hH K
  have hnz : (H.submatrix id K).det ≠ 0 :=
    e ▸ mul_ne_zero hB (abs_ne_zero.mp (bad.symm ▸ by decide))
  have hh : |(H.submatrix id K).det| = |(H.submatrix id J).det| * 2 := by
    rw [e,abs_mul,bad]
  simp [PermittedParameter] at ha
  simp only [InMinorSet, ← Int.natCast_natAbs] at h1 h2 hh
  omega

/-- The three nonunit magnitudes admit a bounded signed combination.
At least one coefficient is a unit, so a coordinate minor survives. -/
theorem MinorExchange.bezout {a x y : ℤ} (hx : InMinorSet a x)
    (hy : InMinorSet a y) (h : x ≠ 0) (k : y ≠ 0) (ne : |y| ≠ |x|) :
    ∃ c b : ℤ, |c| ≤ 2 ∧ |b| ≤ 2 ∧ (|c| = 1 ∨ |b| = 1) ∧ c*x+b*y = 1 := by
  have hp : ∃ c b : ℤ, |c| ≤ 2 ∧ |b| ≤ 2 ∧ (|c| = 1 ∨ |b| = 1) ∧ c*|x|+b*|y| = 1 := by
    simp only [InMinorSet, ← Int.natCast_natAbs] at hx hy ne
    have cases' : |x| = 1 ∨ |y| = 1 ∨ |x|-|y| = 1 ∨ |y|-|x| = 1 ∨
        |x|-2*|y| = 1 ∨ 2*|y|-|x| = 1 ∨ |y|-2*|x| = 1 ∨ 2*|x|-|y| = 1 := by
      simp only [← Int.natCast_natAbs]
      omega
    rcases cases' with t|t|t|t|t|t|t|t
    · exact ⟨1,0,by norm_num; omega⟩
    · exact ⟨0,1,by norm_num; omega⟩
    · exact ⟨1,-1,by norm_num; omega⟩
    · exact ⟨-1,1,by norm_num; omega⟩
    · exact ⟨1,-2,by norm_num; omega⟩
    · exact ⟨-1,2,by norm_num; omega⟩
    · exact ⟨-2,1,by norm_num; omega⟩
    · exact ⟨2,-1,by norm_num; omega⟩
  obtain ⟨c,b,hc,hb,hu,he⟩ := hp
  refine ⟨c*x.sign,b*y.sign,?_⟩
  have sign (z : ℤ) (hz : z ≠ 0) : |z.sign| = 1 := by
    simp [← Int.natCast_natAbs, Int.natAbs_sign, hz]
  rw [abs_mul, abs_mul, sign _ h, sign _ k, mul_one, mul_one, mul_assoc, mul_assoc b,
    Int.sign_mul_self, Int.sign_mul_self, Int.natCast_natAbs, Int.natCast_natAbs]
  exact ⟨hc,hb,hu,he⟩

end

section

variable {r n s : ℕ} {H : Mat ℤ r n} {J : Fin r → Fin n}
  {i : Fin r} {j : Fin n} {c b : ℤ}

def MinorExchange.replace (J : Fin r → Fin n) (i : Fin r) (j : Fin n)
    (c b : ℤ) : Mat ℤ n r :=
  (coord J).updateCol i (c • (coord J).col i + b • Pi.single j 1)

def MinorExchange.keep (J : Fin r → Fin n) (i : Fin r) (j : Fin n)
    (c : ℤ) := if |c| = 1 then J else Function.update J i j

theorem MinorExchange.exchange (hx : (H.submatrix id J).det ≠ 0)
    (hy : MinorExchange.alt H J i j) (hu : |c| = 1 ∨ |b| = 1)
    (he : c*(H.submatrix id J).det + b*(H.submatrix id (Function.update J i j)).det = 1) :
    let U := MinorExchange.replace J i j c b
    (H * U).det = 1 ∧ |(U.submatrix (MinorExchange.keep J i j c) id).det| = 1 := by
  intro U
  have hc : H * coord J = H.submatrix id J := mul_submatrix_one (Equiv.refl _) J H
  constructor
  · have e : H *ᵥ (coord J).col i = (H.submatrix id J).col i := congrArg (·.col i) hc
    have self : (H.submatrix id J).updateCol i ((H.submatrix id J).col i) = H.submatrix id J :=
      updateCol_eq_self _ _
    unfold U MinorExchange.replace
    rw [mul_updateCol, hc, mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one, e,
      det_updateCol_add, det_updateCol_smul, det_updateCol_smul, self,
      ← cramer_apply, cramer_eq_adjugate_mulVec, ← MinorExchange.swap]
    exact he
  have inj (K : Fin r → Fin n) (h : (H.submatrix id K).det ≠ 0) : Function.Injective K := by
    apply injective_of_det (A := Hᵀ)
    rw [orderedDet, ← transpose_submatrix, det_transpose]
    exact h
  have diff : J i ≠ j := by
    intro h
    apply hy.2
    rw [← h, Function.update_eq_self]
  let w := c • (coord J).col i + b • Pi.single j 1
  have det (K : Fin r → Fin n) (hi : Function.Injective K) (hk : ∀ t, t ≠ i → K t = J t) :
      (U.submatrix K id).det = w (K i) := by
    have e : U.submatrix K id = (1 : Mat ℤ r r).updateCol i (w ∘ K) := by
      ext a t
      by_cases h : t = i
      · simp [U,MinorExchange.replace,h,w]
      simp only [submatrix_apply,id_eq,U,MinorExchange.replace,updateCol_apply,ite_eq_right h]
      change (1 : Mat ℤ n n) (K a) (J t) = (1 : Mat ℤ r r) a t
      rw [← hk t h, Matrix.one_apply, Matrix.one_apply]
      simp only [hi.eq_iff]
    rw [e, ← cramer_apply, cramer_eq_adjugate_mulVec, adjugate_one, one_mulVec]
    rfl
  by_cases h : |c| = 1
  · rw [MinorExchange.keep, ite_eq_left h, det J (inj J hx) (fun _ _ ↦ rfl)]
    have ht : coord J (J i) i = 1 := Matrix.one_apply_eq _
    simpa [w,diff,ht] using h
  rw [MinorExchange.keep, ite_eq_right h, det _ (inj _ hy.1)
    (fun t ht ↦ Function.update_of_ne ht _ _), Function.update_self]
  have ht : coord J j i = 0 := Matrix.one_apply_ne diff.symm
  simpa [w,ht] using hu.resolve_left h

end

/-! ### Computing the section by bounded searches -/

section

universe w
variable {Ω : Type w} {E : Env Ω} {n m r : Ω → ℕ}

theorem MinorExchange.product {A : ∀ u, Mat ℤ (n u) (m u)}
    {B : ∀ u, Mat ℤ (m u) (r u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (B u))))
    (hr : SP E (fun u ↦ .idx (r u))) :
    SP E (fun u ↦ .mat (overQ (A u * B u))) := by
  have h : SP E (fun u ↦ .mat (overQ (A u) * overQ (B u))) :=
    ha.len.vec fun _ l hi ↦ (hr.pull l).vector fun _ t hj ↦
      (((ha.pull l).line hi).pull t).dot ((hb.pull (t.trans l)).matrixColumn hj)
  exact h.congr fun _ ↦ congrArg Value.mat (castMM _ _).symm

theorem MinorExchange.identity (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (1 : Mat ℤ (n u) (n u)))) := by
  refine hn.identityMatrix.congr fun _ ↦ congrArg Value.mat ?_
  ext; simp [overQ,Matrix.one_apply]

/-- Search two bounded index sets in order. -/
theorem MinorExchange.find {R : ∀ u, Fin (r u) → Fin (n u) → Prop}
    [∀ u i, DecidablePred (R u i)]
    (hr : SP E (fun u ↦ .idx (r u))) (hn : SP E (fun u ↦ .idx (n u)))
    (h : ∀ u, ∃ i j, R u i j)
    (test : ∀ ⦃V : Type w⦄ ⦃F : Env V⦄ ⦃π : V → Ω⦄, Lift F E π →
      ∀ (i : ∀ v, Fin (r (π v))) (j : ∀ v, Fin (n (π v))),
        SP F (fun v ↦ .idx (i v).val) → SP F (fun v ↦ .idx (j v).val) →
        SP F (fun v ↦ .bit (decide (R (π v) (i v) (j v))))) :
    ∃ (i : ∀ u, Fin (r u)) (j : ∀ u, Fin (n u)),
      SP E (fun u ↦ .idx (i u).val) ∧ SP E (fun u ↦ .idx (j u).val) ∧
      ∀ u, R u (i u) (j u) := by
  have hi := hr.selectIndex (R := fun u i ↦ ∃ j, R u i j) h fun _ l hi ↦
    (hn.pull l).any fun _ b hj ↦ test (b.trans l) _ _ (hi.pull b) hj
  have hj := hn.selectIndex (R := fun u ↦ R u (pick (h u)))
    (fun u ↦ pick_spec (h u)) fun _ l hj ↦ test l _ _ (hi.pull l) hj
  exact ⟨_,_,hi,hj,fun u ↦ pick_spec (pick_spec (h u))⟩

def MinorExchange.coeff (i : Fin 5) := (i.val : ℤ) - 2

theorem MinorExchange.coeffCode {i : Ω → Fin 5} (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rat (MinorExchange.coeff (i u))) :=
  (hi.castQ.subQ (Run.literalInt E 2)).congr fun _ ↦ by simp [MinorExchange.coeff]

theorem MinorExchange.unitCode {x : Ω → ℤ} (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .bit (decide (|x u| = 1))) :=
  (hx.absQ.eqQ (Run.oneQ E)).iff fun _ ↦ by simp [← Int.cast_abs]

theorem MinorExchange.coeffs {x y : Ω → ℤ}
    (hx : SP E (fun u ↦ .rat (x u))) (hy : SP E (fun u ↦ .rat (y u)))
    (h : ∀ u, ∃ c b : ℤ, |c| ≤ 2 ∧ |b| ≤ 2 ∧ (|c| = 1 ∨ |b| = 1) ∧ c*x u+b*y u = 1) :
    ∃ c b : Ω → ℤ, SP E (fun u ↦ .rat (c u)) ∧ SP E (fun u ↦ .rat (b u)) ∧
      ∀ u, (|c u| = 1 ∨ |b u| = 1) ∧ c u*x u+b u*y u = 1 := by
  let R := fun u i j ↦
    (|MinorExchange.coeff i| = 1 ∨ |MinorExchange.coeff j| = 1) ∧
    MinorExchange.coeff i * x u + MinorExchange.coeff j * y u = 1
  have hex (u) : ∃ i j, R u i j := by
    have onto (z : ℤ) (hz : |z| ≤ 2) : ∃ i, MinorExchange.coeff i = z := by
      have := abs_le.mp hz
      exact ⟨⟨(z+2).toNat,by omega⟩,by unfold MinorExchange.coeff; dsimp; omega⟩
    obtain ⟨c,b,hc,hb,he⟩ := h u
    obtain ⟨i,rfl⟩ := onto c hc
    obtain ⟨j,rfl⟩ := onto b hb
    exact ⟨i,j,he⟩
  obtain ⟨i,j,hi,hj,he⟩ := MinorExchange.find (R := R) (Run.const E 5) (Run.const E 5) hex (by
    intro V F π l i j hi hj
    have c := MinorExchange.coeffCode hi
    have b := MinorExchange.coeffCode hj
    have eq := ((c.mulQ (hx.pull l)).addQ (b.mulQ (hy.pull l))).eqQ (Run.oneQ F)
    have unit := (MinorExchange.unitCode c).disj (MinorExchange.unitCode b)
    refine (unit.conj eq).iff fun v ↦ ?_
    unfold R
    simp only [← Int.cast_mul, ← Int.cast_add, ← Int.cast_one (R := ℚ), Int.cast_inj])
  exact ⟨_,_,MinorExchange.coeffCode hi,MinorExchange.coeffCode hj,he⟩

variable {H : ∀ u, Mat ℤ (r u) (n u)} {J : ∀ u, Fin (r u) → Fin (n u)}
  {i : ∀ u, Fin (r u)} {j : ∀ u, Fin (n u)}
  (hH : SP E (fun u ↦ .mat (overQ (H u)))) (hn : SP E (fun u ↦ .idx (n u)))
  (hJ : SP E (fun u ↦ .indices fun t ↦ (J u t).val))

include hJ in
theorem MinorExchange.update (hi : SP E (fun u ↦ .idx (i u).val))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .indices fun t ↦ (Function.update (J u) (i u) (j u) t).val) := by
  refine hJ.len.vec fun _ l ht ↦ ?_
  refine ((ht.eqFin (hi.pull l)).ite (hj.pull l) ((hJ.pull l).indexAt ht)).congr fun u ↦ ?_
  by_cases he : u.2 = i u.1 <;> simp [he]

include hJ hH in
theorem MinorExchange.test (hi : SP E (fun u ↦ .idx (i u).val))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (MinorExchange.alt (H u) (J u) (i u) (j u)))) := by
  have x := (hH.pickColumns hJ).determinant
  have y := (hH.pickColumns (MinorExchange.update hJ hi hj)).determinant
  refine ((y.eqQ (Run.zeroQ E)).neg.conj (y.absQ.eqQ x.absQ).neg).iff fun u ↦ ?_
  change ((overQ ((H u).submatrix id (Function.update (J u) (i u) (j u)))).det ≠ 0 ∧
    |(overQ ((H u).submatrix id (Function.update (J u) (i u) (j u)))).det| ≠
    |(overQ ((H u).submatrix id (J u))).det|) ↔ _
  simp [MinorExchange.alt, ← Lattice.Inverse.detCast, ← Int.cast_abs]

include hJ hn in
theorem MinorExchange.replaceCode {c b : Ω → ℤ}
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val))
    (hc : SP E (fun u ↦ .rat (c u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .mat (overQ (MinorExchange.replace (J u) (i u) (j u) (c u) (b u)))) := by
  have u : SP E (fun u ↦ .mat (overQ (coord (J u)))) := (MinorExchange.identity hn).pickColumns hJ
  have w := hn.singleHeight hj
  refine hn.vec fun _ l hx ↦ (hJ.len.pull l).vector fun _ t hy ↦ ?_
  have row := ((u.pull l).line hx).pull t
  have first := (hc.pull (t.trans l)).mulQ (row.entry (hi.pull (t.trans l)))
  have second := (hb.pull (t.trans l)).mulQ (((w.pull l).entry hx).pull t)
  refine ((hy.eqFin (hi.pull (t.trans l))).iteQ (first.addQ second) (row.entry hy)).congr
    fun z ↦ ?_
  by_cases he : z.2 = i z.1.1 <;> simp [MinorExchange.replace,overQ,he]

include hJ hn hH in
theorem MinorExchange.rightInverse (hx : ∀ u, ((H u).submatrix id (J u)).det ≠ 0)
    (hy : ∀ u, ∃ i j, MinorExchange.alt (H u) (J u) i j)
    (hm : ∀ u, ∃ a, PermittedParameter a ∧ ∀ K, InMinorSet a ((H u).submatrix id K).det) :
    ∃ (P : ∀ u, Mat ℤ (n u) (r u)) (K : ∀ u, Fin (r u) → Fin (n u)),
      SP E (fun u ↦ .mat (overQ (P u))) ∧
      SP E (fun u ↦ .indices fun t ↦ (K u t).val) ∧
      ∀ u, H u * P u = 1 ∧ |((P u).submatrix (K u) id).det| = 1 ∧
        ∀ d : ℤ, (∀ L, d ∣ ((H u).submatrix id L).det) → d ∣ 1 := by
  obtain ⟨i,j,hi,hj,ha⟩ := MinorExchange.find
    (R := fun u ↦ MinorExchange.alt (H u) (J u)) hJ.len hn hy
    (fun _ _ _ l _ _ a b ↦ MinorExchange.test (hH.pull l) (hJ.pull l) a b)
  let J' := fun u ↦ Function.update (J u) (i u) (j u)
  have hJ' := MinorExchange.update hJ hi hj
  have x : SP E (fun u ↦ .rat ((H u).submatrix id (J u)).det) :=
    (hH.pickColumns hJ).determinant.congr fun _ ↦ congrArg Value.rat Lattice.Inverse.detCast.symm
  have y : SP E (fun u ↦ .rat ((H u).submatrix id (J' u)).det) :=
    (hH.pickColumns hJ').determinant.congr fun _ ↦ congrArg Value.rat Lattice.Inverse.detCast.symm
  obtain ⟨c,b,hc,hb,ht⟩ := MinorExchange.coeffs x y (by
    intro u
    obtain ⟨_,_,h⟩ := hm u
    exact MinorExchange.bezout (h _) (h _) (hx u) (ha u).1 (ha u).2)
  let U := fun u ↦ MinorExchange.replace (J u) (i u) (j u) (c u) (b u)
  let K := fun u ↦ MinorExchange.keep (J u) (i u) (j u) (c u)
  have hu (u) : (H u * U u).det = 1 ∧ |((U u).submatrix (K u) id).det| = 1 :=
    MinorExchange.exchange (hx u) (ha u) (ht u).1 (ht u).2
  let D := fun u ↦ Lattice.Inverse.ofDet (show (H u * U u).det ≠ 0 by rw [(hu u).1]; decide)
  have hU := MinorExchange.replaceCode hn hJ hi hj hc hb
  have hD := (MinorExchange.product hH hU hJ.len).integerInverse D
  refine ⟨fun u ↦ U u * (D u).num, K, MinorExchange.product hU hD.snd hJ.len, ?_, ?_⟩
  · refine ((MinorExchange.unitCode hc).ite hJ hJ').congr fun u ↦ ?_
    unfold K MinorExchange.keep
    split <;> rfl
  intro u
  have inv : (H u * U u) * (D u).num = 1 := by
    rw [(D u).num_eq, Lattice.numerator, (hu u).1, Int.sign_one, one_smul, mul_adjugate,
      (hu u).1, one_smul]
  have hd := congrArg Matrix.det inv
  rw [det_mul,(hu u).1,one_mul,det_one] at hd
  refine ⟨by rw [← Matrix.mul_assoc, inv], ?_, fun d h ↦ ?_⟩
  · rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul,hd,mul_one]
    exact (hu u).2
  rw [← (ht u).2]
  exact dvd_add (dvd_mul_of_dvd_right (h _) _) (dvd_mul_of_dvd_right (h _) _)

end

end GroupOptimization.GroupConstrainedIP
