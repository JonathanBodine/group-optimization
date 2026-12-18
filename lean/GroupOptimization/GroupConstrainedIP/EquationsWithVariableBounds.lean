import GroupOptimization.GroupConstrainedIP.RankOrderMinorsRestriction

/-!
# Corollary 15.7. Equations with variable bounds

Select independent rows H and a column basis B of H. Cramer's rule tests
whether a single column exchange gives a second nonzero determinant
magnitude. If none does, the normalized equations are TU and Theorem 1.1
applies after checking the right-hand side.

Otherwise the two determinants give a section P with HP = 1 and a unit
minor. Completing P produces integral kernel coordinates. Theorem 15.6
applies to their matrix by complementary minors. Both branches check a
particular solution against every original row before calling the solver.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine Matrix IP Polyhedra Certificates MinorBounds
open scoped Classical

/-! ### Unimodular completion and complementary minors -/

section

variable {r n s : ℕ} {H : Mat ℤ r n} {J : Fin r → Fin n}
  {i : Fin r} {j : Fin n} {c b : ℤ}

private def equationsWithVariableBounds_aux_free (K : Fin r → Fin n) :=
  Finset.univ.filter fun i ↦ ¬∃ j, K j = i

private def equationsWithVariableBounds_aux_rest (K : Fin r → Fin n) :
    Fin (equationsWithVariableBounds_aux_free K).card → Fin n :=
  (equationsWithVariableBounds_aux_free K).orderEmbOfFin rfl

private theorem equationsWithVariableBounds_aux_split (K : Fin r → Fin n) (hi : Function.Injective K) :
    Function.Bijective (Sum.elim K (equationsWithVariableBounds_aux_rest K)) := by
  have rest (i) : i ∈ Set.range (equationsWithVariableBounds_aux_rest K) ↔ ¬∃ j, K j = i := by
    rw [equationsWithVariableBounds_aux_rest, Finset.range_orderEmbOfFin]
    simp [equationsWithVariableBounds_aux_free]
  have ht : Function.Injective (equationsWithVariableBounds_aux_rest K) :=
    ((equationsWithVariableBounds_aux_free K).orderEmbOfFin rfl).injective
  have hh (j k) : K j ≠ equationsWithVariableBounds_aux_rest K k := fun e ↦ (rest _).mp ⟨k,rfl⟩ ⟨j,e⟩
  constructor
  · rintro (j|j) (k|k) <;> simp [hi.eq_iff,ht.eq_iff,hh,Ne.symm (hh _ _)]
  intro t
  by_cases h : ∃ j, K j = t
  · obtain ⟨j,hj⟩ := h
    exact ⟨.inl j,hj⟩
  obtain ⟨j,hj⟩ := (rest t).mpr h
  exact ⟨.inr j,hj⟩

/-- Completing the section by coordinate columns and subtracting their
projections preserves unimodularity. The inverse has first block H. -/
private theorem equationsWithVariableBounds_aux_complete {P : Mat ℤ n r} (e : MinorBounds.Split (Fin n) r s)
    (hp : |(P.submatrix (left e) id).det| = 1) (hq : H * P = 1) :
    let N : Mat ℤ n s := (1 - P * H) * coord (right e)
    ∃ R : Mat ℤ s n, H*N = 0 ∧ R*P = 0 ∧ R*N = 1 ∧ P*H + N*R = 1 := by
  let S := coord (right e)
  let M := P.submatrix (left e) id
  let T := M⁻¹ * (coord (left e))ᵀ
  let R := Sᵀ * (1-P*T)
  have hu : IsUnit M.det := Int.isUnit_iff.mpr (eq_or_eq_neg_of_abs_eq hp)
  have ht : T*P = 1 := by
    unfold T
    rw [Matrix.mul_assoc, coord_left]
    exact M.nonsing_inv_mul hu
  have hs : (coord (left e))ᵀ * S = 0 := by
    rw [coord_left]
    ext i j
    change (1 : Mat ℤ n n) (e (.inl i)) (e (.inr j)) = 0
    exact Matrix.one_apply_ne (e.injective.ne (by simp))
  have he : Sᵀ*S = 1 := by
    unfold S
    rw [coord_left]
    ext i j
    change (1 : Mat ℤ n n) (e (.inr i)) (e (.inr j)) = (1 : Mat ℤ s s) i j
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [e.injective.eq_iff,Sum.inr.injEq]
  have hr : R*P = 0 := by
    unfold R
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ht, Matrix.mul_one,
      sub_self, Matrix.mul_zero]
  have hrs : R*S = 1 := by
    unfold R
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hts : T*S = 0 := by unfold T; rw [Matrix.mul_assoc, hs, Matrix.mul_zero]
    rw [hts, Matrix.mul_zero, sub_zero, he]
  let N : Mat ℤ n s := (1-P*H)*S
  have hn : H*N = 0 := by
    unfold N
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hq,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
  have hn' : R*N = 1 := by
    unfold N
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hr,
      Matrix.zero_mul, sub_zero, hrs]
  have hc : (H.fromRows R) * (P.fromCols N) = 1 := by
    rw [fromRows_mul_fromCols,hq,hn,hr,hn',fromBlocks_one]
  rw [mul_eq_one_comm_of_equiv e,fromCols_mul_fromRows] at hc
  exact ⟨R,hn,hr,hn',hc⟩

private theorem equationsWithVariableBounds_aux_minors {P : Mat ℤ n r} {N : Mat ℤ n s} {R : Mat ℤ s n}
    (e : MinorBounds.Split (Fin n) r s) (hq : H*P = 1) (hn : H*N = 0) (hr : R*P = 0) (ht : R*N = 1)
    {a : ℤ} (ha : PermittedParameter a) (hH : ∀ K, InMinorSet a (H.submatrix id K).det)
    (hg : ∀ d : ℤ, (∀ K, d ∣ (H.submatrix id K).det) → d ∣ 1) :
    Primitive N ∧ RankOrderPromise N := by
  have hd (f : MinorBounds.Split (Fin n) r s) :
      |(N.submatrix (right f) id).det| = |(H.submatrix id (left f)).det| := by
    have hu := det_pair (H.fromRows R)ᵀ (P.fromCols N) e e
    rw [transpose_transpose,fromRows_mul_fromCols,hq,hn,hr,ht,fromBlocks_one,
      det_one,Int.natAbs_one] at hu
    have hc := det_pair (H.fromRows R)ᵀ ((coord (left f)).fromCols N) e f
    have eq : H * coord (left f) = H.submatrix id (left f) := mul_submatrix_one (Equiv.refl _) _ _
    rw [Nat.eq_one_of_mul_eq_one_right hu,one_mul,second_det,transpose_transpose,
      fromRows_mul_fromCols,eq,hn,ht,det_fromBlocks_zero₁₂,det_one,mul_one] at hc
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
    exact congrArg Nat.cast hc
  have dim : r+s = Fintype.card (Fin n) := by simpa using Fintype.card_congr e
  have rank : (overQ N).rank = s := by
    have iden : overQ R * overQ N = 1 := by
      rw [← castMM, ht]
      ext; simp [overQ,Matrix.one_apply]
    have inj : Function.Injective (overQ N).mulVecLin := by
      intro x y he
      have h := congrArg (overQ R *ᵥ ·) (show overQ N *ᵥ x = overQ N *ᵥ y from he)
      rwa [mulVec_mulVec,mulVec_mulVec,iden,one_mulVec,one_mulVec] at h
    rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]
  unfold Primitive RankOrderPromise
  rw [rank]
  dsimp only
  constructor
  · let d := Finset.univ.gcd (fun IJ : (Fin s → Fin n) × (Fin s → Fin s) ↦
      (N.submatrix IJ.1 IJ.2).det.natAbs)
    have h : (d : ℤ) ∣ 1 := hg d fun K ↦ by
      by_cases hz : (H.submatrix id K).det = 0
      · rw [hz]; exact dvd_zero _
      have hi : Function.Injective K := by
        apply injective_of_det (A := Hᵀ)
        rw [orderedDet, ← transpose_submatrix, det_transpose]
        exact hz
      obtain ⟨f,rfl⟩ := extend_left dim hi
      rw [← dvd_abs, ← hd, dvd_abs, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact Finset.gcd_dvd (Finset.mem_univ (right f,id))
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_one] at h
    exact Nat.eq_one_of_dvd_one h
  refine ⟨a,ha,fun I K ↦ ?_⟩
  by_cases hz : (N.submatrix I K).det = 0
  · exact .inl hz
  have hi : Function.Injective I := injective_of_det (A := N.submatrix id K) hz
  obtain ⟨f,rfl⟩ := extend_right dim hi
  have hk : Function.Injective K := by
    apply injective_of_det (A := (N.submatrix (right f) id)ᵀ)
    rw [orderedDet, ← transpose_submatrix, det_transpose]
    exact hz
  let σ := Equiv.ofBijective K (Finite.injective_iff_bijective.mp hk)
  have he : |(N.submatrix (right f) K).det| = |(N.submatrix (right f) id).det| := by
    change |((N.submatrix (right f) id).submatrix id σ).det| = _
    rw [← det_transpose, transpose_submatrix, det_permute, det_transpose,
      ← Int.natCast_natAbs, Int.natAbs_mul, Int.cast_id, Int.natAbs_of_isUnit
        (Equiv.Perm.sign σ).isUnit, one_mul, Int.natCast_natAbs]
  exact Affine.Allowed.congr_abs (hH (left f)) ((hd f).symm.trans he.symm)

end

/-! ### Translation of the box, objective and group constraint -/

section

variable {n s : ℕ}

private def equationsWithVariableBounds_aux_shift (l : Vec (Option ℤ) n) (a : Vec ℤ n) :=
  fun i ↦ (l i).map (· - a i)

private def equationsWithVariableBounds_aux_labels (L : Labelling.{0} n) (a : Vec ℤ n) (N : Mat ℤ n s) :
    Labelling.{0} s :=
  ⟨L.m, L.G, L.add, L.e, fun j ↦ evaluate L.γ (N.col j), L.r - evaluate L.γ a⟩

private def equationsWithVariableBounds_aux_restore (a : Vec ℤ n) (N : Mat ℤ n s) : Answer s → Answer n
  | .infeasible => .infeasible
  | .optimal z => .optimal (a + N *ᵥ z)
  | .unbounded z d => .unbounded (a + N *ᵥ z) (N *ᵥ d)

/-- Translation contributes a constant to the cost and no term to a direction. -/
private theorem equationsWithVariableBounds_aux_correct (I : Center.Data) (a : Vec ℤ I.n) (N : Mat ℤ I.n s)
    (ha : I.sys.T *ᵥ a = I.sys.b) (hn : ∀ z, I.sys.T *ᵥ N *ᵥ z = 0)
    (he : ∀ x, I.sys.T *ᵥ x = I.sys.b → ∃ z, a + N *ᵥ z = x)
    (b : Answer s) (hb : RowAnswer (equationsWithVariableBounds_aux_labels I.L a N)
      (basisCost N I.c) N
      (equationsWithVariableBounds_aux_shift I.sys.lower a) (equationsWithVariableBounds_aux_shift I.sys.upper a) b) :
    I.problem.Correct (equationsWithVariableBounds_aux_restore a N b) := by
  have add {G : Type} [AddCommGroup G] (g : Vec G I.n) (x y) :
      evaluate g (x+y) = evaluate g x + evaluate g y := (labelHom g).map_add _ _
  have ok (z) : (Within (equationsWithVariableBounds_aux_shift I.sys.lower a)
        (equationsWithVariableBounds_aux_shift I.sys.upper a) (N *ᵥ z) ∧
      evaluate (equationsWithVariableBounds_aux_labels I.L a N).γ z =
        (equationsWithVariableBounds_aux_labels I.L a N).r) ↔
      I.problem.Feasible (a + N *ᵥ z) := by
    simp only [equationsWithVariableBounds_aux_labels, equationsWithVariableBounds_aux_shift,
      Instance.Feasible,IP.System.Contains,Center.Data.problem,
      mulVec_add,Pi.add_apply,add,Within,Option.map_eq_some_iff,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂,ha,hn,add_zero,true_and,sub_le_iff_le_add',le_sub_iff_add_le',
      eq_sub_iff_add_eq']
    exact and_congr_right fun _ ↦ iff_of_eq (congrArg (fun g ↦ evaluate I.L.γ a + g = I.L.r)
      (evaluateInBasis I.L.γ N z))
  cases b with
  | infeasible =>
    intro x hx
    obtain ⟨z,rfl⟩ := he _ hx.1.1
    exact hb z ((ok _).mpr hx)
  | optimal z =>
    refine ⟨(ok _).mp hb.1,fun x hx ↦ ?_⟩
    obtain ⟨w,rfl⟩ := he _ hx.1.1
    have h := hb.2 w ((ok _).mpr hx)
    rw [basisCost_eq,basisCost_eq] at h
    rw [add,add]
    exact add_le_add_right h _
  | unbounded z d =>
    have hd : Recedes I.sys.lower I.sys.upper (N *ᵥ d) := by
      simpa only [equationsWithVariableBounds_aux_shift,Recedes,Option.map_eq_some_iff,forall_exists_index,and_imp,
        forall_apply_eq_imp_iff₂] using hb.2.1.1
    exact ⟨(ok _).mp hb.1, ⟨⟨hn _,hd⟩, (evaluateInBasis _ _ _).symm.trans hb.2.1.2⟩,
      (basisCost_eq _ _ _).symm ▸ hb.2.2⟩

end

section

variable {Ω : Type*} {E : Env Ω} {n s r : Ω → ℕ} {a : ∀ u, Vec ℤ (n u)}
  {N : ∀ u, Mat ℤ (n u) (s u)}

private theorem equationsWithVariableBounds_aux_shiftCode {b : ∀ u, Vec (Option ℤ) (n u)}
    (hb : SP E (fun u ↦ .ends (b u))) (ha : SP E (fun u ↦ .heights (a u))) :
    SP E (fun u ↦ .ends (equationsWithVariableBounds_aux_shift (b u) (a u))) := by
  refine ha.len.vec fun D l hi ↦ ?_
  have h := (hb.pull l).get (i := fun u ↦ u.2) hi
  have hx := h.snd.subQ ((ha.pull l).entry hi)
  refine (h.fst.both (h.fst.holds.iteQ hx (Run.zeroQ D))).congr fun i ↦ ?_
  cases he : b i.1 i.2 <;> simp [equationsWithVariableBounds_aux_shift,Value.endpoint,he]

private theorem equationsWithVariableBounds_aux_query {I : Ω → Center.Data} {x : ∀ u, Vec ℤ (I u).n}
    {M : ∀ u, Mat ℤ (I u).n (s u)} (hs : ∀ u, E.oracle u = silent)
    (hi : SP E (fun u ↦ (I u).input)) (hx : SP E (fun u ↦ .heights (x u)))
    (hm : SP E (fun u ↦ .mat (overQ (M u)))) (ht : SP E (fun u ↦ .idx (s u))) :
    ISP E (fun u ↦ rowInput (equationsWithVariableBounds_aux_labels (I u).L (x u) (M u))
      (basisCost (M u) (I u).c) (M u)
      (equationsWithVariableBounds_aux_shift (I u).sys.lower (x u))
      (equationsWithVariableBounds_aux_shift (I u).sys.upper (x u))) := by
  have hb := hi.snd.snd.snd
  have hc := hb.snd.snd
  have cost : SP E (fun u ↦ .fractions (basisCost (M u) (I u).c)) := by
    refine Run.both (P := fun _ _ ↦ True) ?_ (ht.vector fun _ l _ ↦ (factors hc).pull l)
    refine ht.vector fun _ l hj ↦ ?_
    exact (((clearProgram hc).pull l).dot ((hm.pull l).matrixColumn hj)).congr fun i ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_dotProduct
        (clearVec (I i.1).c) ((M i.1).col i.2)).symm
  have g : ISP E (fun u ↦ .labels (I u).L.e (equationsWithVariableBounds_aux_labels (I u).L (x u) (M u)).γ) := by
    refine (ht.integer hs).vec fun D l hj ↦ ?_
    have h : SP D (fun i ↦ .heights ((M i.1).col i.2)) := (hm.pull l).matrixColumn hj
    exact (hi.fst.pull l).evaluateZ h (l.silent hs)
  have v := (hi.fst.evaluateZ hx hs).share hs fun _ l h ↦
    ((hi.fst.labellingGroup.pull l).groupSub (hi.fst.snd.snd.pull l) h).integer (l.silent hs)
  have t := hm.both ((equationsWithVariableBounds_aux_shiftCode hb.fst hx).both
    ((equationsWithVariableBounds_aux_shiftCode hb.snd.fst hx).both cost))
  exact ((hi.fst.fst.integer hs).pair (g.pair v)).pair (t.integer hs)

private theorem equationsWithVariableBounds_aux_restoreCode {b : ∀ u, Answer (s u)}
    (ha : SP E (fun u ↦ .heights (a u))) (hn : SP E (fun u ↦ .integerMatrix (N u)))
    (hb : SP E (fun u ↦ .ipAnswer (b u))) :
    SP E (fun u ↦ .ipAnswer (equationsWithVariableBounds_aux_restore (a u) (N u) (b u))) := by
  have shape (u) : ∃ (t c : Bool) (y z : Vec ℤ (s u)),
      b u = if t then (if c then .unbounded y z else .optimal y) else .infeasible := by
    cases b u with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal y => exact ⟨true,false,y,0,rfl⟩
    | unbounded y z => exact ⟨true,true,y,z,rfl⟩
  choose t c y z e using shape
  let payload := fun u ↦ if c u then (Value.integerVector (y u)).pair (.integerVector (z u))
    else Value.integerVector (y u)
  have reply : SP E (fun u ↦ .pair (.bit (t u))
      (if t u then .pair (.bit (c u)) (payload u) else .bit false)) :=
    hb.congr fun u ↦ by rw [e]; unfold payload; cases t u <;> cases c u <;> rfl
  apply reply.fst.holds.branchOn
  · intro D l
    have ok : SP D (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply ok.fst.holds.branchOn
    · intro F f
      have pair : SP F (fun i ↦ .pair (.integerVector (y i.val.val)) (.integerVector (z i.val.val))) :=
        (ok.snd.pull f).congr fun i ↦ ite_eq_left i.2
      have mat := hn.pull (f.trans l)
      have v := ((ha.pull (f.trans l)).addHeights (mat.matrixVecZ pair.fst)).both
        (mat.matrixVecZ pair.snd)
      exact ((Run.yes F).both ((Run.yes F).both v)).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    intro F f
    have point : SP F (fun i ↦ .integerVector (y i.val.val)) :=
      (ok.snd.pull f).congr fun i ↦ ite_eq_right i.2
    have v := (ha.pull (f.trans l)).addHeights ((hn.pull (f.trans l)).matrixVecZ point)
    exact ((Run.yes F).both ((Run.no F).both v)).congr fun i ↦ by
      rw [e, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [e, ite_eq_right i.2]; rfl

private theorem equationsWithVariableBounds_aux_kernelCode {H : ∀ u, Mat ℤ (r u) (n u)}
    {P : ∀ u, Mat ℤ (n u) (r u)} {K : ∀ u, Fin (r u) → Fin (n u)}
    (hH : SP E (fun u ↦ .mat (overQ (H u)))) (hp : SP E (fun u ↦ .mat (overQ (P u))))
    (hk : SP E (fun u ↦ .indices fun j ↦ (K u j).val)) :
    SP E (fun u ↦ .idx (equationsWithVariableBounds_aux_free (K u)).card) ∧
    SP E (fun u ↦ .mat (overQ ((1 - P u * H u) * coord (equationsWithVariableBounds_aux_rest (K u))))) := by
  have hfree : SP E (fun u ↦ .mask (equationsWithVariableBounds_aux_free (K u))) := by
    refine hp.len.mask fun _ l hi ↦ ?_
    have hx := (hk.len.pull l).any (R := fun u j ↦ K u.1 j = u.2)
      fun _ t hj ↦ (((hk.pull (t.trans l)).indexAt hj).eq (hi.pull t)).iff
        fun _ ↦ by simp [Fin.ext_iff]
    exact hx.neg.iff fun _ ↦ by simp [equationsWithVariableBounds_aux_free]
  have rest : SP E (fun u ↦ .indices fun j ↦ (equationsWithVariableBounds_aux_rest (K u) j).val) :=
    hfree.orderedIndices fun _ ↦ rfl
  have iden := MinorExchange.identity hp.len
  have ph := MinorExchange.product hp hH hp.len
  have sub : SP E (fun u ↦ .mat (overQ (1 - P u * H u))) := by
    refine hp.len.vec fun _ l hi ↦ ?_
    exact Run.subHeights (x := fun z : Steps n ↦ (1 : Mat ℤ (n z.1) (n z.1)) z.2)
      (y := fun z : Steps n ↦ (P z.1 * H z.1) z.2) ((iden.pull l).line hi) ((ph.pull l).line hi)
  exact ⟨hfree.card, MinorExchange.product sub
    (B := fun u ↦ coord (equationsWithVariableBounds_aux_rest (K u)))
    (iden.pickColumns rest) rest.len⟩

end

/-! ### Composition of the uniform programs -/

section
variable {Ω : Type*} {I : Ω → Center.Data} {k : Ω → ℕ}

private def equationsWithVariableBounds_aux_env (I : Ω → Center.Data) :=
  make (fun u ↦ (I u).size) (fun u ↦ (I u).input) (centerInputWords.pull I)

private def equationsWithVariableBounds_aux_program (I : Ω → Center.Data) {k : Ω → ℕ}
    (ok : ∀ u, Answer (k u) → Prop) :=
  ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
    ∃ d e : ℕ, ∀ u, ((I u).L.G ≃+ G) → Solves q d e (I u).size (I u).input (ok u)

private abbrev equationsWithVariableBounds_aux_solver (I : Ω → Center.Data) :=
  equationsWithVariableBounds_aux_program I (fun u ↦ (I u).problem.Correct)

local notation "envFor" => equationsWithVariableBounds_aux_env

private theorem equationsWithVariableBounds_aux_begin {y : Ω → Value} (hn : ∀ u, 0 < (I u).n)
    (h : ISP (envFor I) y) : Act (envFor I) y := by
  have a : Act (envFor I) (fun u ↦ (I u).input) := Act.arg _ rfl
  exact Act.beginInteger a a.snd.snd.snd.snd.snd hn h

private theorem equationsWithVariableBounds_aux_branch {C : Ω → Prop} [DecidablePred C]
    (test : Act (envFor I) (fun u ↦ .bit (decide (C u))))
    (yes : equationsWithVariableBounds_aux_solver (fun u : {u // C u} ↦ I u.val))
    (no : equationsWithVariableBounds_aux_solver (fun u : {u // ¬ C u} ↦ I u.val)) :
    equationsWithVariableBounds_aux_solver I := by
  obtain ⟨p,a,ha,ht,hb⟩ := test
  obtain ⟨q,hq⟩ := yes
  obtain ⟨r,hr⟩ := no
  refine ⟨.branch p q r, fun G _ _ ↦ ?_⟩
  obtain ⟨d,e,f⟩ := hq G
  obtain ⟨d',e',g⟩ := hr G
  have base : Time (envFor I).N (envFor I).N := Small.base
  have dim := (base.add (.const 2))
  have size := (Small.base.add (envFor I).width).add (.const 2)
  obtain ⟨D,hD⟩ := Time.bound ((ht.add ((dim.pow d).max (dim.pow d'))).add (.const 1))
  obtain ⟨B,hB⟩ := hb.max ((size.pow e).max (size.pow e'))
  refine ⟨D,B,fun u iso ↦ ?_⟩
  have t := ha u
  by_cases h : C u
  · simp only [decide_eq_true h] at t
    obtain ⟨b,z,hz,_,tb,bb,hz'⟩ := f ⟨u,h⟩ iso
    rw [one_mul] at tb bb
    have run := IExec.branchT (r := r) t hz
    refine ⟨_,z,run,(Seed.Integral.noCalls run).1,?_,?_,hz'⟩
    · rw [one_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (le_max_of_le_left tb) _) _).trans (hD u)
    rw [one_mul]
    exact (max_le_max le_rfl (le_max_of_le_left bb)).trans (hB u (I u).input.width le_rfl)
  simp only [decide_eq_false h] at t
  obtain ⟨b,z,hz,_,tb,bb,hz'⟩ := g ⟨u,h⟩ iso
  rw [one_mul] at tb bb
  have run := IExec.branchF (q := q) t hz
  refine ⟨_,z,run,(Seed.Integral.noCalls run).1,?_,?_,hz'⟩
  · rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (le_max_of_le_right tb) _) _).trans (hD u)
  rw [one_mul]
  exact (max_le_max le_rfl (le_max_of_le_right bb)).trans (hB u (I u).input.width le_rfl)

private theorem equationsWithVariableBounds_aux_reject (h : ∀ u x, (I u).sys.T *ᵥ x ≠ (I u).sys.b) :
    equationsWithVariableBounds_aux_solver I := by
  have a : Act (envFor I) (fun u ↦ (I u).input) := Act.arg _ rfl
  have f := a.snd.fst.len.bool false
  obtain ⟨q,d,e,run⟩ := Act.finish (accept := fun u y ↦
    ∃ b, y = .ipAnswer b ∧ (I u).problem.Correct b) (f.pair f)
    (fun u ↦ ⟨.infeasible,rfl,fun x hx ↦ h u x hx.1.1⟩)
  exact ⟨q,fun _ _ _ ↦ ⟨d,e,fun u _ ↦ run u⟩⟩

/-- Compose a charged preparation with a subroutine. Its dimension can grow
polynomially. Only the bit bound uses the width of the prepared input. -/
private theorem equationsWithVariableBounds_aux_call
    {y : Ω → Value} {m : Ω → ℕ} {ok : ∀ u, Answer (k u) → Prop}
    (prep : Act (envFor I) y) (hm : Time (envFor I).N m)
    (sub : ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e C : ℕ, ∀ u, ((I u).L.G ≃+ G) → Solves q d e (m u) (y u) (ok u) C) :
    equationsWithVariableBounds_aux_program I ok := by
  obtain ⟨p,hp⟩ := prep
  have hw := hp.out.2
  obtain ⟨a,ha,ht,hb⟩ := hp
  obtain ⟨q,hq⟩ := sub
  refine ⟨.comp p q,fun G _ _ ↦ ?_⟩
  obtain ⟨d,e,C,solve⟩ := hq G
  obtain ⟨D,hD⟩ := Time.bound ((ht.add ((Small.const C).mul ((hm.add (.const 2)).pow d))).add
    (.const 1))
  obtain ⟨B,hB⟩ := hb.max ((Small.const C).mul (((hm.of_time.add hw).add (.const 2)).pow e))
  refine ⟨D,B,fun u iso ↦ ?_⟩
  obtain ⟨b,z,hz,_,tb,bb,hz'⟩ := solve u iso
  have run := IExec.comp (ha u) hz
  refine ⟨_,z,run,(Seed.Integral.noCalls run).1,?_,?_,hz'⟩
  · rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add_left tb _) _).trans (hD u)
  rw [one_mul]
  exact (max_le_max le_rfl bb).trans (hB u (I u).input.width le_rfl)

private theorem equationsWithVariableBounds_aux_tu {J : Ω → Center.Data}
    (prep : Act (envFor I) (fun u ↦ (J u).input))
    (hm : Time (envFor I).N (fun u ↦ (J u).size))
    (iso : ∀ u, (J u).L.G ≃+ (I u).L.G) (ht : ∀ u, TotallyUnimodular (J u).sys.T)
    (ok : ∀ u b, (J u).problem.Correct b → ∃ a, Value.ipAnswer b = .ipAnswer a ∧
      (I u).problem.Correct a) : equationsWithVariableBounds_aux_solver I := by
  obtain ⟨q,d,e,_,_,run⟩ := tuOptimization
  refine equationsWithVariableBounds_aux_call prep hm ⟨q, fun G _ _ ↦ ?_⟩
  obtain ⟨C,hC⟩ := run G
  refine ⟨d (Fintype.card G), e (Fintype.card G), C, fun u eq ↦ ?_⟩
  have h := hC (J u) ((iso u).trans eq) (ht u)
  have card : (J u).L.m = Fintype.card G :=
    (Fintype.card_fin _).symm.trans
      (Fintype.card_congr ((J u).L.e.trans ((iso u).trans eq).toEquiv))
  rw [card] at h
  obtain ⟨t,_,he,hc,hd,hb,b,rfl,hb'⟩ := h
  exact ⟨t,_,he,hc,hd,hb,ok u b hb'⟩

/-- Keep the affine map alongside the answer while charging the pair and
the subsequent reconstruction of the original point and direction. -/
private theorem equationsWithVariableBounds_aux_after {ok : ∀ u, Answer (k u) → Prop}
    {a : ∀ u, Vec ℤ (I u).n} {N : ∀ u, Mat ℤ (I u).n (k u)}
    (pos : ∀ u, 0 < (I u).n)
    (ha : SP (envFor I) (fun u ↦ .heights (a u)))
    (hn : SP (envFor I) (fun u ↦ .mat (overQ (N u))))
    (hk : SP (envFor I) (fun u ↦ .idx (k u)))
    (sub : equationsWithVariableBounds_aux_program I ok)
    (recover : ∀ u b, ok u b → (I u).problem.Correct (equationsWithVariableBounds_aux_restore (a u) (N u) b)) :
    equationsWithVariableBounds_aux_solver I := by
  have hi : SP (envFor I) (fun u ↦ (I u).input) := Run.arg _
  let side := fun u ↦ Value.pair (.fractions (I u).c)
    (.pair (.heights (a u)) (.integerMatrix (N u)))
  have stage : Act (envFor I) side :=
    equationsWithVariableBounds_aux_begin pos ((hi.snd.snd.snd.snd.snd.both (ha.both hn)).integer fun _ ↦ rfl)
  obtain ⟨p,hp⟩ := stage
  have sideTime := hp.out.1
  have sideBits := hp.out.2
  let V := (u : Ω) × Answer (k u)
  let src := fun v : V ↦ Value.pair (side v.1) (.ipAnswer v.2)
  have words : Time (fun v : V ↦ (I v.1).size) (fun v ↦ (src v).words) := by
    have hk' := hk.idx_time
    refine (((sideTime.add ((hk'.mul (.const 4)).add (.const 7))).add (.const 1)).pull
      (Sigma.fst : V → Ω)).mono ?_
    rintro ⟨u,b⟩
    cases b <;> simp only [src,Value.ipAnswer,Value.words,Value.integerVector,Value.rats_words] <;>
      omega
  let F := make _ src words
  have arg : Act F src := Act.arg _ rfl
  have h : SP F src := Run.arg _
  have post := Act.begin (E := F) (fun _ ↦ rfl) arg arg.fst.fst (fun v ↦ pos v.1)
    (equationsWithVariableBounds_aux_restoreCode (a := fun v ↦ a v.1) (N := fun v ↦ N v.1)
      (b := fun v ↦ v.2) h.fst.snd.fst h.fst.snd.snd h.snd)
  obtain ⟨r,f,g,run⟩ := Act.finish (accept := fun v : V ↦ fun out ↦
    out = .ipAnswer (equationsWithVariableBounds_aux_restore (a v.1) (N v.1) v.2)) post (fun _ ↦ rfl)
  obtain ⟨t,ht,tt,tb⟩ := hp
  obtain ⟨q,hq⟩ := sub
  refine ⟨.comp (.pair p q) r,fun G _ _ ↦ ?_⟩
  obtain ⟨d,e,solve⟩ := hq G
  have base : Time (envFor I).N (envFor I).N := Small.base
  have time := base.add (.const 2)
  have bits := (Small.base.add (envFor I).width).add (.const 2)
  have op := (((Small.const 1).add sideTime).add (time.pow d))
  obtain ⟨D,hD⟩ := Time.bound (((((tt.add (time.pow d)).add (.const 1)).add
    ((op.add op).pow 2)).add (time.pow f)).add (.const 1))
  have mid := sideBits.max (bits.pow e)
  obtain ⟨B,hB⟩ := ((tb.max (bits.pow e)).max mid).max
    (((Small.base.add mid).add (.const 2)).pow g)
  refine ⟨D,B,fun u iso ↦ ?_⟩
  obtain ⟨l,_,hl,_,lt,lb,b,rfl,okb⟩ := solve u iso
  obtain ⟨m,_,hm,_,mt,mb,rfl⟩ := run ⟨u,b⟩
  simp only [one_mul] at lt lb mt mb
  have out := Seed.Euclidean.integer_sized hl
  have ow := out.2.2.2.1.trans lt
  have ob := out.2.2.2.2.trans lb
  have exec := IExec.comp (IExec.pair (ht u) hl) hm
  refine ⟨_,_,exec,(Seed.Integral.noCalls exec).1,?_,?_,_,rfl,recover u b okb⟩
  · rw [one_mul]
    refine le_trans ?_ (hD u)
    simp only [Cost.join, Cost.pair, Cost.formPair, Value.words, equationsWithVariableBounds_aux_env, make]
    refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left lt _) _) (Nat.pow_le_pow_left ?_ _)) mt) _
    omega
  rw [one_mul]
  have mw : (src ⟨u,b⟩).width ≤ max (side u).width
      (((I u).size + (I u).input.width + 2)^e) := max_le_max le_rfl ob
  exact (max_le_max (max_le_max (max_le_max le_rfl lb) mw)
    (mb.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left mw _) _) _))).trans
      (hB u (I u).input.width le_rfl)

end

/-! ### Solving the two types of normalized systems -/

section

local notation "envFor" => equationsWithVariableBounds_aux_env

variable {Ω : Type*} {I : Ω → Center.Data} {r s : Ω → ℕ}

/-- Run Theorem 15.6 on the translated intervals and recover its answer. -/
private theorem equationsWithVariableBounds_aux_box {a : ∀ u, Vec ℤ (I u).n} {N : ∀ u, Mat ℤ (I u).n (s u)}
    (pos : ∀ u, 0 < (I u).n)
    (ha : SP (envFor I) (fun u ↦ .heights (a u)))
    (hn : SP (envFor I) (fun u ↦ .mat (overQ (N u))))
    (hk : SP (envFor I) (fun u ↦ .idx (s u)))
    (hs : ∀ u, Primitive (N u) ∧ RankOrderPromise (N u))
    (hx : ∀ u, (I u).sys.T *ᵥ a u = (I u).sys.b)
    (hz : ∀ u z, (I u).sys.T *ᵥ N u *ᵥ z = 0)
    (hp : ∀ u x, (I u).sys.T *ᵥ x = (I u).sys.b → ∃ z, a u + N u *ᵥ z = x) :
    equationsWithVariableBounds_aux_solver I := by
  have h : SP (envFor I) (fun u ↦ (I u).input) := Run.arg _
  have prep := equationsWithVariableBounds_aux_begin pos
    (equationsWithVariableBounds_aux_query (I := I) (fun _ ↦ rfl) h ha hn hk)
  have size : Time (envFor I).N (fun u ↦ (I u).n + s u + (I u).L.m) := by
    refine (Small.base.add hk.idx_time).mono fun u ↦ ?_
    change _ ≤ (I u).size + s u
    unfold Center.Data.size
    omega
  obtain ⟨q,run⟩ := rankOrderMinorsRestriction
  refine equationsWithVariableBounds_aux_after pos ha hn hk ?_
    (fun u ↦ equationsWithVariableBounds_aux_correct (I u) (a u) (N u) (hx u) (hz u) (hp u))
  refine equationsWithVariableBounds_aux_call prep size ⟨q, fun G _ _ ↦ ?_⟩
  obtain ⟨d,e,solve⟩ := run G
  exact ⟨d,e,1,fun u iso ↦ solve (equationsWithVariableBounds_aux_labels (I u).L (a u) (N u))
    (basisCost (N u) (I u).c) (N u)
    (equationsWithVariableBounds_aux_shift (I u).sys.lower (a u))
    (equationsWithVariableBounds_aux_shift (I u).sys.upper (a u)) iso (hs u).1 (hs u).2⟩

variable {H : ∀ u, Mat ℤ (r u) (I u).n} {J : ∀ u, Fin (r u) → Fin (I u).n}
    {v : ∀ u, Vec ℤ (r u)}
    (pos : ∀ u, 0 < (I u).n)
    (hH : SP (envFor I) (fun u ↦ .mat (overQ (H u))))
    (hv : SP (envFor I) (fun u ↦ .heights (v u)))
    (hJ : SP (envFor I) (fun u ↦ .indices fun j ↦ (J u j).val))
    (det : ∀ u, ((H u).submatrix id (J u)).det ≠ 0)
    (hm : ∀ u, ∃ a, PermittedParameter a ∧ ∀ K, InMinorSet a ((H u).submatrix id K).det)
    (row : ∀ u x, (I u).sys.T *ᵥ x = (I u).sys.b → H u *ᵥ x = v u)
    (ker : ∀ u x, (I u).sys.T *ᵥ x = 0 ↔ H u *ᵥ x = 0)

include pos hH hv hJ det hm row ker

private theorem equationsWithVariableBounds_aux_changed
    (hy : ∀ u, ∃ i j, MinorExchange.alt (H u) (J u) i j) :
    equationsWithVariableBounds_aux_solver I := by
  have arg : SP (envFor I) (fun u ↦ (I u).input) := Run.arg _
  have hn := arg.fst.snd.fst.len
  obtain ⟨P,K,hp,hk,h⟩ := MinorExchange.rightInverse hH hn hJ det hy hm
  let a := fun u ↦ P u *ᵥ v u
  let N := fun u ↦ (1 - P u * H u) * coord (equationsWithVariableBounds_aux_rest (K u))
  have ha : SP (envFor I) (fun u ↦ .heights (a u)) := Run.matrixVecZ (A := P) hp hv
  obtain ⟨hs,hN⟩ := equationsWithVariableBounds_aux_kernelCode hH hp hk
  have span (u) : (Primitive (N u) ∧ RankOrderPromise (N u)) ∧
      (∀ z, (I u).sys.T *ᵥ N u *ᵥ z = 0) ∧
      ∀ x, (I u).sys.T *ᵥ x = (I u).sys.b → ∃ z, a u + N u *ᵥ z = x := by
    obtain ⟨hq,hu,hg⟩ := h u
    have hi : Function.Injective (K u) :=
      injective_of_det (A := P u) (abs_ne_zero.mp (hu.symm ▸ one_ne_zero))
    let e := Equiv.ofBijective _ (equationsWithVariableBounds_aux_split (K u) hi)
    obtain ⟨R,hz,hr,ht,he⟩ := equationsWithVariableBounds_aux_complete e hu hq
    obtain ⟨_,had,hall⟩ := hm u
    refine ⟨equationsWithVariableBounds_aux_minors e hq hz hr ht had hall hg,fun z ↦ (ker u _).mpr ?_, ?_⟩
    · rw [mulVec_mulVec,show H u * N u = 0 from hz, Matrix.zero_mulVec]
    intro x hx
    refine ⟨R *ᵥ x,?_⟩
    unfold a
    rw [← row u x hx, mulVec_mulVec, mulVec_mulVec, ← add_mulVec,
      show P u * H u + N u * R = 1 from he, one_mulVec]
  let C := fun u ↦ (I u).sys.T *ᵥ a u = (I u).sys.b
  have test := (arg.snd.fst.matrixVecZ ha).heightsEq arg.snd.snd.fst
  refine equationsWithVariableBounds_aux_branch (C := C)
    (equationsWithVariableBounds_aux_begin pos (test.integer fun _ ↦ rfl)) ?_ ?_
  · let l := (envFor I).on_lift C
    exact equationsWithVariableBounds_aux_box (Ω := {u // C u}) (I := fun u ↦ I u.1)
      (s := fun u ↦ (equationsWithVariableBounds_aux_free (K u.1)).card) (N := fun u ↦ N u.1) (a := fun u ↦ a u.1)
      (fun u ↦ pos u.1) (ha.pull l) (hN.pull l) (hs.pull l)
      (fun u ↦ (span u.1).1) (fun u ↦ u.2) (fun u ↦ (span u.1).2.1)
      (fun u ↦ (span u.1).2.2)
  refine equationsWithVariableBounds_aux_reject fun u x hx ↦ u.2 ?_
  obtain ⟨z,he⟩ := (span u.1).2.2 x hx
  rw [← he,mulVec_add,(span u.1).2.1,add_zero] at hx
  exact hx

/-- With no exchange to a different nonzero magnitude, the normalized system
is TU. Testing the lifted right-hand side in all the original rows checks both
rational consistency and integrality of the normalized right-hand side. -/
private theorem equationsWithVariableBounds_aux_unchanged
    (hy : ∀ u, ¬∃ i j, MinorExchange.alt (H u) (J u) i j) :
    equationsWithVariableBounds_aux_solver I := by
  have arg : SP (envFor I) (fun u ↦ (I u).input) := Run.arg _
  have hn := arg.fst.snd.fst.len
  let B := fun u ↦ (H u).submatrix id (J u)
  let D := fun u ↦ Lattice.Inverse.ofDet (det u)
  let y := fun u ↦ (D u).solve (v u)
  let a := fun u ↦ coord (J u) *ᵥ y u
  have hB : SP (envFor I) (fun u ↦ .mat (overQ (B u))) := hH.pickColumns hJ
  have sol : ISP (envFor I) (fun u ↦ .heights (y u)) :=
    (hB.integerInverse D).latticeSolve hv (fun _ ↦ rfl)
  have norm (u) : ∃ Y : Mat ℤ (r u) (I u).n, B u * Y = H u ∧ TotallyUnimodular Y := by
    obtain ⟨_,ha,h⟩ := hm u
    exact MinorExchange.normalize ha h (J u) (det u) (hy u)
  choose Y eq tu using norm
  have hY : SP (envFor I) (fun u ↦ .mat (overQ (Y u))) := by
    have inv := hB.invertQ fun u ↦ (D u).rational_ne
    have h : SP (envFor I) (fun u ↦ .mat ((overQ (B u))⁻¹ * overQ (H u))) :=
      hB.len.vec fun _ l hi ↦ (hn.pull l).vector fun _ t hj ↦
        (((inv.pull l).line hi).pull t).dot ((hH.pull (t.trans l)).matrixColumn hj)
    refine h.congr fun u ↦ congrArg Value.mat ?_
    rw [← eq u, castMM, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D u).rational_ne), Matrix.one_mul]
  have forward (u x) (h : (I u).sys.T *ᵥ x = (I u).sys.b) : Y u *ᵥ x = y u := by
    have e : B u *ᵥ Y u *ᵥ x = v u := by rw [mulVec_mulVec, eq, row u x h]
    exact ((D u).solve_mul _).symm.trans (congrArg (D u).solve e)
  have same (u x) (h : Y u *ᵥ x = y u) : (I u).sys.T *ᵥ x = (I u).sys.T *ᵥ a u := by
    rw [← sub_eq_zero, ← mulVec_sub, ker, mulVec_sub, sub_eq_zero]
    have he : H u *ᵥ a u = B u *ᵥ y u := by
      unfold a
      rw [mulVec_mulVec, show H u * coord (J u) = B u from mul_submatrix_one (Equiv.refl _) _ _]
    rw [he, ← eq u, ← mulVec_mulVec, h]
  let C := fun u ↦ (I u).sys.T *ᵥ a u = (I u).sys.b
  have test : ISP (envFor I) (fun u ↦ .bit (decide (C u))) := by
    have insert : SP (envFor I) (fun u ↦ .integerMatrix (coord (J u))) :=
      (MinorExchange.identity hn).pickColumns hJ
    refine sol.share (fun _ ↦ rfl) fun _ l ht ↦ ?_
    have x := (insert.pull l).matrixVecZ ht
    exact (((arg.snd.fst.pull l).matrixVecZ x).heightsEq (arg.snd.snd.fst.pull l)).integer
      (l.silent (fun _ ↦ rfl))
  let T : Ω → Center.Data := fun u ↦ ⟨r u,(I u).n,(I u).L,
    ⟨Y u, y u, (I u).sys.lower, (I u).sys.upper⟩,(I u).c⟩
  have prep : ISP (envFor I) (fun u ↦ (T u).input) :=
    (arg.fst.integer (fun _ ↦ rfl)).pair ((hY.integer (fun _ ↦ rfl)).pair
      (sol.pair (arg.snd.snd.snd.integer (fun _ ↦ rfl))))
  have dim : Time (envFor I).N (fun u ↦ (T u).size) := by
    refine (Small.base.add hJ.len.idx_time).mono fun u ↦ ?_
    change r u + (I u).n + (I u).L.m ≤ (I u).size + r u
    unfold Center.Data.size
    omega
  refine equationsWithVariableBounds_aux_branch (C := C) (equationsWithVariableBounds_aux_begin pos test) ?_ ?_
  · let l := (envFor I).on_lift C
    refine equationsWithVariableBounds_aux_tu (Ω := {u // C u}) (I := fun u ↦ I u.1) (J := fun u ↦ T u.1)
      (equationsWithVariableBounds_aux_begin (fun u ↦ pos u.1) (prep.pull l (fun _ ↦ rfl))) (l.time dim)
      (fun _ ↦ AddEquiv.refl _) (fun u ↦ tu u.1) ?_
    intro u b hb
    have e (x) : (I u.1).sys.T *ᵥ x = (I u.1).sys.b ↔ Y u.1 *ᵥ x = y u.1 :=
      ⟨forward _ _,fun h ↦ (same _ _ h).trans u.2⟩
    have d (x) : (I u.1).sys.T *ᵥ x = 0 ↔ Y u.1 *ᵥ x = 0 := by
      rw [ker, ← eq u.1, ← mulVec_mulVec]
      exact ⟨fun h ↦ Matrix.mulVec_injective_of_det_ne_zero (det u.1)
        (h.trans (mulVec_zero _).symm), fun h ↦ by rw [h,mulVec_zero]⟩
    refine ⟨b,rfl,?_⟩
    cases b <;> simpa only [T, Center.Data.problem, Instance.Correct, Outcome,
      Instance.Feasible, IP.System.Contains, IP.System.Recession, e, d] using hb
  exact equationsWithVariableBounds_aux_reject fun u x h ↦ u.2 ((same u.1 x (forward u.1 x h)).symm.trans h)

end

section

local notation "envFor" => equationsWithVariableBounds_aux_env

/-- Select the rows and then a basis of their columns. For rank zero the
exchange search is empty and the normalized problem has no equations. -/
private theorem equationsWithVariableBounds_aux_positive {Ω : Type*} (I : Ω → Center.Data)
    (pos : ∀ u, 0 < (I u).n)
    (promise : ∀ u, RankOrderPromise (I u).sys.T) : equationsWithVariableBounds_aux_solver I := by
  let A := fun u ↦ (I u).sys.T
  let r := fun u ↦ (overQ (A u)).rank
  let R := fun u ↦ Greedy.order (overQ (A u)) ∅ (rfl : (overQ (A u)).rank = r u)
  let H := fun u ↦ (A u).submatrix (R u) id
  let v := fun u ↦ (I u).sys.b ∘ R u
  have rows (u) := MinorExchange.rows (A := A u) (R u) rfl (Greedy.order_spec _ _ _).2
  have hr (u) : ((overQ (H u))ᵀ).rank = r u := by rw [rank_transpose]; exact (rows u).1
  let J := fun u ↦ Greedy.order (overQ (H u))ᵀ ∅ (hr u)
  have det (u) : ((H u).submatrix id (J u)).det ≠ 0 := by
    have h : LinearIndependent ℚ ((overQ ((H u).submatrix id (J u)))ᵀ).row :=
      (Greedy.order_spec _ _ (hr u)).2
    have t := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp h))
    rwa [det_transpose, ← Lattice.Inverse.detCast, ne_eq, Int.cast_eq_zero] at t
  have hm (u) : ∃ a, PermittedParameter a ∧ ∀ K, InMinorSet a ((H u).submatrix id K).det := by
    obtain ⟨a,ha,h⟩ := promise u
    exact ⟨a,ha,fun K ↦ h (R u) K⟩
  have row (u x) (h : (I u).sys.T *ᵥ x = (I u).sys.b) : H u *ᵥ x = v u :=
    funext fun i ↦ congrFun h (R u i)
  have arg : SP (envFor I) (fun u ↦ (I u).input) := Run.arg _
  have hA : SP (envFor I) (fun u ↦ .mat (overQ (A u))) := arg.snd.fst
  have hn := arg.fst.snd.fst.len
  have hR : SP (envFor I) (fun u ↦ .indices fun i ↦ (R u i).val) :=
    hA.greedyOrder hA.len.empty fun _ ↦ rfl
  have hH : SP (envFor I) (fun u ↦ .mat (overQ (H u))) := hA.pickRows hR
  have hv : SP (envFor I) (fun u ↦ .heights (v u)) :=
    hR.len.vector fun _ l hi ↦ (arg.snd.snd.fst.pull l).entry ((hR.pull l).indexAt hi)
  have tr : SP (envFor I) (fun u ↦ .mat (overQ (H u))ᵀ) :=
    hn.vec fun _ l hi ↦ (hH.pull l).matrixColumn hi
  have hJ := tr.greedyOrder hn.empty hr
  let C := fun u ↦ ∃ i j, MinorExchange.alt (H u) (J u) i j
  have test : SP (envFor I) (fun u ↦ .bit (decide (C u))) :=
    hJ.len.any (R := fun u i ↦ ∃ j, MinorExchange.alt (H u) (J u) i j) fun _ l hi ↦
      (hn.pull l).any fun _ t hj ↦
        MinorExchange.test (hH.pull (t.trans l)) (hJ.pull (t.trans l)) (hi.pull t) hj
  refine equationsWithVariableBounds_aux_branch (C := C)
    (equationsWithVariableBounds_aux_begin pos (test.integer fun _ ↦ rfl)) ?_ ?_
  · let l := (envFor I).on_lift C
    exact equationsWithVariableBounds_aux_changed (Ω := {u // C u}) (I := fun u ↦ I u.1)
      (H := fun u ↦ H u.1) (J := fun u ↦ J u.1) (v := fun u ↦ v u.1)
      (fun u ↦ pos u.1) (hH.pull l) (hv.pull l) (hJ.pull l)
      (fun u ↦ det u.1) (fun u ↦ hm u.1) (fun u ↦ row u.1) (fun u ↦ (rows u.1).2)
      (fun u ↦ u.2)
  let l := (envFor I).on_lift fun u ↦ ¬C u
  exact equationsWithVariableBounds_aux_unchanged (Ω := {u // ¬ C u}) (I := fun u ↦ I u.1)
    (H := fun u ↦ H u.1) (J := fun u ↦ J u.1) (v := fun u ↦ v u.1)
    (fun u ↦ pos u.1) (hH.pull l) (hv.pull l) (hJ.pull l)
    (fun u ↦ det u.1) (fun u ↦ hm u.1) (fun u ↦ row u.1) (fun u ↦ (rows u.1).2)
    (fun u ↦ u.2)

end

/-- Corollary 15.7 (Equations with variable bounds).
For fixed G, solve Ax = b with integral b and variable intervals in deterministic strongly
polynomial time under the rank-order restriction alone, without a gcd assumption or a supplied
parameter. -/
theorem equationsWithVariableBounds :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : Center.Data, (I.L.G ≃+ G) →
        -- This is (1.1) with the rank-order promise on A in place of total unimodularity.
        RankOrderPromise I.sys.T → Solves q d e I.size I.input I.problem.Correct := by
  let Ω := {I : Center.Data // RankOrderPromise I.sys.T}
  let I : Ω → Center.Data := Subtype.val
  have arg : Act (equationsWithVariableBounds_aux_env I) (fun u ↦ (I u).input) := Act.arg _ rfl
  have h : equationsWithVariableBounds_aux_solver I := by
    refine equationsWithVariableBounds_aux_branch (C := fun u ↦ (I u).n = 0) arg.fst.snd.fst.len.empty ?_ ?_
    · let U := {u : Ω // (I u).n = 0}
      let J : U → Center.Data := fun u ↦ I u.1
      have tu (u) : TotallyUnimodular (J u).sys.T := by
        intro k f g _ _
        cases k with
        | zero => exact ⟨1,by simp⟩
        | succ k =>
          have ht : (J u).n = 0 := u.2
          have := (g 0).isLt
          omega
      exact equationsWithVariableBounds_aux_tu (I := J) (J := J) (Act.arg _ rfl) Small.base
        (fun _ ↦ AddEquiv.refl _) tu (fun _ b hb ↦ ⟨b,rfl,hb⟩)
    exact equationsWithVariableBounds_aux_positive _ (fun u ↦ Nat.pos_of_ne_zero u.2) (fun u ↦ u.1.2)
  obtain ⟨q,hq⟩ := h
  refine ⟨q,fun G _ _ ↦ ?_⟩
  obtain ⟨d,e,run⟩ := hq G
  exact ⟨d,e,fun X iso hX ↦ run ⟨X,hX⟩ iso⟩

end GroupConstrainedIP
end GroupOptimization
