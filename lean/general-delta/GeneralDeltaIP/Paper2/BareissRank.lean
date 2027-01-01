import GeneralDeltaIP.Paper2.BareissHeight

/-! # Rank, extracted pivot minor, and the square outputs -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix Finset

variable {p q n : ℕ} {h : p ≤ q} {M : Grid p q} {T : Tableau p q}

theorem cast_det_ne {A : Grid p p} (a : A.det ≠ 0) :
    (A.map (Int.castRingHom ℚ)).det ≠ 0 := by
  change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  simpa using a

def stopped (T : Tableau p q) : Prop := ∀ i j, i ∉ T.R → T.B i j = 0

/-- The nonpivot rows are zero. Factor through the remaining row slots. -/
theorem rank_upper (a : Invariant h M T) (s : stopped T) :
    (M.map (Int.castRingHom ℚ)).rank ≤ T.R.card := by
  let E : Matrix (Fin p) ↥T.R ℤ := Matrix.of fun i k ↦ if k.val = i then 1 else 0
  have e : T.B = E * T.B.submatrix Subtype.val id := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ T.R
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : ↥T.R)]
      · simp [E]
      · intro b _ hb
        have ne : b.val ≠ i := fun e ↦ hb (Subtype.ext e)
        simp [E,ne]
      · simp
    rw [s i j hi]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have ne : b.val ≠ i := fun e ↦ hi (e ▸ b.property)
    simp [E,ne]
  have nz : T.U.det ≠ 0 := by
    rw [a.adj,Matrix.det_adjugate,← a.det]
    exact pow_ne_zero _ a.nz
  rw [← Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (cast_det_ne nz),← Matrix.map_mul,
    ← a.block,e,Matrix.map_mul]
  exact (rank_mul_le_left ..).trans
    (by simpa using (E.map (Int.castRingHom ℚ)).rank_le_card_width)

/-- Restricting the product to selected rows and columns loses no summands:
the other columns of the adjugate are scaled coordinate vectors. -/
theorem minor_product (a : Invariant h M T) :
    let e := T.R.orderEmbOfFin rfl
    T.U.submatrix e e * M.submatrix e (slot h T ∘ e) = T.d • 1 := by
  let e := T.R.orderEmbOfFin rfl
  have image : univ.image e = T.R := by
    ext b
    have m : b ∈ Set.range e ↔ b ∈ T.R := by
      rw [show Set.range e = (T.R : Set (Fin p)) from T.R.range_orderEmbOfFin rfl]
      rfl
    simpa [Set.mem_range] using m
  change T.U.submatrix e e * M.submatrix e (slot h T ∘ e) = T.d • 1
  ext i j
  rw [Matrix.mul_apply]
  let w := fun b ↦ T.U (e i) b * M b (slot h T (e j))
  calc
    _ = ∑ b ∈ T.R, w b := by
      exact (sum_image (f := w) (s := univ) e.injective.injOn).symm.trans
        (congrArg (fun X ↦ ∑ b ∈ X, w b) image)
    _ = ∑ b, w b := by
      refine sum_subset (subset_univ _) fun b _ hb ↦ ?_
      have ne : e i ≠ b := fun eq ↦ hb (eq ▸ T.R.orderEmbOfFin_mem rfl i)
      simp [w,a.unused hb,ne]
    _ = T.B (e i) (slot h T (e j)) := by rw [a.block]; rfl
    _ = _ := by
      have hj : e j ∈ T.R := T.R.orderEmbOfFin_mem rfl j
      rw [a.used hj]
      simp only [Matrix.smul_apply,Matrix.one_apply,e.injective.eq_iff]

theorem minor_nz (a : Invariant h M T) :
    let e := T.R.orderEmbOfFin rfl
    (M.submatrix e (slot h T ∘ e)).det ≠ 0 := by
  have d := congrArg Matrix.det (minor_product a)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at d
  exact right_ne_zero_of_mul (d.symm ▸ pow_ne_zero _ a.nz)

theorem rank_eq (a : Invariant h M T) (s : stopped T) :
    T.R.card = (M.map (Int.castRingHom ℚ)).rank := by
  apply le_antisymm _ (rank_upper a s)
  let e := T.R.orderEmbOfFin rfl
  have le := (M.map (Int.castRingHom ℚ)).rank_submatrix_le e (slot h T ∘ e)
  rw [Matrix.submatrix_map,Matrix.rank_of_det_ne_zero (cast_det_ne (minor_nz a)),
    Fintype.card_fin] at le
  exact le

theorem report_some (a : Invariant h M T) (s : stopped T) : (report h (some T)).val.spec M :=
  ⟨rank_eq a s,(T.R.orderEmbOfFin rfl).injective,
    (slot_inj h T).comp (T.R.orderEmbOfFin rfl).injective,minor_nz a⟩

theorem report_none (h : p ≤ q) : (report h none).val.spec 0 := by
  change Indices.spec (0 : Grid p q) ⟨0,Fin.elim0,Fin.elim0⟩
  refine ⟨?_,Function.injective_of_subsingleton _,Function.injective_of_subsingleton _,?_⟩
  · change 0 = ((0 : Grid p q).map (Int.castRingHom ℚ)).rank
    simp
  change Matrix.det (n := Fin 0) _ ≠ (0 : ℤ)
  simp

theorem Indices.spec_flip {x : Indices q p} (a : x.spec Mᵀ) :
    Indices.spec M ⟨x.r,x.col,x.row⟩ := by
  refine ⟨?_,a.2.2.1,a.2.1,?_⟩
  · exact a.1.trans (Matrix.rank_transpose _)
  · have hz := a.2.2.2
    rwa [← Matrix.transpose_submatrix,Matrix.det_transpose] at hz

theorem correctSign_val (b : Bool) (x : ℤ) : (correctSign b 0 x).val = parity b * x := by
  cases b <;> simp [correctSign,Run.seq,Run.load,Run.sub,Run.binary,parity]

theorem parity_sq (b : Bool) : parity b * parity b = 1 := by
  cases b <;> simp [parity]

section Square

variable {A : Grid n n} {S : Tableau n n}

theorem basis_perm (a : Invariant le_rfl A S) (s : stopped S) (hn : A.det ≠ 0) :
    basis le_rfl A S = A.submatrix id S.σ := by
  have card := rank_eq a s
  rw [Matrix.rank_of_det_ne_zero (cast_det_ne hn)] at card
  have full := S.R.eq_univ_of_card card
  ext i j
  simp [basis,full,slot]

theorem det_correct (a : Invariant le_rfl A S) (s : stopped S) (hn : A.det ≠ 0) :
    (recover 0 S).val.1 = A.det := by
  change (correctSign S.neg 0 S.d).val = _
  rw [correctSign_val,a.det,basis_perm a s hn,Matrix.det_permute',Int.cast_id,← a.sign,
    ← mul_assoc,parity_sq,one_mul]

theorem recovered_matrix (S : Tableau n n) :
    (recover 0 S).val.2 = parity S.neg • S.U.submatrix S.σ.symm id := by
  ext i j
  exact correctSign_val _ _

theorem recovered_inverse (a : Invariant le_rfl A S) (s : stopped S) (hn : A.det ≠ 0) :
    A * (recover 0 S).val.2 = A.det • 1 := by
  have prod : A * S.U.submatrix S.σ.symm id = basis le_rfl A S * S.U := by
    rw [basis_perm a s hn]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    simpa using Equiv.sum_comp S.σ (fun k ↦ A i k * S.U (S.σ.symm k) j)
  have eq := det_correct a s hn
  change (correctSign S.neg 0 S.d).val = _ at eq
  rw [correctSign_val] at eq
  rw [recovered_matrix,Matrix.mul_smul,prod,a.adj,Matrix.mul_adjugate,← a.det,
    smul_smul,eq]

theorem recover_correct (a : Invariant le_rfl A S) (s : stopped S) (hn : A.det ≠ 0) :
    (recover 0 S).val.1 = A.det ∧ (recover 0 S).val.2 = A.adjugate ∧
      A * (recover 0 S).val.2 = A.det • 1 := by
  have e := recovered_inverse a s hn
  refine ⟨det_correct a s hn,?_,e⟩
  have w := congrArg (fun X : Grid n n ↦ A.adjugate * X) e
  rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one] at w
  ext i j
  exact mul_left_cancel₀ hn (congrArg (fun X : Grid n n ↦ X i j) w)

end Square

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
