import GeneralDeltaChallenges.Paper2BareissHNF
import GeneralDeltaIP.Paper2.BareissRank
import GeneralDeltaIP.Lattice.Minors

/-! # Column operations and the integral splitting supplied by primitivity -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

open Matrix Finset

variable {r n : ℕ} {Q : Grid r n} {S : State r n} {p j : Fin n} {op : Op n}

theorem rank_full (a : Cap.content Q = 1) :
    (Q.map (Int.castRingHom ℚ)).rank = r := by
  have ne : ∃ f, Cap.magnitude Q f ≠ 0 := by
    by_contra! z
    have e : Cap.content Q = 0 := Finset.gcd_eq_zero_iff.mpr (fun f _ ↦ z f)
    omega
  obtain ⟨f,hf⟩ := ne
  have nz : (Q.submatrix id f).det ≠ 0 := Int.natAbs_ne_zero.mp hf
  apply le_antisymm (by simpa using (Q.map (Int.castRingHom ℚ)).rank_le_card_height)
  have le := (Q.map (Int.castRingHom ℚ)).rank_submatrix_le id f
  rw [Matrix.submatrix_map,Matrix.rank_of_det_ne_zero (cast_det_ne nz),Fintype.card_fin] at le
  exact le

/-- Use the existing integer row-lattice factorization on the transpose.
The splitting is only used in the proof, never computed by the algorithm. -/
theorem split_primitive (a : Cap.content Q = 1) : ∃ L : Grid n r, Q * L = 1 := by
  have rank : (Qᵀ.map (Int.castRingHom ℚ)).rank = r :=
    (Matrix.rank_transpose _).trans (rank_full a)
  obtain ⟨F⟩ := Lattice.exists_factorization Qᵀ rank
  have unit : IsUnit F.J.det := by
    rw [Int.isUnit_iff_natAbs_eq,F.det_eq_content,Matrix.transpose_transpose,a]
  refine ⟨(F.J⁻¹ * F.L)ᵀ,?_⟩
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,← F.recoverBasis,
    Matrix.nonsing_inv_mul _ unit,Matrix.transpose_one]

theorem primitive_nonzero (a : Cap.content Q = 1) (hr : 1 ≤ r) : Q ≠ 0 := by
  obtain ⟨L,hL⟩ := split_primitive a
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  intro e
  rw [e,Matrix.zero_mul] at hL
  exact zero_ne_one hL

def applyRows (op : Op n) (A : Grid r n) : Grid r n :=
  Matrix.of fun i j ↦ (op (A.row i) j).val

def ColumnOp (op : Op n) : Prop :=
  ∀ {m : ℕ} (A : Grid m n) (B : Grid n n), A * applyRows op B = applyRows op (A * B)

def Reversible (op : Op n) : Prop := ColumnOp op ∧ IsUnit (applyRows op (1 : Grid n n))

theorem reversible_of_inverse {undo : Op n} (f : ColumnOp op) (g : ColumnOp undo)
    (inv : ∀ B : Grid n n, applyRows undo (applyRows op B) = B) : Reversible op := by
  refine ⟨f,IsUnit.of_mul_eq_one (applyRows undo (1 : Grid n n)) ?_⟩
  rw [g,Matrix.mul_one,inv]

@[simp] theorem negate_val (v : Fin n → ℤ) (p k : Fin n) :
    (negate 0 p v k).val = if k = p then -v p else v k := by
  by_cases e : k = p <;> simp [negate,e,Run.seq,Run.sub,Run.load,Run.binary]

@[simp] theorem exchange_val (v : Fin n → ℤ) (p j k : Fin n) (q : ℤ) :
    (exchange p j q v k).val = if k = p then v j else if k = j then v p - v j*q else v k := by
  by_cases e : k = p
  · simp [exchange,e,Run.seq,Run.load]
  simp only [exchange,ite_eq_right e]
  by_cases d : k = j <;> simp [d,Run.seq,Run.mul,Run.load,Run.sub,Run.binary]

@[simp] theorem shear_val (v : Fin n → ℤ) (p k : Fin n) (c : Fin n → ℤ) :
    (shear p c v k).val = if k = p then v p else v k - v p*c k := by
  by_cases e : k = p <;> simp [shear,e,Run.seq,Run.load,Run.mul,Run.sub,Run.binary]

@[simp] theorem applyRows_entry (op : Op n) (A : Grid r n) (i : Fin r) (k : Fin n) :
    applyRows op A i k = (op (A.row i) k).val := rfl

theorem col_negate (p : Fin n) : ColumnOp (negate 0 p) := by
  intro m A B
  ext i k
  by_cases e : k = p <;> simp [e,Matrix.mul_apply]

theorem col_exchange (p j : Fin n) (q : ℤ) : ColumnOp (exchange p j q) := by
  intro m A B
  ext i k
  by_cases e : k = p
  · simp [e,Matrix.mul_apply]
  by_cases d : k = j <;>
    simp [e,d,Matrix.mul_apply,mul_sub,mul_assoc,Finset.sum_sub_distrib,Finset.sum_mul]

theorem col_shear (p : Fin n) (c : Fin n → ℤ) : ColumnOp (shear p c) := by
  intro m A B
  ext i k
  by_cases e : k = p <;>
    simp [e,Matrix.mul_apply,mul_sub,mul_assoc,Finset.sum_sub_distrib,Finset.sum_mul]

theorem rev_negate (p : Fin n) : Reversible (negate 0 p) := by
  apply reversible_of_inverse (col_negate p) (col_negate p)
  intro B
  ext i k
  by_cases e : k = p <;> simp [e]

theorem rev_exchange (ne : j ≠ p) (q : ℤ) : Reversible (exchange p j q) := by
  apply reversible_of_inverse (col_exchange p j q) (col_exchange j p (-q))
  intro B
  ext i k
  by_cases e : k = p
  · subst k
    simp [ne.symm,ne]
  by_cases d : k = j <;> simp [e,d]

theorem rev_shear (p : Fin n) (c : Fin n → ℤ) : Reversible (shear p c) := by
  apply reversible_of_inverse (col_shear p c) (col_shear p (-c))
  intro B
  ext i k
  by_cases e : k = p <;> simp [e]

structure Valid (Q : Grid r n) (S : State r n) : Prop where
  prod : Q * S.U = S.A
  unit : IsUnit S.U

theorem Valid.split (a : Valid Q S) (prim : Cap.content Q = 1) : ∃ L : Grid n r, S.A * L = 1 := by
  obtain ⟨R,hR⟩ := split_primitive prim
  obtain ⟨V,hV⟩ := a.unit.exists_right_inv
  exact ⟨V * R,by rw [← a.prod,Matrix.mul_assoc,← Matrix.mul_assoc S.U,hV,Matrix.one_mul,hR]⟩

theorem Valid.step (a : Valid Q S) (f : Reversible op) : Valid Q (change op S).val := by
  constructor
  · change Q * applyRows op S.U = applyRows op S.A
    rw [f.1,a.prod]
  change IsUnit (applyRows op S.U)
  have e : S.U * applyRows op 1 = applyRows op S.U := by rw [f.1,Matrix.mul_one]
  exact e ▸ a.unit.mul f.2

/-- Rows with index at least t are already finalized. -/
structure Done (Q : Grid r n) (S : State r n) (t : ℕ) : Prop extends Valid Q S where
  rows : ∀ k : Fin r, t ≤ k.val → ∀ j, S.A k j = target r n k j

theorem Done.step {t : ℕ} (a : Done Q S t) (f : Reversible op)
    (fix : ∀ k : Fin r, t ≤ k.val → ∀ j, (op ((target r n).row k) j).val = target r n k j) :
    Done Q (change op S).val t := by
  refine ⟨a.toValid.step f,fun k hk j ↦ ?_⟩
  have e : S.A.row k = (target r n).row k := funext (a.rows k hk)
  change (op (S.A.row k) j).val = _
  rw [e,fix k hk]

theorem target_zero {i k : Fin r} {h : r ≤ n} (hk : i.val+1 ≤ k.val)
    (hj : j ≤ place h i) : target r n k j = 0 := by
  have lt : j.val < n-r+k.val := by
    change j.val ≤ n-r+i.val at hj
    omega
  simp [target,lt.ne]

theorem Done.negate {i : Fin r} {h : r ≤ n} (a : Done Q S (i.val+1))
    (hj : j ≤ place h i) : Done Q (change (negate 0 j) S).val (i.val+1) := by
  apply a.step (rev_negate j)
  intro k hk b
  by_cases e : b = j
  · subst b
    simp [target_zero hk hj]
  simp [e]

theorem Done.exchange {i : Fin r} {h : r ≤ n} (a : Done Q S (i.val+1))
    (hj : j < place h i) (q : ℤ) :
    Done Q (change (exchange (place h i) j q) S).val (i.val+1) := by
  apply a.step (rev_exchange hj.ne q)
  intro k hk b
  have x := target_zero hk hj.le
  have y := target_zero (i := i) (h := h) hk le_rfl
  by_cases e : b = place h i
  · subst b
    simp [x,y]
  by_cases d : b = j <;> simp [d,e,x,y]

theorem Done.shear {i : Fin r} (a : Done Q S (i.val+1))
    (h : r ≤ n) (c : Fin n → ℤ) :
    Done Q (change (shear (place h i) c) S).val (i.val+1) := by
  apply a.step (rev_shear _ c)
  intro k hk b
  have y := target_zero (i := i) (h := h) hk le_rfl
  by_cases e : b = place h i <;> simp [e,y]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
