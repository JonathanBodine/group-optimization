import GeneralDeltaIP.Paper2.BareissCost
import GeneralDeltaChallenges.Paper2BareissRank

/-! # The fraction-free invariant

Complete the chosen columns with the unexchanged identity columns in
the original row slots. This is a proof object only. Cramer's rule for
one column replacement supplies the next pivot determinant. Multiplying
the raw numerator block by the new basis gives exact divisibility and
the new adjugate in a single identity.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix Finset

variable {p q n : ℕ} {h : p ≤ q} {M : Grid p q} {T : Tableau p q}
  {i : Fin p} {j : Fin q}

def basis (h : p ≤ q) (M : Grid p q) (T : Tableau p q) : Grid p p :=
  Matrix.of fun a b ↦ if b ∈ T.R then M a (slot h T b) else (1 : Grid p p) a b

def parity (neg : Bool) : ℤ := if neg then -1 else 1

structure Invariant (h : p ≤ q) (M : Grid p q) (T : Tableau p q) : Prop where
  det : T.d = (basis h M T).det
  nz : T.d ≠ 0
  adj : T.U = (basis h M T).adjugate
  block : T.B = T.U * M
  sign : parity T.neg = (T.σ.sign : ℤ)

theorem inv_initial (h : p ≤ q) (M : Grid p q) : Invariant h M (initial M 1 1) := by
  have e : basis h M (initial M 1 1) = 1 := by
    ext
    simp [basis,initial]
  constructor <;> first | simp only [e]; simp [initial] | simp [initial,parity]

theorem slot_inj (h : p ≤ q) (T : Tableau p q) : Function.Injective (slot h T) :=
  T.σ.injective.comp (Fin.castLE_injective h)

namespace Invariant

theorem left (a : Invariant h M T) : T.U * basis h M T = T.d • 1 := by
  rw [a.adj,Matrix.adjugate_mul,a.det]

theorem used (a : Invariant h M T) {b : Fin p} (hb : b ∈ T.R) (k : Fin p) :
    T.B k (slot h T b) = (T.d • (1 : Grid p p)) k b := by
  rw [a.block,← a.left]
  simp [Matrix.mul_apply,basis,hb]

theorem unused (a : Invariant h M T) {b : Fin p} (hb : b ∉ T.R) (k : Fin p) :
    T.U k b = (T.d • (1 : Grid p p)) k b := by
  calc
    _ = (T.U * 1) k b := by rw [Matrix.mul_one]
    _ = (T.U * basis h M T) k b := by simp [Matrix.mul_apply,basis,hb]
    _ = _ := by rw [a.left]

theorem fresh (a : Invariant h M T) (f : Found T.B T.R (i,j)) {b : Fin p} (hb : b ∈ T.R) :
    slot h T b ≠ j := by
  rintro rfl
  have ne : i ≠ b := fun e ↦ f.1 (e.symm ▸ hb)
  exact f.2 (by simp [a.used hb,ne])

theorem exchange (a : Invariant h M T) (f : Found T.B T.R (i,j)) :
    basis h M (pivot h T i j).val = (basis h M T).updateCol i (M.col j) := by
  ext x y
  rw [Matrix.updateCol_apply]
  change (if y ∈ insert i T.R then M x ((Equiv.swap (slot h T i) j * T.σ) (Fin.castLE h y))
    else (1 : Grid p p) x y) = _
  rw [Equiv.Perm.mul_apply]
  by_cases e : y = i
  · subst y
    simp [slot]
  simp only [ite_eq_right e,mem_insert,or_iff_right e]
  by_cases hy : y ∈ T.R
  · rw [ite_eq_left hy]
    change M x ((Equiv.swap (slot h T i) j) (slot h T y)) = _
    rw [Equiv.swap_apply_of_ne_of_ne ((slot_inj h T).ne e) (a.fresh f hy)]
    simp [basis,hy]
  simp [basis,hy]

theorem det_next (a : Invariant h M T) (f : Found T.B T.R (i,j)) :
    (basis h M (pivot h T i j).val).det = T.B i j := by
  rw [a.exchange f,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← a.adj,a.block]
  rfl

end Invariant

/-- The raw block uses a factor of the old determinant on the row that
is simply copied by the actual algorithm. -/
def raw (T : Tableau p q) (i : Fin p) (j : Fin q) (A : Grid p n) : Grid p n :=
  Matrix.of fun a b ↦ if a = i then T.d * A i b
    else T.B i j * A a b - T.B a j * A i b

theorem raw_mul (T : Tableau p q) (i : Fin p) (j : Fin q) (A : Grid p p) (C : Grid p n) :
    raw T i j (A * C) = raw T i j A * C := by
  ext x y
  by_cases hx : x = i <;>
    simp [raw,hx,Matrix.mul_apply,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,mul_assoc]

theorem Invariant.raw_identity (a : Invariant h M T) (f : Found T.B T.R (i,j)) :
    raw T i j T.U * basis h M (pivot h T i j).val = (T.d * T.B i j) • 1 := by
  have col : T.U *ᵥ M.col j = T.B.col j := by rw [a.block]; rfl
  rw [← raw_mul,a.exchange f,Matrix.mul_updateCol,a.left,col]
  ext x y
  simp only [raw, Matrix.of_apply, Matrix.updateCol_apply, Matrix.col_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hx : x = i
  · subst x
    by_cases hy : y = i <;> simp [hy,Ne.symm]
  by_cases hy : y = i
  · subst y
    simp [hx,mul_comm]
  by_cases he : x = y <;> simp [hx,hy,he,Ne.symm hy,mul_comm]

theorem Invariant.raw_adj (a : Invariant h M T) (f : Found T.B T.R (i,j)) :
    raw T i j T.U = T.d • (basis h M (pivot h T i j).val).adjugate := by
  have e := congrArg (fun X : Grid p p ↦ X * (basis h M (pivot h T i j).val).adjugate)
    (a.raw_identity f)
  rw [Matrix.mul_assoc,Matrix.mul_adjugate,a.det_next f,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul,mul_comm T.d,mul_smul] at e
  ext x y
  exact mul_left_cancel₀ (show T.B i j ≠ 0 from f.2)
    (congrArg (fun X : Grid p p ↦ X x y) e)

theorem Invariant.raw_block (a : Invariant h M T) (f : Found T.B T.R (i,j)) :
    raw T i j T.B = T.d • ((basis h M (pivot h T i j).val).adjugate * M) := by
  rw [a.block,raw_mul,a.raw_adj f,Matrix.smul_mul]

theorem update_eq {A C : Grid p n} (hn : T.d ≠ 0) (e : raw T i j A = T.d • C) :
    (Run.dense (cell T i j A)).val = C := by
  ext x y
  have eq := congrArg (fun X : Grid p n ↦ X x y) e
  change (if x = i then T.d * A i y else T.B i j * A x y - T.B x j * A i y) = T.d * C x y at eq
  rw [Run.dense_val,cell]
  by_cases hx : x = i
  · rw [ite_eq_left hx] at eq ⊢
    exact mul_left_cancel₀ hn eq
  rw [ite_eq_right hx] at eq ⊢
  change (T.B i j * A x y - T.B x j * A i y) / T.d = _
  rw [eq,Int.mul_ediv_cancel_left _ hn]

theorem Invariant.step (a : Invariant h M T) (f : Found T.B T.R (i,j)) :
    Invariant h M (pivot h T i j).val := by
  refine ⟨(a.det_next f).symm,f.2,update_eq a.nz (a.raw_adj f),?_,?_⟩
  · change (Run.dense (cell T i j T.B)).val = (Run.dense (cell T i j T.U)).val * M
    rw [update_eq a.nz (a.raw_adj f),update_eq a.nz (a.raw_block f)]
  · change parity (if slot h T i = j then T.neg else !T.neg) =
      (Equiv.Perm.sign (Equiv.swap (slot h T i) j * T.σ) : ℤ)
    rw [map_mul,Equiv.Perm.sign_swap']
    by_cases he : slot h T i = j
    · simp [he,a.sign]
    rw [ite_eq_right he,ite_eq_right he,Units.val_mul,← a.sign]
    cases T.neg <;> simp [parity]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
