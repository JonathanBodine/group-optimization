import GeneralDeltaChallenges.PanelChart
import GeneralDeltaIP.PortReaderCode.Solve

/-! Greedy lifts on a totally unimodular matrix. The number of rows need
not be bounded, since only an independent set contributes to the lift. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open GroupSFM GroupSFM.Machine IP
open private selector right transfer from GeneralDeltaIP.PortReaderCode.Solve
open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

variable {r m : ℕ}

theorem bound_mul {B : Matrix (Fin m) (Fin r) ℤ} {D : Matrix (Fin r) (Fin n) ℤ}
    {b d : ℕ} (hb : ∀ i j, |B i j| ≤ (b : ℤ)) (hd : ∀ i j, |D i j| ≤ (d : ℤ))
    (i : Fin m) (j : Fin n) : |(B * D) i j| ≤ ((r * (b*d) : ℕ) : ℤ) := by
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin r, (b : ℤ) * d := Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hb i k) (hd k j) (abs_nonneg _) (by positivity)
    _ = _ := by simp

private theorem adjSmall {H : Matrix (Fin r) (Fin r) ℤ} (tu : H.IsTotallyUnimodular)
    (i j : Fin r) : |H.adjugate i j| ≤ 1 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
    simp only [abs_neg,abs_one,one_pow,one_mul]
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin r) j.succAbove i.succAbove
    rw [← hs]
    cases s <;> decide

variable {H : Matrix (Fin r) (Fin n) ℤ}

def lift (full : LinearIndependent ℚ (overQ H).row) :=
  selector (Normal.cols full) * IP.Lattice.numerator (Normal.block full)

theorem rightLift (full : LinearIndependent ℚ (overQ H).row) (tu : H.IsTotallyUnimodular) :
    H * lift full = 1 := right full tu

private theorem smallLift (full : LinearIndependent ℚ (overQ H).row)
    (tu : H.IsTotallyUnimodular) (i : Fin n) (j : Fin r) :
    |lift full i j| ≤ (r : ℤ) := by
  have sel (u v) : |selector (Normal.cols full) u v| ≤ ((1 : ℕ) : ℤ) := by
    simp [selector, Matrix.one_apply]
    split <;> simp
  have num (u v) : |IP.Lattice.numerator (Normal.block full) u v| ≤ ((1 : ℕ) : ℤ) := by
    have h : (Normal.block full).IsTotallyUnimodular := tu.submatrix _ _
    rw [IP.Lattice.numerator,Matrix.smul_apply,smul_eq_mul,abs_mul]
    rw [← Int.natCast_natAbs,Int.natAbs_sign_of_ne_zero (Normal.nonsingular full)]
    simpa using adjSmall h u v
  simpa [lift] using bound_mul sel num i j

def revise (H : Matrix (Fin r) (Fin n) ℤ) (X : Matrix (Fin n) (Fin m) ℤ) :=
  lift (sameRows H).1 * (independent H * X)

theorem preserve (tu : H.IsTotallyUnimodular) (X : Matrix (Fin n) (Fin m) ℤ) :
    H * revise H X = H * X := by
  ext i j
  have eq : independent H * revise H X = independent H * X := by
    erw [revise,← Matrix.mul_assoc,rightLift (H := independent H) _ (tu.submatrix _ _),Matrix.one_mul]
  apply congrFun (transfer (H := H) (x := (revise H X).col j) (y := X.col j) ?_) i
  rw [← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,eq]

theorem smallRevise (tu : H.IsTotallyUnimodular) {X : Matrix (Fin n) (Fin m) ℤ}
    (bound : ∀ i j, |(H * X) i j| ≤ 2) (i j) :
    |revise H X i j| ≤ ((n * (n * 2) : ℕ) : ℤ) := by
  have rank : (overQ H).rank ≤ n := by simpa using (overQ H).rank_le_card_width
  have h : ∀ i j, |(independent H * X) i j| ≤ ((2 : ℕ) : ℤ) :=
    fun i j ↦ bound (Greedy.order (overQ H) ∅ rfl i) j
  apply (bound_mul (smallLift (sameRows H).1 (tu.submatrix _ _)) h i j).trans
  exact_mod_cast Nat.mul_le_mul rank (Nat.mul_le_mul_right 2 rank)

variable {Ω : Type} {E : Env Ω} {a b c : Ω → ℕ}

theorem prodCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    {D : ∀ i, Matrix (Fin (b i)) (Fin (c i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (B i))) (other : SP E (fun i ↦ .integerMatrix (D i)))
    (size : SP E (fun i ↦ .idx (c i))) :
    SP E (fun i ↦ .integerMatrix (B i * D i)) := by
  have d : SP E (fun i ↦ .mat (overQ (B i))) := data
  have e : SP E (fun i ↦ .mat (overQ (D i))) := other
  exact (d.matrixMul e size).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

theorem liftCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    (size : SP E (fun i ↦ .idx (b i))) (data : SP E (fun i ↦ .integerMatrix (B i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (B i)).row) :
    SP E (fun i ↦ .integerMatrix (lift (full i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  have tr := mat.transposed size
  have ids := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have sel : SP E (fun i ↦ .mat (overQ (selector (Normal.cols (full i))))) := by
    refine (size.identityMatrix.pickColumns ids).congr fun i ↦ congrArg Value.mat ?_
    ext a b
    simp [selector,Normal.cols,overQ,Matrix.one_apply]
  have block : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := mat.pickColumns ids
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Normal.nonsingular (full i)))
  exact prodCode sel inv.snd block.len

theorem reviseCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    {X : ∀ i, Matrix (Fin (b i)) (Fin (c i)) ℤ}
    (size : SP E (fun i ↦ .idx (b i))) (cols : SP E (fun i ↦ .idx (c i)))
    (data : SP E (fun i ↦ .integerMatrix (B i))) (other : SP E (fun i ↦ .integerMatrix (X i))) :
    SP E (fun i ↦ .integerMatrix (revise (B i) (X i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have h : SP E (fun i ↦ .integerMatrix (independent (B i))) := mat.pickRows ids
  exact prodCode (liftCode size h (fun i ↦ (sameRows _).1)) (prodCode h other cols) cols

end GroupOptimization.GeneralDeltaIP.Terminals.PanelProof
