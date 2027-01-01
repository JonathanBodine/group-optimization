import GeneralDeltaIP.Paper3.PhysicalData
import GeneralDeltaIP.BinaryAffine.Results
import GeneralDeltaIP.BinaryAdvance.Results

/-! # Prescribing values on a basis of the internal edges -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Internal
open BinaryCode

variable {d v : ℕ}

def equations (A : Matrix (Fin v) (Fin d) (ZMod 2)) (w : Bits (Fin d)) :
    Matrix (Fin d) (Fin (v+1)) (ZMod 2) :=
  Matrix.of fun e ↦ Fin.cons ((w ᵥ* table A) e) (A.col e)

def potential (A : Matrix (Fin v) (Fin d) (ZMod 2)) (w : Bits (Fin d)) :=
  solution (equations A w)

theorem solves (A : Matrix (Fin v) (Fin d) (ZMod 2)) (w : Bits (Fin d))
    (p : Bits (Fin v)) :
    equations A w *ᵥ Fin.cons 1 p = 0 ↔ p ᵥ* A = w ᵥ* table A := by
  rw [funext_iff,funext_iff (f := p ᵥ* A)]
  apply forall_congr'
  intro e
  change Fin.cons ((w ᵥ* table A) e) (A.col e) ⬝ᵥ Fin.cons 1 p = 0 ↔
    p ⬝ᵥ A.col e = (w ᵥ* table A) e
  simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_one]
  simp_rw [mul_comm (A.col e _)]
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ b = a) _ _

theorem pivot (A : Matrix (Fin v) (Fin d) (ZMod 2)) (w : Bits (Fin d))
    {e : Fin d} (he : e ∈ pivots (table A)) :
    (potential A w ᵥ* A) e = w e := by
  have hx : w ᵥ* table A ∈ space A := by
    rw [← (sweep A).2]
    exact (mem_space_iff _ _).mpr ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := (mem_space_iff A _).mp hx
  have exact' := affine _ ⟨p,(solves A w p).mpr hp⟩
  rw [potential,(solves _ _ _).mp exact']
  exact (sweep A).1.read_pivot _ he

theorem vanish (A : Matrix (Fin v) (Fin d) (ZMod 2)) (p : Bits (Fin v))
    (hz : ∀ e ∈ pivots (table A), (p ᵥ* A) e = 0) : p ᵥ* A = 0 := by
  have hx : p ᵥ* A ∈ space (table A) := by
    rw [(sweep A).2]
    exact (mem_space_iff _ _).mpr ⟨_,rfl⟩
  have eq := (fixed _ (sweep A).1 _).mp hx
  rw [BinaryCode.residual,sub_eq_zero] at eq
  rw [eq,vecMul_eq_sum (p ᵥ* A)]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases he : e ∈ pivots (table A)
  · rw [hz e he,zero_smul]
  have zero : table A e = 0 := by simpa [pivots] using he
  rw [zero,smul_zero]


section Code
variable {Ω : Type} {E : Env Ω} {k m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (k i)) (Fin (m i)) (ZMod 2)} {w : ∀ i, Bits (Fin (m i))}

theorem consCode {x : Ω → ZMod 2} (X : SP E fun i ↦ BinaryCode.scalar (x i))
    (W : SP E fun i ↦ vector (w i)) :
    SP E fun i ↦ vector (Fin.cons (x i) (w i)) := by
  refine (W.len.add (Run.one E)).vec fun D l j ↦ ?_
  have h := (j.eq (Run.zero D)).conj (X.pull l)
  have s := (W.len.pull l).any (R := fun i t ↦ i.2.val = t.val + 1 ∧ w i.1 t ≠ 0)
    fun F g t ↦ ((j.pull g).eq (t.add (Run.one F))).conj
      ((W.pull (g.trans l)).get (i := fun i ↦ i.2) t)
  refine (h.disj s).iff ?_
  rintro ⟨i,j⟩
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [← Fin.ext_iff]

theorem potentialCode (A' : SP E fun i ↦ matrix (A i))
    (W : SP E fun i ↦ vector (w i)) :
    SP E fun i ↦ vector (potential (A i) (w i)) := by
  refine affineCode A'.len ?_
  have T := transposeCode (tableCode W.len A') W.len
  have B := transposeCode A' W.len
  refine W.len.vec fun _ l j ↦ ?_
  have col := (T.pull l).get (i := fun i ↦ i.2) j
  exact consCode (dot (W.pull l) col) ((B.pull l).get (i := fun i ↦ i.2) j)

end Code

end Internal

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
