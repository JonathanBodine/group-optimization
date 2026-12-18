import GroupOptimization.TU.Basic
import GroupOptimization.Circuits.Basic

/-!
# Minors of a rank-one pencil

A single Schur complement expresses an updated
determinant as a bordered determinant. Linearity in the first row then
gives the affine identity over any commutative ring.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra

variable {R ι κ α β : Type} [CommRing R]

/-- Adjoin one initial row and column, with the specified common entry. -/
def frame (T : Matrix ι κ R) (u : ι → R) (v : κ → R) (s : R) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ κ) R :=
  fromBlocks (of fun _ _ ↦ s) (of fun _ j ↦ v j) (of fun i _ ↦ u i) T

theorem sub_outer (T : Matrix ι κ R) (u : ι → R) (v : κ → R) (z : R)
    (f : α → ι) (g : β → κ) :
    (T + z • vecMulVec u v).submatrix f g =
      T.submatrix f g + z • vecMulVec (u ∘ f) (v ∘ g) := rfl

variable [Fintype ι] [DecidableEq ι] (T : Matrix ι ι R) (u v : ι → R)

theorem det_frame_smul (s t : R) :
    (frame T u (t • v) s).det = s * T.det + t * (frame T u v 0).det := by
  let e : Fin 1 ⊕ ι := .inl 0
  let a : Fin 1 ⊕ ι → R := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let b : Fin 1 ⊕ ι → R := Sum.elim (fun _ ↦ 0) v
  let M := frame T u v 0
  have hs : frame T u (t • v) s = M.updateRow e (s • a + t • b) := by
    ext (i | i) (j | j)
    all_goals try rw [Subsingleton.elim i 0]
    all_goals simp [M, frame, fromBlocks, e, a, b]
  have ha : M.updateRow e a = fromBlocks (1 : Mat R 1 1) 0 (of fun i _ ↦ u i) T := by
    ext (i | i) (j | j)
    all_goals try rw [Subsingleton.elim i 0]
    all_goals try rw [Subsingleton.elim j 0]
    all_goals simp [M, frame, fromBlocks, e, a]
  have hb : M.updateRow e b = frame T u v 0 := by
    ext (i | i) (j | j)
    all_goals try rw [Subsingleton.elim i 0]
    all_goals simp [M, frame, fromBlocks, e, b]
  rw [hs, det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    ha, hb, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem det_frame_one : (frame T u v 1).det = (T - vecMulVec u v).det := by
  have eq : (of (fun _ _ ↦ (1 : R)) : Mat R 1 1) = 1 := by
    ext i j
    simp [Matrix.one_apply, Subsingleton.elim i j]
  rw [frame, eq, det_fromBlocks_one₁₁]
  congr 2
  ext i j
  simp [Matrix.mul_apply, vecMulVec]

/-- Slope measured at zero and negative one. -/
def slope (T U : Matrix ι ι R) : R := T.det - (T - U).det

/-- Border formula in Lemma 15.3. -/
theorem det_frame (s : R) :
    (frame T u v s).det = s * T.det - slope T (vecMulVec u v) := by
  have ha := det_frame_smul T u v s 1
  have hb := det_frame_smul T u v 1 1
  simp only [one_smul, one_mul] at ha hb
  rw [ha, slope, ← det_frame_one, hb]
  ring

/-- The affine minor identity, including the empty determinant. -/
theorem det_outer (z : R) :
    (T + z • vecMulVec u v).det = T.det + z * slope T (vecMulVec u v) := by
  have eq : T + z • vecMulVec u v = T - vecMulVec u ((-z) • v) := by
    ext i j
    simp [vecMulVec, mul_left_comm]
  rw [eq, ← det_frame_one, det_frame_smul, det_frame]
  ring

end GroupOptimization.Affine
