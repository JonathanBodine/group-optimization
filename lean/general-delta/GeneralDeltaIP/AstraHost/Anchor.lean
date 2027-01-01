import GeneralDeltaIP.AstraHost.Cleared

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Adjoining all anchor columns before simplification -/

variable {m d v : ℕ}

def omitRoot (m : ℕ) := (1 : Mat ℤ (m+1) (m+1)).submatrix Fin.succ id

def allEdges (m : ℕ) : Mat ℤ m ((m+1)*(m+1)) := fun i j ↦
  edge (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 i.succ

def Arc (x : Fin m → ℤ) := ∃ y : Fin (m+1) → ℤ, Arrow y ∧ x = y ∘ Fin.succ

theorem arc_col (j) : Arc ((allEdges m).col j) :=
  ⟨_,.inr ⟨_,_,rfl⟩,rfl⟩

theorem arc_tu (M : Mat ℤ m d) (h : ∀ j, Arc (M.col j)) : M.IsTotallyUnimodular := by
  apply incidence
  · intro i j
    obtain ⟨y,rfl|⟨x,z,rfl⟩,e⟩ := h j
    · change |M.col j i| ≤ 1
      rw [e]; simp
    change |M.col j i| ≤ 1
    rw [e]
    simp [edge,Pi.single_apply]
    split_ifs <;> norm_num
  · intro j i k a b
    change M.col j i = 1 at a
    change M.col j k = 1 at b
    obtain ⟨y,rfl|⟨x,z,rfl⟩,e⟩ := h j
    · rw [e] at a; simp at a
    rw [e] at a b
    simp [edge,Pi.single_apply] at a b
    split_ifs at a b <;> simp_all; apply Fin.succ_injective m; grind
  intro j i k a b
  change M.col j i = -1 at a
  change M.col j k = -1 at b
  obtain ⟨y,rfl|⟨x,z,rfl⟩,e⟩ := h j
  · rw [e] at a; simp at a
  rw [e] at a b
  simp [edge,Pi.single_apply] at a b
  split_ifs at a b <;> simp_all; apply Fin.succ_injective m; grind

def roots (i : Fin m) := finProdFinEquiv (i.succ,(0 : Fin (m+1)))

theorem roots_eq (i : Fin m) : (allEdges m).col (roots i) = (1 : Mat ℤ m m).col i := by
  ext j
  simp [allEdges,roots,edge,Pi.single_apply,Matrix.one_apply]

theorem arc_unit : (allEdges m).submatrix id roots = 1 := by
  ext i j
  exact congrFun (roots_eq j) i

namespace Block

variable (B : Block v (m+1))

def W := rjoin (0 : Mat ℤ B.q (m+1)) (omitRoot m)
def bottom := B.reading.submatrix Fin.succ id
def old := rjoin B.norm B.bottom
def added := rjoin (0 : Mat ℤ B.q ((m+1)*(m+1))) (allEdges m)
def raw := cjoin B.old B.added

theorem col_added (i j : Fin (m+1)) :
    B.added.col (finProdFinEquiv (i,j)) = B.W.col i - B.W.col j := by
  ext l
  induction l using Fin.addCases <;>
    simp [added,W,allEdges,omitRoot,edge,Matrix.one_apply,Pi.single_apply]

theorem raw_eq : B.raw = grid B.norm 0 B.bottom (allEdges m) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [raw,old,added,grid]

theorem bottom_zero : B.bottom.submatrix id B.F.I = 0 := by
  ext i j
  exact congrFun (congrFun B.read_zero i.succ) j

abbrev pairs := Sum.map B.F.I (@roots m)

theorem shown : (fromBlocks B.norm 0 B.bottom (allEdges m)).submatrix id B.pairs = 1 := by
  ext (i|i) (j|j)
  · change B.norm.submatrix id B.F.I i j = _
    rw [B.normalized]
    simp [Matrix.one_apply]
  · simp [pairs]
  · change B.bottom.submatrix id B.F.I i j = _
    rw [B.bottom_zero]
    simp
  change (allEdges m).submatrix id roots i j = _
  rw [arc_unit]
  simp [Matrix.one_apply]

theorem raw_units : UnitColumns B.raw := by
  rw [B.raw_eq,grid_eq]
  refine ⟨finSumFinEquiv ∘ B.pairs ∘ finSumFinEquiv.symm,?_⟩
  have eq := congrArg (fun M ↦ M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) B.shown
  rw [submatrix_one _ finSumFinEquiv.symm.injective] at eq
  ext i j
  simpa [submatrix_apply] using congrFun (congrFun eq i) j

theorem raw_tu : B.raw.IsTotallyUnimodular := by
  rw [B.raw_eq,grid_eq]
  apply Matrix.IsTotallyUnimodular.submatrix
  refine stack_tu B.ntu ⟨_,B.shown⟩ Arc (fun z h ↦ ⟨_,B.read_circuit h,rfl⟩) arc_col ?_
  intro D h
  apply (sign_iff_abs_le _).mp
  simpa using (Matrix.isTotallyUnimodular_iff _).mp (arc_tu D h) _ id id

theorem initial_root : B.W.col 0 = 0 := by
  ext i
  induction i using Fin.addCases <;> simp [W,omitRoot]

theorem initial_indep : LinearIndependent ℚ ((overQ B.W).col ∘ Fin.succ) := by
  let e : Fin m → Fin (B.q+m) := Fin.natAdd B.q
  have h : (overQ B.W).submatrix e Fin.succ = 1 := by
    ext i j
    simp [overQ,W,e,omitRoot,Matrix.one_apply]
  apply (BinaryMatroids.independent_iff_square ((overQ B.W).submatrix id Fin.succ)).mpr
  exact ⟨e,show ((overQ B.W).submatrix e Fin.succ).det ≠ 0 by rw [h,det_one]; simp⟩

end Block

end GroupOptimization.GeneralDeltaIP.Astra.Host
