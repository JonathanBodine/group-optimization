import GeneralDeltaIP.PanelChart.Read
import GeneralDeltaIP.PanelChart.Greedy
import GeneralDeltaIP.ReadingProgram.Inverse
import GeneralDeltaIP.ReadingProgram.Space
import GeneralDeltaIP.Complement.Basic

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open Gain

private theorem mul_stack {m : ℕ} (P : Matrix (Fin t) (Fin n) ℤ)
    (M : Matrix (Fin f) (Fin n) ℤ) (U V : Matrix (Fin n) (Fin m) ℤ)
    (eq : stack P M * U = stack P M * V) : P * U = P * V ∧ M * U = M * V := by
  constructor
  · ext i j
    simpa only [Matrix.mul_apply,stack_left] using congrArg (fun X ↦ X (i.castAdd f) j) eq
  ext i j
  simpa only [Matrix.mul_apply,stack_right] using congrArg (fun X ↦ X (i.natAdd t) j) eq

def heights (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  (Reading.build A t).R * (revise (stack F.Y F.M) F.X)ᵀ

theorem reads (h : OrientedPanel F A) :
    heights F A * (F.back A)ᵀ = 1 ∧ heights F A * F.Mᵀ = 0 := by
  let Z := revise (stack F.Y F.M) F.X
  obtain ⟨ay,am⟩ := mul_stack F.Y F.M Z F.X (preserve (stackTU h) F.X)
  have read : F.back A * Z = Aᵀ := by
    rw [PortMap.Panel.back,Matrix.mul_assoc,ay,← Matrix.mul_assoc]
    exact public_read h
  change (Reading.build A t).R * Zᵀ * _ = _ ∧ (Reading.build A t).R * Zᵀ * _ = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← transpose_mul,← transpose_mul,read,am,
    killed h,transpose_zero,Matrix.mul_zero,transpose_transpose]
  exact ⟨(Reading.inverse A h.2.1 h.2.2.1).1,rfl⟩

theorem smallHeights (h : OrientedPanel F A) (i j) :
    |heights F A i j| ≤ (heightLimit n : ℤ) := by
  have small (l k) : |(Reading.build A t).R l k| ≤ ((1 : ℕ) : ℤ) :=
    (Reading.inverse A h.2.1 h.2.2.1).2 l k
  have sm (l k) : |(revise (stack F.Y F.M) F.X)ᵀ l k| ≤ ((n * (n * 2) : ℕ) : ℤ) :=
    smallRevise (stackTU h) (stackSmall h) k l
  simpa only [heights,heightLimit,one_mul] using bound_mul small sm i j

theorem full (h : OrientedPanel F A) : LinearIndependent ℚ (overQ F.M).row :=
  h.2.2.2.1.comp Sum.inr Sum.inr_injective

private theorem privateTU (h : OrientedPanel F A) : F.M.IsTotallyUnimodular := by
  have eq : F.M = (stack F.Y F.M).submatrix (Fin.natAdd (n*3)) id := by
    ext i j
    rw [submatrix_apply,stack_right]
    rfl
  rw [eq]
  exact (stackTU h).submatrix _ _

private theorem assemble {P C : Matrix (Fin t) (Fin n) ℤ} {M D : Matrix (Fin f) (Fin n) ℤ}
    (cp : C * Pᵀ = 1) (cm : C * Mᵀ = 0) (dp : D * Pᵀ = 0) (dm : D * Mᵀ = 1) :
    stack C D * (stack P M)ᵀ = 1 := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    simpa only [Matrix.mul_apply,transpose_apply,stack_left,Matrix.one_apply,
      Fin.castAdd_inj] using congrArg (fun X ↦ X i j) cp
  · rename_i i j
    have ne : i.castAdd f ≠ j.natAdd t := by intro e; have := congrArg Fin.val e; simp at this; omega
    simpa only [Matrix.mul_apply,transpose_apply,stack_left,stack_right,Matrix.one_apply,
      ite_eq_right ne,Matrix.zero_apply] using congrArg (fun X ↦ X i j) cm
  · rename_i i j
    have ne : i.natAdd t ≠ j.castAdd f := by intro e; have := congrArg Fin.val e; simp at this; omega
    simpa only [Matrix.mul_apply,transpose_apply,stack_left,stack_right,Matrix.one_apply,
      ite_eq_right ne,Matrix.zero_apply] using congrArg (fun X ↦ X i j) dp
  rename_i i j
  simpa only [Matrix.mul_apply,transpose_apply,stack_right,Matrix.one_apply,
    Fin.natAdd_inj] using congrArg (fun X ↦ X i j) dm

def reader (h : OrientedPanel F A) :=
  stack (heights F A) ((lift (full h))ᵀ * (1 - (F.back A)ᵀ * heights F A))

theorem valid (h : OrientedPanel F A) : PanelInverse F A (reader h) := by
  obtain ⟨cp,cm⟩ := reads h
  have left : reader h * (stack (F.back A) F.M)ᵀ = 1 := by
    apply assemble cp cm
    · rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,cp,
        Matrix.mul_one,sub_self,Matrix.mul_zero]
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,cm,Matrix.mul_zero,
      sub_zero,← transpose_mul,rightLift (full h) (privateTU h),transpose_one]
  refine ⟨left,fun i j ↦ ?_,?_⟩
  · rw [reader,stack_left]
    exact smallHeights h i j
  rw [← Reading.readSpace (panelChart F A (reader h)) left, Reading.space,panelChart]
  simp only [transpose_transpose, Complement.stack_space, PortMap.Panel.space, sup_comm]

end GroupOptimization.GeneralDeltaIP.Terminals.PanelProof
