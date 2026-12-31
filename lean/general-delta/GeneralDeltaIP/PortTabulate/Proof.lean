import GeneralDeltaChallenges.PortMake
import GeneralDeltaIP.PortDescribe.Results
import GeneralDeltaIP.BinaryAlgebra.Results

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix BinaryCode

variable {n p r : ℕ}

private theorem axis_mem (D : Data p n) (i : ℕ) : axis D i ∈ space D := by
  unfold axis
  split
  · exact Submodule.subset_span ⟨_, rfl⟩
  exact Submodule.zero_mem _

private theorem axes (D : Data p n) (ind : LinearIndependent Bin D.row) :
    (axis D 0 = 0 → axis D 1 = 0) ∧ (axis D 0 = axis D 1 → axis D 1 = 0) := by
  by_cases h : 1 < p
  · have a : 0 < p := by omega
    have nz : D ⟨0,a⟩ ≠ 0 := ind.ne_zero _
    have ne : D ⟨0,a⟩ ≠ D ⟨1,h⟩ := fun eq ↦
      (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (ind.injective eq))
    simp [axis, a, h, nz, ne]
  simp [axis, h]

private theorem combine (T : Table (Fin n) r Bin) (D : Data p n)
    (a : T.a = axis D 0) (b : T.b = axis D 1) (small : p ≤ 2) :
    space T.mat = space T.T ⊔ space D := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s,t,h⟩ := (mem_mat T x).mp hx
    have ha : T.a ∈ space D := a.symm ▸ axis_mem D 0
    have hb : T.b ∈ space D := b.symm ▸ axis_mem D 1
    exact Submodule.mem_sup.mpr ⟨_,h,_,(space D).add_mem ((space D).smul_mem s ha)
      ((space D).smul_mem t hb),sub_add_cancel _ _⟩
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    exact (mem_mat T x).mpr ⟨0,0,by rw [zero_smul,zero_smul,zero_add,sub_zero]; exact hx⟩
  rintro _ ⟨i,rfl⟩
  have eq : D.row i = axis D i.val := by simp [axis,i.isLt]; rfl
  rw [eq]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · rw [h, ← a]
    exact Submodule.subset_span ⟨0,rfl⟩
  rw [h, ← b]
  exact Submodule.subset_span ⟨Fin.succ 0,rfl⟩

theorem makeTable_ok_of (ex : Extra) : MakeTable := by
  intro q p n A B sub dim
  obtain ⟨sum,_,zero,count⟩ := ex A B sub
  obtain ⟨span,piv,_⟩ := basisResult A
  obtain ⟨rows,_,ind,_⟩ := basisResult (extra A B)
  let D := basis (extra A B)
  have hit (j : ℕ) : axis D j ∈ space (extra A B) := rows ▸ axis_mem D j
  refine ⟨⟨⟨order A,piv,zero _ (hit 0),zero _ (hit 1)⟩, axes D ind⟩, span, ?_⟩
  change space (makeTable A B).mat = _
  rw [combine _ D rfl rfl (by omega)]
  exact congrArg₂ (· ⊔ ·) span rows |>.trans sum

end GroupOptimization.GeneralDeltaIP.PortChart
