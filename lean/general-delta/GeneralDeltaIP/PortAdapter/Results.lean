import GeneralDeltaChallenges.PortMarks
import GroupOptimization.TU.Basic

/-! Two binary generators lift to two integral rows. Every two-row
minor is the difference of two products of bits. -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix Binary

private theorem twoRows {E : Type} (u v : E → Bin) :
    Regular (Submodule.span Bin {u,v}) := by
  let M : Matrix (Fin 2) E Bin := Matrix.of ![u,v]
  let A : Matrix (Fin 2) E ℤ := M.map fun x ↦ (x.val : ℤ)
  have bit (i j) : A i j = 0 ∨ A i j = 1 :=
    (by decide : ∀ x : Bin, (x.val : ℤ) = 0 ∨ (x.val : ℤ) = 1) (M i j)
  have prod (i j k l) : A i j * A k l = 0 ∨ A i j * A k l = 1 := by
    rcases bit i j with h | h <;> simp [h, bit k l]
  have red : A.map (Int.castRingHom Bin) = M := by
    ext i j
    simp [A]
  refine ⟨2, A, ?_, ?_⟩
  · intro k f g hf _
    have size : k ≤ 2 := by simpa using Fintype.card_le_of_injective f hf
    rw [Polyhedra.sign_iff_abs_le]
    interval_cases k
    · simp [det_fin_zero]
    · rw [det_fin_one, submatrix_apply]
      rcases bit (f 0) (g 0) with h | h <;> simp [h]
    · rw [det_fin_two, abs_le]
      simp only [submatrix_apply]
      have d := prod (f 0) (g 0) (f 1) (g 1)
      have c := prod (f 0) (g 1) (f 1) (g 0)
      omega
  rw [Binary.rowSpace, red]
  apply congrArg (Submodule.span Bin)
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl | rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem adapter : Adapter := by
  intro a b
  refine ⟨twoRows _ _, fun w ↦ ?_⟩
  rw [adapt, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x,y,rfl⟩
    constructor
    · simp [even]
    funext j
    simp
  rintro ⟨h,eq⟩
  refine ⟨w (.inr 0), w (.inr 1), ?_⟩
  funext j
  cases j with
  | inl j => exact (congrFun eq j).symm
  | inr j =>
    change w (.inr 2) = w (.inr 0) + w (.inr 1) at h
    fin_cases j <;> simp [h]

end GroupOptimization.GeneralDeltaIP.PortChart
