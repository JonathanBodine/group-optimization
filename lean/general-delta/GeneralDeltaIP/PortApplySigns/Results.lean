import GeneralDeltaChallenges.PortChart
import GroupOptimization.TU.Basic

/-! # A common choice of signs on the private labels -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix PortSign
open scoped Classical

variable {E : Type} {r : ℕ}

private theorem signed_rows {A B : Matrix (Fin r) E ℤ} {X : Set E}
    {Q : Submodule ℚ (E → ℚ)} (h : Matches X (Cap.rowSpace A) Q)
    (eq : ∀ i j, B i j = if j ∈ X then -A i j else A i j) : Cap.rowSpace B = Q := by
  let f : (E → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := PortSign.flip X
      map_add' := by
        intro x y
        funext j
        by_cases hj : j ∈ X <;> simp [PortSign.flip,hj,add_comm]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j ∈ X <;> simp [PortSign.flip,hj] }
  have rows : (B.map (Int.castRingHom ℚ)).row = f ∘ (A.map (Int.castRingHom ℚ)).row := by
    funext i j
    by_cases hj : j ∈ X <;> simp [f,PortSign.flip,eq,hj]
  have span : Cap.rowSpace B = (Cap.rowSpace A).map f := by
    rw [Cap.rowSpace,rows,Set.range_comp,Cap.rowSpace,Submodule.map_span]
  rw [span]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h x).mp hx
  intro hy
  have twice : f (f y) = y := by
    funext j
    by_cases hj : j ∈ X <;> simp [f,PortSign.flip,hj]
  exact ⟨f y,(h _).mpr (twice.symm ▸ hy : f (f y) ∈ Q),twice⟩

private theorem mat_entry (A : Table E r ℤ) (X : Set E) (i : Fin (r+2)) (j : E) :
    (A.alter X).mat i j = if j ∈ X then -A.mat i j else A.mat i j := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem applySigns : ApplySigns := by
  intro E _ r A Q P X tu mq mp
  refine ⟨?_,⟨signed_rows mq (fun _ _ ↦ rfl),signed_rows mp (mat_entry A X)⟩,?_⟩
  · let s : E ⊕ Fin 3 → ℤˣ := Sum.elim (fun j ↦ if j ∈ X then -1 else 1) (fun _ ↦ 1)
    have eq : (A.alter X).extended =
        Matrix.of fun i j ↦ ((1 : ℤˣ) : ℤ) * A.extended i j * (s j : ℤ) := by
      ext i (j|j)
      · by_cases hj : j ∈ X <;> simp [s,Table.extended,mat_entry,hj]
      simp [s,Table.extended]
    rw [Table.signed,eq]
    exact Polyhedra.tu_signs tu (fun _ ↦ 1) s
  have unchanged (j : E) (x : ℤ) :
      ((if j ∈ X then -x else x : ℤ) : Bin) = (x : Bin) := by
    by_cases hj : j ∈ X <;> simp [hj,CharTwo.neg_eq]
  unfold Table.reduce
  congr 1
  · exact Matrix.ext fun i j ↦ unchanged j (A.T i j)
  · exact funext fun j ↦ unchanged j (A.a j)
  exact funext fun j ↦ unchanged j (A.b j)

end GroupOptimization.GeneralDeltaIP.PortChart
