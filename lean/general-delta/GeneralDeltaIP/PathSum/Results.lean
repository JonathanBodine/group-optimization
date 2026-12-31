import GeneralDeltaChallenges.SubdivisionPaths
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Replication.Read

/-! # Summing a tension along each subdivided edge -/

namespace GroupOptimization.GeneralDeltaIP.Subdivision

open Binary Replication Finset

theorem pathSum : PathSum := by
  intro I V K _ a z d x i
  let u (j : Fin (d i + 1)) := x (target z d ⟨i,j⟩)
  let v (j : Fin (d i + 1)) := x (source a d ⟨i,j⟩)
  change ∑ j, (u j - v j) = _
  rw [sum_sub_distrib,Fin.sum_univ_castSucc u,Fin.sum_univ_succ v]
  simp only [u,v,target,source,Fin.lastCases_castSucc,Fin.lastCases_last,
    Fin.cases_zero,Fin.cases_succ]
  abel

private theorem pair {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ)
    (x : Nodes V d → K) (y : I → K) :
    diff K (source a d) (target z d) x ⬝ᵥ read K Sigma.fst y =
      diff K a z (x ∘ Sum.inl) ⬝ᵥ y := by
  rw [dotProduct,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [read_apply,← sum_mul]
  exact congrArg (· * y i) (pathSum a z d x i)

theorem pathDual_of_balance (balance : PathBalance) : PathDual := by
  intro I V K _ _ a z d
  ext w
  constructor
  · intro hw
    let y (i : I) := w ⟨i,0⟩
    have eq : read K Sigma.fst y = w := funext fun ⟨i,j⟩ ↦ (balance a z d w hw i j).symm
    refine mem_copies.mpr ⟨y,mem_dual.mpr ?_,eq⟩
    rintro _ ⟨x,rfl⟩
    let u : Nodes V d → K := Sum.elim x 0
    change diff K a z (u ∘ Sum.inl) ⬝ᵥ y = 0
    rw [← pair a z d,eq]
    exact mem_dual.mp hw _ ⟨u,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,rfl⟩
  rw [pair]
  exact mem_dual.mp hy _ ⟨x ∘ Sum.inl,rfl⟩

end GroupOptimization.GeneralDeltaIP.Subdivision
