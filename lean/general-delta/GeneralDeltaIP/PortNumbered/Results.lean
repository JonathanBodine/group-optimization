import GeneralDeltaChallenges.PortNumbered
import GeneralDeltaIP.Replication.Read

/-! The two integral matrices on numbered labels implement the port maps. -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix PortMinor Replication
open scoped Classical

variable {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} {p : I → ℕ}

private theorem send_eq [∀ i, Fintype (E i)] (D : Boards E p) (z : Labels E Y → ℚ) :
    z ᵥ* overQ (send D) = pull ℚ D z := by
  ext (⟨i,s⟩ | y)
  · simp only [vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp [overQ,send]
    fin_cases s <;> simp [pull,blockWord,dotProduct,mul_add,sum_add_distrib]
  simp [vecMul,dotProduct,Fintype.sum_sum_type,overQ,send,pull]

private theorem receive_eq (D : Boards E p) (z : Ports I Y → ℚ) :
    z ᵥ* overQ (receive D) = install ℚ D z := by
  ext (⟨i,k⟩ | y)
  · simp only [vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [overQ,receive]
    simp [install,Fin.sum_univ_three]
  simp [vecMul,dotProduct,Fintype.sum_sum_type,overQ,receive,install]

private theorem reindex {U V : Type} [Fintype U] {m n : ℕ}
    (e : Fin m ≃ U) (f : Fin n ≃ V) (A : Matrix U V ℤ) (z : Fin m → ℚ) :
    z ᵥ* overQ (A.submatrix e f) = read ℚ f (read ℚ e.symm z ᵥ* overQ A) := by
  funext j
  simp only [read_apply,vecMul,dotProduct]
  rw [← Equiv.sum_comp e]
  simp [overQ]

theorem numbered : Numbered := by
  intro I Y _ _ E _ p D n N f σ e ρ
  refine ⟨⟨ρ,rfl⟩,fun z ↦ ?_,fun z ↦ ?_⟩
  · rw [panel,reindex,send_eq]
  rw [panel,reindex,receive_eq]

end GroupOptimization.GeneralDeltaIP.PortMap
