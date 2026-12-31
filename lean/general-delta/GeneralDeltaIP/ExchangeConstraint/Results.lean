import GeneralDeltaChallenges.ExchangeModel
import GeneralDeltaIP.ExchangeFlux.Results

/-! # Dual equations on the shortened graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

theorem rhsDot : RhsDot := by
  intro E V F K _ _ _ _ a z D f w u
  let w' := read K (Sum.map id (other D f)) w
  have eq := PathExchange.transpose (first a D f) (last z D f) w' 0 u
  conv_lhs at eq => rw [dotProduct,Fintype.sum_sum_type]
  conv_rhs at eq => rw [dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,zero_add] at eq
  rw [rhs,LinearMap.neg_apply,neg_dotProduct]
  exact congrArg Neg.neg eq

theorem constraint : Constraint := by
  intro F E V J _ _ _ _ a z D f L H s u x
  let g := Sum.inr (α := F) ∘ select D f s
  let A := diff ℚ (first a D f) (last z D f) u
  have iff (w : F ⊕ Steps D → ℚ) :
      read ℚ g w ⬝ᵥ Sum.elim A x = 0 ↔ (along F ℚ D f w ∘ s) ⬝ᵥ x = rhs F ℚ a z D f w ⬝ᵥ u := by
    rw [rhsDot,dotProduct,Fintype.sum_sum_type]
    change outside F ℚ D f w ⬝ᵥ A + (along F ℚ D f w ∘ s) ⬝ᵥ x = 0 ↔
      (along F ℚ D f w ∘ s) ⬝ᵥ x = - (outside F ℚ D f w ⬝ᵥ A)
    rw [add_comm,eq_neg_iff_add_eq_zero]
  constructor
  · intro hx w hw
    exact (iff w).mp (mem_dual.mp hx _ ⟨w,hw,rfl⟩)
  intro h
  apply mem_dual.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact (iff w).mpr (h w hw)

end GroupOptimization.GeneralDeltaIP.PathExchange
