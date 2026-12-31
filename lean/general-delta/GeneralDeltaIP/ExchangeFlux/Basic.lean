import GeneralDeltaChallenges.ExchangeFlux
import GeneralDeltaIP.TableMetric.Results
import GeneralDeltaIP.Saturation.Basis

/-! # Transposing the edge difference map and reducing integral flux -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Binary Subdivision Matrix Finset Saturation
open scoped Classical

theorem transpose : Transpose := by
  intro E V F K _ _ _ _ a z w q u
  rw [dotProduct,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply congrArg (_ + ·)
  change (∑ v, (∑ e, w (.inr e) * ((if z e = v then 1 else 0) -
    (if a e = v then 1 else 0))) * u v) =
      ∑ e, w (.inr e) * (u (z e) - u (a e))
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  simp [mul_sub,sub_mul,sum_sub_distrib,ite_mul,mul_ite]

/-- Lifting a binary word integrally commutes with the signed sums at
the vertices, without a denominator. -/
theorem parity : Parity := by
  rintro E V F _ _ _ a z Y _ ⟨w,hw,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hw
  let y : F ⊕ V → ℤ := Sum.elim (fun i ↦ x (.inl i))
    (fun v ↦ ∑ e, x (.inr e) * ((if z e = v then 1 else 0) - (if a e = v then 1 else 0)))
  refine mem_modTwo.mpr ⟨y,⟨_,hx,?_⟩,?_⟩
  all_goals
    funext i
    cases i <;> simp [y,flux,apply_ite Int.cast]

end GroupOptimization.GeneralDeltaIP.PathExchange
