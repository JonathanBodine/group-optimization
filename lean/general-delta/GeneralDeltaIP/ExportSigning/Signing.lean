import GeneralDeltaChallenges.ExportRegular
import GeneralDeltaIP.OrderedBalance.Results
import GeneralDeltaIP.Glue.Signing

/-! # Row signing for balanced exports of mass at most two

Keep the assigned sign on odd rows and use zero on even rows.
Subtracting the original signing from twice this selection gives
another signing. On each export its dot product equals twice the
selected activity, which therefore has magnitude at most one.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Binary.Glue Polyhedra Verifier

private theorem ternary {r : ℕ} {η u z : Fin r → ℤ} (signs : Signs ((2 : ℤ) • u - η))
    (zero : η ⬝ᵥ z = 0) (small : mass z ≤ 2) : Ternary (z ⬝ᵥ u) := by
  have le := (signs.dot_le_mass z).trans small
  rw [sub_dotProduct, smul_dotProduct, zero, sub_zero, smul_eq_mul, dotProduct_comm u z] at le
  rw [abs_le] at le
  unfold Ternary
  omega

theorem exportSigning : ExportSigning := by
  intro N h r M P small directed J _ f circuits
  obtain ⟨η, signs, zero⟩ := directed
  rw [tu_iff_rows]
  intro x
  let u (i) := (x i % 2) * η i
  have unit (i) : η i = 1 ∨ η i = -1 := (abs_eq (by decide)).mp (signs i)
  have doubled : Signs ((2 : ℤ) • u - η) := by
    intro i
    apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
    rcases unit i with eq | eq <;> simp [u, eq] <;> omega
  refine ⟨u, fun i ↦ matches_scale ?_ (unit i), ?_⟩
  · unfold Matches Ternary
    omega
  intro j
  exact ternary doubled (zero _ (circuits j)) (small _ (circuits j))

end GroupOptimization.GeneralDeltaIP.Flow
