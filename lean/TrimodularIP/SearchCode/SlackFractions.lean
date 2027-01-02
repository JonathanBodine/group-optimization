import TrimodularIP.SearchCode.Positions
import TrimodularIP.SearchCode.Integral
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRows

/-! # Explicit fraction input for the slack vector -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

namespace Chart
variable {m n : ℕ} (X : UnitBox (Fin m) n) (u : Fractions n)

def slackFractions : Fractions m where
  num := (factor u : ℤ) • X.a + X.Q *ᵥ clearVec u
  den _ := factor u
  pos _ := positive u

theorem slack_values : (slackFractions X u).val = slacks X u.val := by
  ext j
  change (↑(((factor u : ℤ) • X.a + X.Q *ᵥ clearVec u) j) : ℚ) / factor u = _
  rw [div_eq_iff (posQ u).ne', slacks, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have h := congrFun (CircuitRows.product X.Q (clearVec u)) j
  rw [cleared,mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  simp only [intVec] at h ⊢
  rw [← h]
  ring

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X : ∀ i, UnitBox (Fin (m i)) (n i)}
    {w : ∀ i, Vec ℤ (n i)} {u : ∀ i, Fractions (n i)}

theorem slackFractionCode (h : SP E (fun i ↦ (X i).encoded (w i)))
    (hu : SP E (fun i ↦ .fractions (u i))) :
    SP E (fun i ↦ .fractions (slackFractions (X i) (u i))) :=
  Margin.Code.fractionsCode (slackCode h hu.fractionValues) (factors hu)
    (fun i ↦ slack_values (X i) (u i)) (fun _ _ ↦ rfl)

end
end Chart

end GroupOptimization.TrimodularIP.UnitBox
