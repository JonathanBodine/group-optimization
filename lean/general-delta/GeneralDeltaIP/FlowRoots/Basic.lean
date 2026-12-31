import GeneralDeltaChallenges.FlowRoots
import GeneralDeltaIP.FlowAnchor.Costs

/-! # Reduced costs and the signs of the two endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

theorem weight_floor (h : J.Ready r) (i : Fin J.s) (j : Fin (J.T i).size) :
    J.q.loss i ≤ J.weight i j := by
  have b := h.quoted.bound i j
  unfold weight contrib move
  omega

theorem weight_nonneg (h : J.Ready r) (i : Fin J.s) (j : Fin (J.T i).size) :
    0 ≤ J.weight i j := (h.quoted.nonneg i).trans (weight_floor h i j)

theorem budget_nonneg (h : J.Ready r) : 0 ≤ J.q.R := by
  rw [← h.quoted.budget]
  exact sum_nonneg fun i _ ↦ h.quoted.nonneg i

theorem pin_atom {n : ℕ} (v : State (Fin n)) : pin (some v) = atom v := by
  funext i
  by_cases hi : i = v.1 <;> simp [Terminals.pin,Gain.Reading.unit,atom,Stable.Box.act,sgn,hi]

theorem root_emit {n : ℕ} (P : Path n) (a b : Fin 3) :
    emit P (rootKey a b) = pin (P a) - pin (P b) := by
  simp [emit,rootKey,sub_smul,sum_sub_distrib,ite_smul]

omit [AddCommGroup G] in
theorem Roots.contrib_eq (R : J.Roots E) (u : E) :
    J.contrib (R.table u) (R.item u) = Values R.dart u := by
  rw [contrib,R.key,root_emit,R.atPlus,R.atMinus,pin_atom,pin_atom]
  rfl

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
