import GeneralDeltaIP.ForestForm.Basic

/-! # Each selected edge becomes its own coordinate vector -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)} {w : Fin m → ℚ}

variable {B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)}

theorem turned_parent (M : Fin m → Fin N → ℚ)
    (fix : J v = {e}) (alive : v ∈ live T) (step : adjacent a z e v (T.up v)) :
    let w := turn T (jump a z J M)
    w (T.up v) * paint M e (T.up v) = -(w v * paint M e v) := by
  have eq := (turn_ok T _ (jumpSign a z J M)).2 v alive
  have id : jump a z J M v = -(paint M e v * paint M e (T.up v)) := by
    rcases step with ⟨ha,hz⟩|⟨hz,ha⟩ <;> simp [jump,fix,factor,ha,hz,mul_comm]
  rw [id] at eq
  dsimp only
  rw [eq]
  rcases paintSign M e v with h|h <;> rw [h] <;> ring

private def coord {V : Type} (v : V) : V → ℚ := Pi.single v 1

private theorem pivot_unit (M : Fin m → Fin N → ℚ)
    (fix : J v = {e}) (alive : v ∈ live T) (step : adjacent a z e v (T.up v)) :
    let w := turn T (jump a z J M)
    column T (scale J M w) (a e) (z e)
      (w (a e) * paint M e (a e)) (w (z e) * paint M e (z e)) = coord v := by
  let w := turn T (jump a z J M)
  have hw := (turn_ok T _ (jumpSign a z J M)).1
  have eq : scale J M w v = w v * paint M e v := by simp [scale,fix]
  have neg : w (T.up v) * paint M e (T.up v) = -(scale J M w v) :=
    (turned_parent M fix alive step).trans (congrArg Neg.neg eq.symm)
  have unit := PivotSwitch.unit T (scale J M w) v alive (scaleSign J M w hw v)
  change column T (scale J M w) (a e) (z e)
      (w (a e) * paint M e (a e)) (w (z e) * paint M e (z e)) = _
  rcases step with ⟨ha,hz⟩|⟨hz,ha⟩
  · rw [ha,hz,neg,← eq]
    exact unit
  rw [ha,hz,neg,← eq,column,add_comm]
  exact unit

theorem identity (h : Sector a z A T P) (ok : Selects a z A T P B)
    (M : Fin m → Fin N → ℚ) :
    let K := normalizeAt T a z (pivots a z A T P) M
    Identity T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val) B
      K.r (K.x ∘ Subtype.val) (K.y ∘ Subtype.val) := by
  intro K t
  unfold K normalizeAt
  dsimp only
  rw [tip_chart h.valid]
  exact pivot_unit M (ok.1 t) t.property (B.steps t)

end GroupOptimization.GeneralDeltaIP.ForestCode
