import GeneralDeltaIP.ForestForm.Pivot

/-! # Correctness of the computed normalization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)} {w : Fin m → ℚ}

variable {B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)}

theorem formSigned (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ) :
    (normalizeAt T a z J M).Signed := by
  have hw := (turn_ok T _ (jumpSign a z J M)).1
  exact ⟨scaleSign J M _ hw,tipSign T a z M _ hw,tipSign T z a M _ hw⟩

theorem makeForm : MakeForm := by
  intro N m a z A T P h B sel M marked
  let J := pivots a z A T P
  let w := turn T (jump a z J M)
  have hw : ∀ v, polarity (w v) := (turn_ok T _ (jumpSign a z J M)).1
  refine ⟨formSigned T a z J M,fun e ↦ tip_missing T a z M w e,identity h sel M,?_⟩
  dsimp only [normalizeAt]
  rw [tip_chart h.valid,normalize _ _ _ _ _ _ h.valid (scaleSign J M w hw)]
  have eq := PivotSwitch.preserve T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)
    (fun e ↦ paint M e (a e)) (fun e ↦ paint M e (z e)) w hw
  rw [read_paint h marked] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.ForestCode
