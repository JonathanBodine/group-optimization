import GeneralDeltaChallenges.ForestForm
import GeneralDeltaIP.ForestTurn.Results
import GeneralDeltaIP.ForestComplete.Basic
import GeneralDeltaIP.ForestSwitch.Results
import GeneralDeltaIP.ForestNormalize.Results

/-! # Reading the active endpoints and ignoring missing terms -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)} {w : Fin m → ℚ}

variable {B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)}

theorem paint_eq (h : polarity (M v e)) : paint M e v = M v e := by
  rcases h with h|h <;> norm_num [paint,h]

theorem read_paint (h : Sector a z A T P) (s : Marked a z (removed A) M) :
    incidence T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)
      (fun e ↦ paint M e (a e)) (fun e ↦ paint M e (z e)) =
      fun (e : P) v ↦ M v e.val := by
  have sign := (h.mark (fun e v ↦ M v e.val)).mpr (signed_on s P)
  funext e v
  have test := sign e v
  simp only [Function.comp_apply] at test
  simp only [incidence, Function.comp_apply]
  by_cases hv : v ∈ live T
  · by_cases left : v = a e
    · subst v
      simp [hv] at test
      simp [hv,h.links _ e.property,paint_eq test]
    by_cases right : v = z e
    · subst v
      simp [hv] at test
      simp [hv,left,paint_eq test]
    simpa [hv,left,right,eq_comm] using test
  simpa [hv,eq_comm] using test

theorem tip_missing (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (M : Fin m → Fin N → ℚ) (w : Fin m → ℚ) (e : Fin N) :
    (a e ∈ live T ∧ z e ∈ live T) ∨ tip T a z M w e = tip T z a M w e := by
  by_cases ha : a e ∈ live T <;> by_cases hz : z e ∈ live T <;> simp [tip,ha,hz]

theorem tip_term (h : Valid T) (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ)
    (w r : Fin m → ℚ) (e : Fin N) :
    term r (T.P (a e)) (tip T a z M w e) =
      term r (T.P (a e)) (w (a e) * paint M e (a e)) := by
  by_cases ha : a e ∈ live T
  · simp [tip,ha]
  funext t
  simp [term,mark,h.1 _ ha]

theorem tip_chart (h : Valid T) (a z : Fin N → Fin m) (P : Set (Fin N))
    (M : Fin m → Fin N → ℚ) (w r : Fin m → ℚ) :
    chart T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)
      r (tip T a z M w ∘ Subtype.val) (tip T z a M w ∘ Subtype.val) =
    chart T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val) r
      (fun e ↦ w (a e) * paint M e (a e)) (fun e ↦ w (z e) * paint M e (z e)) := by
  funext e
  simp only [chart,column,Function.comp_apply,tip_term h]

end GroupOptimization.GeneralDeltaIP.ForestCode
