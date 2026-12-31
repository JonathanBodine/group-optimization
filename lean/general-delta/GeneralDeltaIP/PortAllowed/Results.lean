import GeneralDeltaChallenges.PortLinks
import GeneralDeltaIP.ReadingRoots.Results

/-! # Signed simple rows give allowed dart values -/

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset GroupOptimization.GeneralDeltaIP.Flow Gain.Reading
open Stable.Clause (Literal)
open Stable.Box (act)

variable {t : ℕ}

private theorem unit_abs (i : Literal (Fin t)) (k : Fin t) :
    |unit i k| = if k = i.1 then 1 else 0 := by
  by_cases h : k = i.1 <;> cases b : i.2 <;> simp [unit,act,h,b]

private theorem unit_mass (i : Literal (Fin t)) : mass (unit i) = 1 := by
  simp [mass,unit_abs]

theorem ternary : Ternary := by
  rintro t x (rfl | ⟨i,rfl⟩ | ⟨i,j,ne,rfl⟩)
  · simp [mass]
  · rw [unit_mass]
    exact ⟨by decide,fun k ↦ by rw [unit_abs]; split <;> decide⟩
  constructor
  · calc
      _ ≤ mass (unit i) + mass (unit j) := by
        rw [mass,mass,mass,← sum_add_distrib]
        exact sum_le_sum fun k _ ↦ abs_add_le _ _
      _ = 2 := by norm_num [unit_mass]
  intro k
  refine (abs_add_le (unit i k) (unit j k)).trans ?_
  rw [unit_abs,unit_abs]
  by_cases h : k = i.1
  · subst k
    simp [ne]
  simp [h]
  split <;> decide

/-- The second literal is reversed because a dart subtracts its head. -/
private theorem dart_value (i j : Literal (Fin t)) (ne : i.1 ≠ j.1) :
    (Dart.mk i (mate j) ne).val = unit i + unit j := by
  have rev : atom (mate j) = -unit j := by
    funext k
    by_cases h : k = j.1 <;> cases b : j.2 <;> simp [atom,mate,sgn,unit,act,h,b]
  change atom i - atom (mate j) = _
  rw [rev,sub_neg_eq_add]
  exact congrArg (· + unit j) (show atom i = unit i by
    funext k
    simp [atom,unit,sgn,act])

theorem allowedRows : AllowedRows := by
  rintro N t A simple z (rfl | ⟨e,rfl⟩)
  · simp [Allowed,mass]
  have h := simple_signs A simple e
  refine ⟨(ternary h).1,fun two ↦ ?_⟩
  rcases h with zero | ⟨i,eq⟩ | ⟨i,j,ne,eq⟩
  · simp [zero,mass] at two
  · rw [eq,unit_mass] at two
    contradiction
  exact ⟨⟨i,mate j,ne⟩,⟨e,eq.trans (dart_value i j ne).symm⟩,(dart_value i j ne).trans eq.symm⟩

end GroupOptimization.GeneralDeltaIP.PortLinks
