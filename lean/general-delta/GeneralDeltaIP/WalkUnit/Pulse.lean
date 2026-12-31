import GeneralDeltaIP.WalkUnit.Ends

/-! # A minimal set of arcs carries exactly one unit -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {W : Type} {D : Finset (W × W)} {s t x y : W}

private theorem last_arc (h : CanReach D s t) : s = t ∨ ∃ x, (x,t) ∈ D := by
  cases h with
  | refl => exact .inl rfl
  | tail _ edge => exact .inr ⟨_, edge⟩

private theorem pulse_erase (edge : (x,y) ∈ D) (u v : W) :
    pulse D u v = pulse (D.erase (x,y)) u v + if u = x ∧ v = y then 1 else 0 := by
  by_cases hu : u = x
  · subst u
    by_cases hv : v = y
    · subst v
      simp [pulse, edge]
    simp [pulse, hv]
  simp [pulse, hu]

private theorem divergence [Fintype W] (edge : (x,y) ∈ D) (u : W) :
    ∑ v, (pulse D u v - pulse D v u) =
      (∑ v, (pulse (D.erase (x,y)) u v - pulse (D.erase (x,y)) v u)) +
      (if u = x then 1 else 0) - (if u = y then 1 else 0) := by
  have out : (∑ v, if u = x ∧ v = y then (1 : ℤ) else 0) = if u = x then 1 else 0 := by
    by_cases h : u = x <;> simp [h]
  have incoming : (∑ v, if v = x ∧ u = y then (1 : ℤ) else 0) = if u = y then 1 else 0 := by
    by_cases h : u = y <;> simp [h]
  simp only [pulse_erase edge, sum_sub_distrib, sum_add_distrib, out, incoming]
  omega

theorem thinPulse : ThinPulse := by
  intro W _ D s t h u
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    rcases last_arc h.1 with rfl | ⟨x, edge⟩
    · have empty : D = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ h.2 e he .refl
      simp [empty, pulse]
    rw [divergence edge, ih _ (erase_ssubset edge) (h.dropLast edge)]
    omega

end GroupOptimization.GeneralDeltaIP.Stable
