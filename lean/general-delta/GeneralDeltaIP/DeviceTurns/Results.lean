import GeneralDeltaIP.DeviceTurns.Basic
import GeneralDeltaIP.DeviceParity.Results
import GeneralDeltaIP.MarkLayout.Cost

/-! # Comparing flags and distance across disjoint triangle replacements -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Function Finset Relations
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {C E : Type} {r : C → Fin 3 → E} {J : Finset C} {W : Space E}

theorem turn_empty (r : C → Fin 3 → E) : turn r ∅ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [turn]

theorem turnFlags_of_star (star : StarFlags) : TurnFlags := by
  intro E C _ W r J apart free
  induction J using Finset.induction_on with
  | empty => rw [turn_empty,Submodule.map_id]
  | @insert i J hi ih =>
    have sub : J ⊆ insert i J := subset_insert _ _
    have prev := ih (apart.mono sub) (fun j hj ↦ free j (sub hj))
    have next : shift (r i) ∈ W.map (turn r J) :=
      ⟨_,free i (mem_insert_self i J),apart.turn_shift hi⟩
    rw [apart.turn_insert hi,Submodule.map_comp]
    exact (star _ _ (apart.1 i (mem_insert_self i J)) next).trans prev

/-- Expanding each triangle in reverse order preserves regularity because
an expansion leaves all remaining parity equations unchanged. -/
theorem Even.regular_comap [Fintype E] (even : Even W r J) (apart : Apart r J)
    (reg : Regular W) : Regular (W.comap (turn r J)) := by
  induction J using Finset.induction_on generalizing W with
  | empty =>
    rw [turn_empty]
    exact reg
  | @insert i J hi ih =>
    have sub : J ⊆ insert i J := subset_insert _ _
    have mem := mem_insert_self i J
    have next := triangleRegular W (r i) (apart.1 i mem) (even i mem) reg
    have ev : Even (W.comap (omitOne (r i))) r J := by
      intro j hj x hx
      have dis := apart.2 j (sub hj) i mem (fun eq ↦ hi (eq ▸ hj))
      have same (a) : omitOne (r i) x (r j a) = x (r j a) := by
        have out := Set.disjoint_left.mp dis (Set.mem_range_self a)
        rw [omitOne_apply,shift,Set.indicator_of_notMem out,mul_zero,add_zero]
      simpa only [parity,same] using even j (sub hj) (omitOne (r i) x) hx
    rw [apart.turn_insert hi]
    exact ih ev (apart.mono sub) next

theorem turnDistance : TurnDistance := by
  intro E C _ W r J apart free
  obtain ⟨R,reg,even,dist⟩ := correctParity _ r J (apart.turn_even W)
  have cost := Mark.distance_comap (turn r J) (W.map (turn r J)) R
  rw [free.comap_turn] at cost
  exact ((even.regular_comap apart reg).bound W).trans (cost.trans dist)

end GroupOptimization.GeneralDeltaIP.Device
