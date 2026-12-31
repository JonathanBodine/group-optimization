import GeneralDeltaChallenges.WalkUnit

/-! # Every indispensable arc has a reachable tail and leads to the target -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {W : Type} {D E : Finset (W × W)} {s t u v : W}

theorem CanReach.mono (h : CanReach D s t) (sub : D ⊆ E) : CanReach E s t := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih (sub edge)

/-- Stop at the first occurrence of the specified arc, if any. -/
private theorem first_use (h : CanReach D s t) (u v : W) :
    CanReach (D.erase (u,v)) s t ∨
      CanReach (D.erase (u,v)) s u ∧ CanReach D v t := by
  induction h with
  | refl => exact .inl .refl
  | @tail a b _ edge ih =>
    rcases ih with avoid | ⟨before, after⟩
    · by_cases eq : (a,b) = (u,v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .inr ⟨avoid, .refl⟩
      exact .inl (.tail avoid (mem_erase.mpr ⟨eq, edge⟩))
    exact .inr ⟨before, .tail after edge⟩

theorem thinEnds : ThinEnds := by
  intro W D s t thin u v edge
  obtain ⟨before, after⟩ := (first_use thin.1 u v).resolve_left (thin.2 _ edge)
  exact ⟨before.mono (erase_subset _ _), after⟩

theorem Thin.dropLast (h : Thin D s t) (edge : (u,t) ∈ D) :
    Thin (D.erase (u,t)) s u := by
  have use := (first_use h.1 u t).resolve_left (h.2 _ edge)
  refine ⟨use.1, ?_⟩
  intro e he path
  obtain ⟨ne, mem⟩ := mem_erase.mp he
  have sub : (D.erase (u,t)).erase e ⊆ D.erase e :=
    fun _ m ↦ mem_erase.mpr ⟨(mem_erase.mp m).1, (mem_erase.mp (mem_erase.mp m).2).2⟩
  exact h.2 e mem (.tail (path.mono sub) (mem_erase.mpr ⟨ne.symm, edge⟩))

end GroupOptimization.GeneralDeltaIP.Stable
