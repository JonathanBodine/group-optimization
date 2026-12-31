import GeneralDeltaChallenges.ReachCode

/-! # The reachable set stabilizes within the number of vertices -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {W : Type} [Fintype W] {D : Finset (W × W)} {s t : W} {k : ℕ}

private theorem visit_next (h : t ∈ visit D s k) : t ∈ visit D s (k+1) :=
  mem_filter.mpr ⟨mem_univ _, .inl h⟩

private theorem visit_sound (h : t ∈ visit D s k) : CanReach D s t := by
  induction k generalizing t with
  | zero =>
    have eq : t = s := mem_singleton.mp h
    rw [eq]
    exact .refl
  | succ k ih =>
    rw [visit] at h
    rcases (mem_filter.mp h).2 with old | ⟨u, hu, edge⟩
    · exact ih old
    exact .tail (ih hu) edge

private theorem visit_growth (path : CanReach D s t) (miss : t ∉ visit D s k) :
    k+1 ≤ (visit D s k).card := by
  induction k with
  | zero => simp [visit]
  | succ k ih =>
    have strict : visit D s k ⊂ visit D s (k+1) := by
      refine ⟨fun _ h ↦ visit_next h, fun back ↦ miss ?_⟩
      have start : s ∈ visit D s (k+1) := by
        have base : s ∈ visit D s 0 := mem_singleton_self _
        exact (monotone_nat_of_le_succ (f := visit D s) (fun _ _ h ↦ visit_next h)
          (Nat.zero_le _) base)
      clear miss ih
      induction path with
      | refl => exact start
      | tail _ edge prev =>
        rw [visit]
        exact mem_filter.mpr ⟨mem_univ _, .inr ⟨_, back prev, edge⟩⟩
    exact Nat.succ_le_of_lt ((ih (fun h ↦ miss (visit_next h))).trans_lt (card_lt_card strict))

theorem visitAll : VisitAll := by
  intro W _ L D s t
  refine ⟨visit_sound, fun path ↦ ?_⟩
  by_contra miss
  have bound := (visit_growth path miss).trans (card_le_univ _)
  rw [← Fintype.card_congr L.e, Fintype.card_fin] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Stable
