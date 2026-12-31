import GeneralDeltaIP.DirectedFeedback.Bramble
import GeneralDeltaIP.LiveCore.Results

/-! # Clearing the remaining components

Choose one surviving live core and extend it to a maximal strong set.
The bramble deletion makes this set cheap to clear. The region outside
the core has smaller packing limit. Each surviving live set has a strong
core covered by one of the two transversals.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Feedback

open Finset Packing BrambleWall

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Digraph V} {R A : Finset V} {a b t : ℕ}

private theorem component (ha : A ⊆ R) (strong : SimpleIsStronglyConnectedSet D A) :
    ∃ S ⊆ R, SimpleIsStronglyConnectedSet D S ∧ A ⊆ S ∧
      ∀ T ⊆ R, SimpleIsStronglyConnectedSet D T → T ⊆ S ∨ Disjoint S T := by
  have inside (T : Finset V) : Disjoint T (univ \ R) ↔ T ⊆ R := by
    constructor
    · intro h x hx
      by_contra out
      exact disjoint_left.mp h hx (mem_sdiff.mpr ⟨mem_univ _, out⟩)
    exact fun sub ↦ disjoint_sdiff.mono_left sub
  obtain ⟨S, hs, free, sub, maxS⟩ := maximal_strong strong_union strong ((inside A).mpr ha)
  exact ⟨S, (inside S).mp free, hs, sub, fun T ht st ↦ maxS T st ((inside T).mpr ht)⟩

theorem step (prev : Bound D a b)
    (avoid : ∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) :
    Bound D (a+1) (t + (b + b)) := by
  intro R lim
  obtain ⟨X, hx, cheap⟩ := deletion prev lim avoid
  by_cases done : ∀ S ⊆ R, Live D S → ¬ Disjoint S X
  · exact ⟨X, by omega, done⟩
  simp only [not_forall, not_not] at done
  obtain ⟨U, hu, live, free⟩ := done
  obtain ⟨A, sub, alive, strong⟩ := strong_core live
  have ha := sub.trans hu
  obtain ⟨S, hs, st, incl, maximal⟩ :=
    component (subset_sdiff.mpr ⟨ha, free.mono_left sub⟩) strong
  obtain ⟨Y, hy, hitY⟩ := cheap S hs st
  obtain ⟨Z, hz, hitZ⟩ := beside prev lim ha alive (R \ A) sdiff_subset disjoint_sdiff
  refine ⟨X ∪ (Y ∪ Z), ?_, ?_⟩
  · exact (card_union_le _ _).trans (add_le_add hx ((card_union_le _ _).trans (add_le_add hy hz)))
  intro W hw lw miss
  obtain ⟨T, ht, lt, stT⟩ := strong_core lw
  obtain ⟨dx, rest⟩ := disjoint_union_right.mp (miss.mono_left ht)
  obtain ⟨dy, dz⟩ := disjoint_union_right.mp rest
  rcases maximal T (subset_sdiff.mpr ⟨ht.trans hw, dx⟩) stT with h | h
  · exact hitY T h lt dy
  exact hitZ T (subset_sdiff.mpr ⟨ht.trans hw, (h.mono_left incl).symm⟩) lt dz

theorem bounded (t a : ℕ) :
    ∃ b : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      (∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) → Bound D a b := by
  induction a with
  | zero =>
    refine ⟨0, ?_⟩
    intro V _ _ D _ R lim
    refine ⟨∅, by simp, fun S hs live _ ↦ ?_⟩
    have := lim 1 (fun _ ↦ S) (fun _ ↦ ⟨hs, live⟩)
      (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ a ih =>
    obtain ⟨b, prev⟩ := ih
    exact ⟨t + (b + b), fun D avoid ↦ step (prev D avoid) avoid⟩

end GroupOptimization.GeneralDeltaIP.Flow.Feedback
