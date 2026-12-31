import GeneralDeltaIP.OneNetwork.Advances
import GeneralDeltaIP.ClearApproach.Results
import GeneralDeltaIP.SwitchTest.Results

/-! # One protected region supports both switches

A missing switch exposes a side on which small deletions prevent
opposite advances. The arrangement supplies two common starts
after all those deletions have been chosen. In one region both
advances are still possible, contradicting the obstruction.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

namespace OneNetwork

variable {V I : Type} [Fintype V] {f : I → Dart V} {c q w : ℕ}

theorem obstruction (W : Set V) (τ : Terminals V w)
    (clear : ∀ (A : Set V) (T : Finset (State V)),
      (∀ x ∈ T, ∀ y ∈ T, ¬ Connect f A x (mate y)) →
        ∃ Y : Finset V, Y.card ≤ c ∧ ∀ x ∈ T, ∀ y,
          ¬ (Advance f (A \ (Y : Set V)) x y ∧ Advance f (A \ (Y : Set V)) y x))
    (fail : ¬ Switches (outsideGraph f W τ) τ q) :
    ∃ d, ∃ Z : Finset V, Z.card ≤ q+c ∧
      ∀ x, approach f W (terminals τ d) Z x → ∀ y,
        ¬ (Advance f (openSites W Z) x y ∧ Advance f (openSites W Z) y x) := by
  obtain ⟨d, miss⟩ := not_forall.mp fail
  have negative := mt (switchTest f W τ d q) miss
  obtain ⟨X, no⟩ := not_forall.mp negative
  obtain ⟨small, none⟩ := not_imp.mp no
  let T := univ.filter (approach f W (terminals τ d) X)
  have avoid : ∀ x ∈ T, ∀ y ∈ T, ¬ Connect f (openSites W X) x (mate y) := by
    intro x hx y hy path
    exact none ⟨x, y, (mem_filter.mp hx).2, (mem_filter.mp hy).2, path⟩
  obtain ⟨Y, size, stop⟩ := clear _ _ avoid
  refine ⟨d, X ∪ Y, (card_union_le _ _).trans (Nat.add_le_add small.le size), ?_⟩
  rintro x ⟨t, mem, live, move⟩
  have reach : x ∈ T := mem_filter.mpr ⟨mem_univ _, t, mem,
    fun h ↦ live (mem_union_left _ h),
    move_mono move (fun _ h ↦ ⟨h.1, fun hx ↦ h.2 (mem_union_left _ hx)⟩)⟩
  have eq : openSites W (X ∪ Y) = openSites W X \ (Y : Set V) := by
    ext v
    simp [openSites, and_assoc]
  rw [eq]
  exact stop x reach

end OneNetwork

theorem oneNetwork : OneNetwork := by
  intro a q
  obtain ⟨c, clear⟩ := clearApproach a
  refine ⟨q+c, 2*(q+c+2)+1, ?_⟩
  intro I V _ _ f k limited arrangement
  obtain ⟨w, W, τ, apart, setup, trips⟩ := arrangement
  by_contra no
  have fail (i) : ¬ Switches (outsideGraph f (W i) (τ i)) (τ i) q :=
    fun switches ↦ no ⟨w, W i, τ i, _, (setup i).1, (setup i).2,
      outside_display f _ _, fun _ _ h ↦ h.2, switches⟩
  choose d Y size stop using fun i ↦ OneNetwork.obstruction (W i) (τ i)
    (clear f limited) (fail i)
  obtain ⟨E, u, P, cost, trip⟩ := trips Y size
  obtain ⟨i, both⟩ := OneNetwork.advances trip apart cost (by omega)
  exact stop i _ (trip.entry (d i) i) _ ⟨both _, by simpa using both (!(d i))⟩

end GroupOptimization.GeneralDeltaIP.Flow
