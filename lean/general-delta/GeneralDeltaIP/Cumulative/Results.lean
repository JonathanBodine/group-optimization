import GeneralDeltaChallenges.Cumulative
import Mathlib.Data.Finset.Max

/-! # Detecting a nonzero cell sum by cumulative sums -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset Function
open scoped Classical

variable {V K : Type} {r : V → V → Prop} {D : Finset V} {x y : V}

theorem mem_cone : x ∈ cone r D y ↔ x ∈ D ∧ r x y := mem_filter

theorem mem_cell : x ∈ cell r D y ↔ x ∈ D ∧ r x y ∧ r y x := mem_filter

private theorem cone_mono (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (h : r x y) : cone r D x ⊆ cone r D y := by
  intro z hz
  obtain ⟨mem, le⟩ := mem_cone.mp hz
  exact mem_cone.mpr ⟨mem, trans le h⟩

/-- The fibers of the map to principal lower sets are exactly the cells,
even when the preorder does not distinguish all vertices. -/
private theorem cone_fiber [DecidableEq V] (refl : ∀ a, r a a)
    (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (hx : x ∈ cone r D y) :
    (cone r D y).filter (fun z ↦ cone r D z = cone r D x) = cell r D x := by
  obtain ⟨mem, le⟩ := mem_cone.mp hx
  ext z
  rw [mem_filter, mem_cell]
  constructor
  · rintro ⟨hz, eq⟩
    have zm := (mem_cone.mp hz).1
    have zx : z ∈ cone r D x := eq ▸ (mem_cone.mpr ⟨zm, refl z⟩ : z ∈ cone r D z)
    have xz : x ∈ cone r D z := eq.symm ▸ (mem_cone.mpr ⟨mem, refl x⟩ : x ∈ cone r D x)
    exact ⟨zm, (mem_cone.mp zx).2, (mem_cone.mp xz).2⟩
  · rintro ⟨zm, zx, xz⟩
    exact ⟨mem_cone.mpr ⟨zm, trans zx le⟩,
      Subset.antisymm (cone_mono trans zx) (cone_mono trans xz)⟩

/-- Choose a smallest lower set whose top cell has nonzero sum.
Every other cell in it sums to zero, so the whole lower set works. -/
private theorem detect_cone [DecidableEq V] [AddCommGroup K] (f : V → K)
    (refl : ∀ a, r a a) (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (hx : x ∈ D) (nz : ∑ z ∈ cell r D x, f z ≠ 0) :
    ∃ y ∈ cone r D x, ∑ z ∈ cone r D y, f z ≠ 0 := by
  let A := (cone r D x).filter (fun v ↦ ∑ z ∈ cell r D v, f z ≠ 0)
  have start : x ∈ A := mem_filter.mpr ⟨mem_cone.mpr ⟨hx, refl x⟩, nz⟩
  obtain ⟨v, hv, least⟩ := A.exists_min_image (fun v ↦ (cone r D v).card) ⟨x, start⟩
  obtain ⟨vx, live⟩ := mem_filter.mp hv
  refine ⟨v, vx, ?_⟩
  have vv : v ∈ cone r D v := mem_cone.mpr ⟨(mem_cone.mp vx).1, refl v⟩
  have maps : ∀ w ∈ cone r D v, cone r D w ∈ (cone r D v).image (cone r D) :=
    fun _ hw ↦ mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to maps, sum_eq_single_of_mem _ (maps v vv)]
  · rwa [cone_fiber refl trans vv]
  · intro S hS ne
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hS
    rw [cone_fiber refl trans hw]
    by_contra bad
    have sub : cone r D w ⊆ cone r D v := cone_mono trans (mem_cone.mp hw).2
    have small := card_lt_card (show cone r D w ⊂ cone r D v from
      ⟨sub, fun rev ↦ ne (Subset.antisymm sub rev)⟩)
    exact small.not_ge (least w (mem_filter.mpr
      ⟨cone_mono trans (mem_cone.mp vx).2 hw, bad⟩))

/-- Replace cells by lower sets one coordinate at a time, using the
current singleton evaluations as the weights for that coordinate. -/
theorem cumulative : Cumulative := by
  intro I V K _ _ _ _ T add D r refl trans u mem nz
  let mix := fun (F : Finset I) (v : I → V) i ↦
    if i ∈ F then cone r (D i) (v i) else cell r (D i) (u i)
  have partialSums : ∀ F : Finset I, ∃ v : I → V,
      (∀ i, v i ∈ cone r (D i) (u i)) ∧ T (mix F v) ≠ 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨u, fun i ↦ mem_cone.mpr ⟨mem i, refl _⟩, ?_⟩
      simpa [mix] using nz
    | @insert i F fresh ih =>
      obtain ⟨v, inside, live⟩ := ih
      have orig : mix F v i = cell r (D i) (u i) := by simp [mix, fresh]
      rw [add _ i, orig] at live
      obtain ⟨w, hw, nonzero⟩ := detect_cone _ refl trans (mem i) live
      refine ⟨update v i w, ?_, ?_⟩
      · intro j
        by_cases eq : j = i
        · subst j
          rwa [update_self]
        · rw [update_of_ne eq]
          exact inside j
      · have eq : mix (insert i F) (update v i w) =
            update (mix F v) i (cone r (D i) w) := by
          funext j
          by_cases same : j = i
          · subst j
            simp [mix]
          · simp [mix, same]
        rw [eq, add _ i]
        simpa using nonzero
  obtain ⟨v, inside, live⟩ := partialSums univ
  exact ⟨v, fun i ↦ mem_cone.mp (inside i), by simpa [mix] using live⟩

end GroupOptimization.GeneralDeltaIP.PolyHit
