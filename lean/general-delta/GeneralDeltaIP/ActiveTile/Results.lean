import GeneralDeltaChallenges.ActiveTile
import GeneralDeltaIP.ProfileCones.Results
import GeneralDeltaIP.Cumulative.Results
import GeneralDeltaIP.DifferenceBlocks.Results

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K] {J S : Finset V}
  {f : Finset V → K} {d : ℕ}

private theorem reindex (deg : Degree d f) (e : Fin d ≃ ↥J) (D : V → Finset V) :
    sieve f univ S (fun i ↦ D (e i)) = sieve f J S D := by
  obtain ⟨w, _, law⟩ := deg
  rw [funext law, sift, sift]
  apply sum_congr rfl
  intro X _
  have eq : Hits univ (fun i ↦ D (e i)) X ↔ Hits J D X := by
    constructor
    · intro h j hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j,hj⟩
      simpa [hi] using h i (mem_univ i)
    exact fun h i _ ↦ h _ (e i).property
  simp only [eq]

private theorem activeCones {u : Fin d → V} {D : Fin d → Finset V} {r : V → V → Prop}
    (deg : Degree (Fintype.card (Fin d)) f) (ap : Apart univ D)
    (refl : ∀ x, r x x) (trans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (mem : ∀ i, u i ∈ D i) (active : top f (fun i ↦ cell r (D i) (u i)) ≠ 0) :
    ∃ v : Fin d → V, (∀ i, v i ∈ D i ∧ r (v i) (u i)) ∧
      top f (fun i ↦ cone r (D i) (v i)) ≠ 0 := by
  let T := fun X : Fin d → Finset V ↦ top f (fun i ↦ D i ∩ X i)
  have cells (i) : D i ∩ cell r (D i) (u i) = cell r (D i) (u i) :=
    inter_eq_right.mpr (fun _ h ↦ (mem_cell.mp h).1)
  have nz : T (fun i ↦ cell r (D i) (u i)) ≠ 0 := by
    simpa only [T, cells] using active
  obtain ⟨v, hv, live⟩ := cumulative T (topAdditive deg ap) D r refl trans u mem nz
  have cones (i) : D i ∩ cone r (D i) (v i) = cone r (D i) (v i) :=
    inter_eq_right.mpr (fun _ h ↦ (mem_cone.mp h).1)
  exact ⟨v, hv, by simpa only [T, cones] using live⟩

theorem activeTile : ActiveTile := by
  intro V K _ _ _ L F M B S J f d h nonneg bound deg up us sub js size inc nz
  let e : Fin d ≃ ↥J := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let u (i : Fin d) := (e i).val
  let R := rows L F
  have present (i) : u i ∈ S := js (e i).property
  have incomparable (i j) (p : higher R (u i) (u j)) : i = j :=
    e.injective (Subtype.ext (inc _ (e i).property _ (e j).property p))
  obtain ⟨O, D, ob, ap, slots, offers⟩ :=
    profileCones h nonneg bound up (fun i ↦ sub (present i)) incomparable
  have deg' : Degree (Fintype.card (Fin d)) f := by simpa using deg
  have live : top f (fun i ↦ cell (higher R) (D i) (u i)) ≠ 0 := by
    have eq : (fun i ↦ cell (higher R) (D i) (u i)) =
        (fun i ↦ profile R (u i)) := funext fun i ↦ (slots i).2.2.2
    have sep : Apart univ (fun i ↦ profile R (u i)) :=
      fun i _ j _ ne ↦ profile_disjoint (fun p ↦ ne (incomparable i j p))
    rw [eq, ← anchorFree deg' sep (fun i ↦ us.profile_subset (present i)),
      reindex deg e (profile R)]
    exact nz
  obtain ⟨v, hv, active⟩ := activeCones deg' ap (higher.refl R)
    (fun _ _ _ a b ↦ a.trans b) (fun i ↦ (slots i).1) live
  let W i := cone (higher R) (D i) (v i)
  have wd (i) : W i ⊆ D i := fun _ hw ↦ (mem_cone.mp hw).1
  refine ⟨⟨O, W⟩, ⟨union_subset ob ?_, ap.mono wd,
    fun i ↦ (slots i).2.2.1.mono_right (wd i), active⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, xi⟩ := mem_biUnion.mp hx
    exact (slots i).2.1 (wd i xi)
  intro A
  simpa only [Fintype.card_fin, Tile.cut, W, R] using offers v hv A

end GroupOptimization.GeneralDeltaIP.PolyHit
