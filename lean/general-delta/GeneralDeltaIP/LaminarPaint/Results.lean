import GeneralDeltaChallenges.LaminarColors
import GeneralDeltaIP.LaminarBasics.Results

/-! # Combining laminar arrays supported on disjoint zones -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations Function
open scoped Classical

private theorem tag_of_mem_zone {I J : Type} {f : J → Bits I} {R : Set J}
    {P Q : Set (Set I)} {K A : Set I} {x : I} (apart : parts P) (ha : A ∈ P)
    (hx : x ∈ A) (hit : x ∈ zone f R P K Q) : tag f R P K A x = Q := by
  obtain ⟨B, hb, bx, eq⟩ := hit
  have same : A = B := by
    by_contra ne
    exact Set.disjoint_left.mp (apart ha hb ne) hx bx
  exact same.symm ▸ eq

theorem paint_of_zones (one : OneZone) (arrays : ZoneArray) : Paint := by
  intro I J _ _ f R U P K apart good fit rows cols
  have select (i) (hi : i ∈ R) :
      ∃ Q, ∀ A ∈ P, ∀ x, varies f R U P K i A x → tag f R P K A x = Q := by
    by_cases hit : ∃ B ∈ P, ∃ y, varies f R U P K i B y
    · obtain ⟨B, hb, y, hy⟩ := hit
      exact ⟨tag f R P K B y, fun A ha x hx ↦
        one f R U P K apart fit rows cols i hi A ha x hx B hb y hy⟩
    exact ⟨∅, fun A ha x hx ↦ (hit ⟨A, ha, x, hx⟩).elim⟩
  choose! q assigned using select
  choose g lam inside fixed using arrays f R P K apart good fit cols
  refine ⟨fun i ↦ g (q i) i, ?_, ?_, ?_⟩
  · intro i hi j hj
    change Interpolation.nested (g (q i) i) (g (q j) j)
    by_cases same : q i = q j
    · rw [same]
      exact lam (q j) i hi j hj
    right
    right
    apply Set.disjoint_left.mpr
    intro x xi xj
    obtain ⟨A, ha, hx, eq⟩ := inside (q i) i hi xi
    exact same (eq.symm.trans (tag_of_mem_zone apart ha hx (inside (q j) j hj xj)))
  · intro i hi x hx
    obtain ⟨A, ha, hit, _⟩ := inside (q i) i hi hx
    exact ⟨A, ha, hit⟩
  intro i hi A ha x hx y hy code
  by_cases hit : tag f R P K A x = q i
  · exact fixed (q i) i hi A ha x ⟨hx, A, ha, hx, hit⟩
      y ⟨hy, A, ha, hy, code.1.symm.trans hit⟩
  have eq : f i x = f i y := by
    by_contra diff
    exact hit (assigned i hi A ha x ⟨hx, y, hy, code, diff⟩)
  have zeroX : g (q i) i x = 0 := by
    by_contra nz
    exact hit (tag_of_mem_zone apart ha hx (inside (q i) i hi nz))
  have zeroY : g (q i) i y = 0 := by
    by_contra nz
    exact hit (code.1.trans (tag_of_mem_zone apart ha hy (inside (q i) i hi nz)))
  simp only [eq, zeroX, zeroY]

end GroupOptimization.GeneralDeltaIP.Laminar
