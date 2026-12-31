import GeneralDeltaIP.IntervalPins.Basic

/-!
# Locating a critical class above a pin

Inside a minimal effective W, extend the lower endpoint maximally
while omitting the pin. Then extend again to a maximal proper member
below W. The final difference is one implication class, and every
member of that class forces the pin.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

private theorem step (hu : U ∈ D.L) (hw : W ∈ D.L) (sub : U ⊆ W)
    (hz : Z ∈ D.L) {x : V} (hx : x ∈ W \ U) (hit : x ∈ Z) :
    U ∪ (W ∩ Z) ∈ D.L ∧ U ⊂ U ∪ (W ∩ Z) ∧ U ∪ (W ∩ Z) ⊆ W := by
  obtain ⟨xw, xu⟩ := mem_sdiff.mp hx
  exact ⟨join hu (meet hw hz), ⟨subset_union_left, fun le ↦
    xu (le (mem_union_right _ (mem_inter.mpr ⟨xw, hit⟩)))⟩,
    union_subset sub inter_subset_left⟩

private theorem omit_pin (hx : X ∈ D.L) (hw : W ∈ D.L) (xw : X ⊆ W)
    {v : V} (hv : v ∈ W \ X) :
    ∃ U ∈ D.L, X ⊆ U ∧ U ⊂ W ∧ ∀ x ∈ W \ U, D.Implies x v := by
  let candidates := D.L.filter fun U ↦ X ⊆ U ∧ U ⊆ W ∧ v ∉ U
  obtain ⟨vw, vx⟩ := mem_sdiff.mp hv
  obtain ⟨U, hu, max⟩ := candidates.exists_max_image card
    ⟨X, mem_filter.mpr ⟨hx, Subset.rfl, xw, vx⟩⟩
  obtain ⟨mu, xu, uw, vu⟩ := mem_filter.mp hu
  refine ⟨U, mu, xu, ⟨uw, fun le ↦ vu (le vw)⟩, ?_⟩
  intro x xin Z hz hit
  obtain ⟨mem, lt, le⟩ := step mu hw uw hz xin hit
  by_contra miss
  refine (card_lt_card lt).not_ge (max _ (mem_filter.mpr
    ⟨mem, xu.trans lt.1, le, ?_⟩))
  intro h
  exact (mem_union.mp h).elim vu fun inter ↦ miss (mem_inter.mp inter).2

private theorem cover (hu : U ∈ D.L) (hw : W ∈ D.L) (uw : U ⊂ W) :
    ∃ B ∈ D.L, U ⊆ B ∧ B ⊂ W ∧ ∀ x ∈ W \ B, ∀ y ∈ W \ B, D.Implies x y := by
  let candidates := D.L.filter fun B ↦ U ⊆ B ∧ B ⊂ W
  obtain ⟨B, hb, max⟩ := candidates.exists_max_image card
    ⟨U, mem_filter.mpr ⟨hu, Subset.rfl, uw⟩⟩
  obtain ⟨mb, ub, bw⟩ := mem_filter.mp hb
  refine ⟨B, mb, ub, bw, ?_⟩
  intro x xin y yin Z hz hit
  obtain ⟨mem, lt, le⟩ := step mb hw bw.1 hz xin hit
  obtain ⟨yw, yb⟩ := mem_sdiff.mp yin
  by_contra miss
  refine (card_lt_card lt).not_ge (max _ (mem_filter.mpr
    ⟨mem, ub.trans lt.1, le, ?_⟩))
  intro h
  exact (mem_union.mp (h yw)).elim yb fun inter ↦ miss (mem_inter.mp inter).2

variable [Fintype I]

theorem useful (hx : X ∈ D.L) (hw : W ∈ D.L) (xw : X ⊆ W) (wy : W ⊆ Y)
    (eff : D.Effective W)
    (minimal : ∀ B ∈ D.L, X ⊆ B → B ⊂ W → ¬ D.Effective B)
    {v : V} (hv : v ∈ W \ X) : D.Useful X Y v := by
  obtain ⟨U, hu, xu, uw, force⟩ := omit_pin hx hw xw hv
  obtain ⟨B, hb, ub, bw, same⟩ := cover hu hw uw
  obtain ⟨x, xin⟩ := sdiff_nonempty.mpr bw.2
  have outside : x ∈ W \ U := mem_sdiff.mpr
    ⟨(mem_sdiff.mp xin).1, fun h ↦ (mem_sdiff.mp xin).2 (ub h)⟩
  have crit : D.Critical x :=
    ⟨B, hb, W, hw, bw.1, xin, fun y hy ↦ ⟨same x xin y hy, same y hy x xin⟩,
      fun eq ↦ minimal B hb (xu.trans ub) bw (eq.mpr eff)⟩
  exact ⟨mem_sdiff.mpr ⟨wy (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩,
    x, mem_sdiff.mpr ⟨wy (mem_sdiff.mp outside).1, fun h ↦ (mem_sdiff.mp outside).2 (xu h)⟩,
    crit, Or.inl (force x outside)⟩

end GroupOptimization.GeneralDeltaIP.Packing.IntervalPins
