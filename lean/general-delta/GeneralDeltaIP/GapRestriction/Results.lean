import GeneralDeltaChallenges.ShortGaps
import GeneralDeltaIP.CutHeight.Order

/-!
# Restricting an effective cut to a barrier gap

Minimize the width of a barrier interval carrying an effective cut
that agrees with the original on its variable vertices. An interior
barrier has value zero, so uncrossing leaves at least one effective
side and strictly decreases the width.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

namespace GapRestriction

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
  {D : CutSystem I V G} {Z U M : Finset V}

/-- Each local uncrossing preserves the sum of the two values. -/
theorem split (hu : U ∈ D.L) (eff : D.Effective U) (anchor : D.Anchor M) :
    D.Effective (U ∩ M) ∨ D.Effective (U ∪ M) := by
  obtain ⟨a, ha, nz⟩ := eff
  obtain ⟨hm, quiet, b, hb, _⟩ := anchor
  have zero : (∑ i, (b i).2) = 0 := by_contra fun ne ↦ quiet ⟨b, hb, ne⟩
  choose c hc d hd eq using fun i ↦ D.uncross i U hu M hm _ (ha i) _ (hb i)
  have val (i) : (c i).2 + (d i).2 = (a i).2 + (b i).2 := congrArg Prod.snd (eq i)
  have total := sum_congr (s₁ := univ) rfl fun i _ ↦ val i
  rw [sum_add_distrib, sum_add_distrib, zero, add_zero] at total
  by_cases left : (∑ i, (c i).2) = 0
  · exact Or.inr ⟨d, hd, by omega⟩
  exact Or.inl ⟨c, hc, left⟩

def Carries (D : CutSystem I V G) (Z X Y : Finset V) : Prop :=
  ∃ U ∈ D.L, X ⊆ U ∧ U ⊆ Y ∧ D.Effective U ∧ ∀ v ∈ Y \ X, v ∈ U ↔ v ∈ Z

theorem shrink {X Y : Finset V} (h : Carries D Z X Y) (anchor : D.Anchor M)
    (xm : X ⊆ M) (my : M ⊆ Y) :
    Carries D Z X M ∨ Carries D Z M Y := by
  obtain ⟨U, hu, xu, uy, eff, agree⟩ := h
  rcases split hu eff anchor with low | high
  · refine Or.inl ⟨U ∩ M, CutSystem.meet_mem hu anchor.1, subset_inter xu xm,
      inter_subset_right, low, ?_⟩
    intro v hv
    obtain ⟨vm, vx⟩ := mem_sdiff.mp hv
    rw [mem_inter, and_iff_left vm]
    exact agree v (mem_sdiff.mpr ⟨my vm, vx⟩)
  refine Or.inr ⟨U ∪ M, CutSystem.join_mem hu anchor.1, subset_union_right,
    union_subset uy my, high, ?_⟩
  intro v hv
  obtain ⟨vy, vm⟩ := mem_sdiff.mp hv
  rw [mem_union, or_iff_left vm]
  exact agree v (mem_sdiff.mpr ⟨vy, fun vx ↦ vm (xm vx)⟩)

end GapRestriction

open GapRestriction

theorem gapRestriction : GapRestriction := by
  classical
  intro G V I _ _ _ _ D F bars Z hz eff
  let candidates := (F ×ˢ F).filter fun p ↦ Carries D Z p.1 p.2
  have initial : (∅, univ) ∈ candidates :=
    mem_filter.mpr ⟨mem_product.mpr ⟨bars.empty, bars.full⟩, Z, hz,
      empty_subset _, subset_univ _, eff, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨⟨X, Y⟩, mem, min⟩ := candidates.exists_min_image
    (fun p ↦ p.2.card - p.1.card) ⟨_, initial⟩
  obtain ⟨pair, carry⟩ := mem_filter.mp mem
  obtain ⟨hx, hy⟩ := mem_product.mp pair
  have xy : X ⊆ Y := by
    obtain ⟨_, _, xu, uy, _⟩ := carry
    exact xu.trans uy
  refine ⟨X, Y, ⟨hx, hy, xy, ?_⟩, carry⟩
  intro M hm
  by_contra! interior
  have xm : X ⊂ M := ⟨(bars.chain X hx M hm).resolve_right interior.1, interior.1⟩
  have my : M ⊂ Y := ⟨(bars.chain M hm Y hy).resolve_right interior.2, interior.2⟩
  have := card_lt_card xm
  have := card_lt_card my
  rcases shrink carry (bars.safe M hm) xm.1 my.1 with low | high
  · have le : Y.card - X.card ≤ M.card - X.card :=
      min (X, M) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hm⟩, low⟩)
    omega
  have le : Y.card - X.card ≤ Y.card - M.card :=
    min (M, Y) (mem_filter.mpr ⟨mem_product.mpr ⟨hm, hy⟩, high⟩)
  omega

end GroupOptimization.GeneralDeltaIP.Packing
