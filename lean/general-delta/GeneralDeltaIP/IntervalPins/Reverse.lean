import GeneralDeltaIP.IntervalPins.Basic

/-!
# Complementing a cut system

Complement reverses intersections and unions, so the two uncrossed
choices exchange roles. Implication also reverses. Critical classes
and usefulness therefore transfer back across the reversed interval.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

def reverse (D : CutSystem I V G) : CutSystem I V G where
  L := univ.filter fun U ↦ Uᶜ ∈ D.L
  ring := by
    constructor
    · intro U hu W hw
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (U ∪ W)ᶜ ∈ D.L
      rw [compl_union]
      exact meet (mem_filter.mp hu).2 (mem_filter.mp hw).2
    intro U hu W hw
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (U ∩ W)ᶜ ∈ D.L
    rw [compl_inter]
    exact join (mem_filter.mp hu).2 (mem_filter.mp hw).2
  empty := by simp [D.full]
  full := by simp [D.empty]
  scope := D.scope
  size := D.size
  A i U := D.A i Uᶜ
  offers := fun i _ hu ↦ D.offers i _ (mem_filter.mp hu).2
  depends := by
    intro i U hu W hw eq
    apply D.depends i _ (mem_filter.mp hu).2 _ (mem_filter.mp hw).2
    ext v
    have h := Iff.of_eq (congrArg (fun R ↦ v ∈ R) eq)
    simp only [mem_inter, mem_compl] at h ⊢
    tauto
  uncross := by
    intro i U hu W hw a ha b hb
    obtain ⟨c, hc, d, hd, eq⟩ := D.uncross i _ (mem_filter.mp hu).2 _
      (mem_filter.mp hw).2 a ha b hb
    rw [compl_inter, compl_union]
    exact ⟨d, hd, c, hc, (add_comm d c).trans eq⟩

theorem mem_reverse : U ∈ (reverse D).L ↔ Uᶜ ∈ D.L := by simp [reverse]

theorem back {x y : V} (imp : (reverse D).Implies x y) : D.Implies y x := by
  intro Z hz hy
  by_contra miss
  have mem : Zᶜ ∈ (reverse D).L := mem_reverse.mpr (by simpa using hz)
  exact mem_compl.mp (imp _ mem (mem_compl.mpr miss)) hy

private theorem flip {x : V} : x ∈ Uᶜ \ Wᶜ ↔ x ∈ W \ U := by
  simp only [mem_sdiff, mem_compl, not_not, and_comm]

variable [Fintype I]

theorem critical {x : V} (crit : (reverse D).Critical x) : D.Critical x := by
  obtain ⟨U, hu, W, hw, uw, hit, same, change⟩ := crit
  refine ⟨Wᶜ, mem_reverse.mp hw, Uᶜ, mem_reverse.mp hu, compl_subset_compl.mpr uw,
    flip.mpr hit, ?_, fun eq ↦ change eq.symm⟩
  intro y hy
  obtain ⟨xy, yx⟩ := same y (flip.mp hy)
  exact ⟨back yx, back xy⟩

theorem reverse_useful {v : V} (h : (reverse D).Useful Yᶜ Xᶜ v) : D.Useful X Y v := by
  obtain ⟨hv, x, hx, crit, imp⟩ := h
  exact ⟨flip.mp hv, x, flip.mp hx, critical crit, imp.symm.imp back back⟩

theorem reverse_safe (h : D.Safe X Y Y) : (reverse D).Safe Yᶜ Xᶜ Yᶜ := by
  obtain ⟨quiet, a, ha, zero⟩ := h
  have eq : (Yᶜ)ᶜ = Y := compl_compl _
  refine ⟨show ¬ D.Effective (Yᶜ)ᶜ by rwa [eq], a,
    show D.Admits (Yᶜ)ᶜ a by rwa [eq], ?_⟩
  intro Z hz yz zx
  exact zero _ (mem_reverse.mp hz)
    (by simpa using compl_subset_compl.mpr zx)
    (by simpa using compl_subset_compl.mpr yz)

end GroupOptimization.GeneralDeltaIP.Packing.IntervalPins
