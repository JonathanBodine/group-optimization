import GeneralDeltaIP.TerminalCorner.Basic
import GeneralDeltaIP.TerminalPaths.Results
import GeneralDeltaIP.TerminalAvoid.Results

/-! # Linking the four ends is impossible without the last edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}
variable [Fintype K]

theorem Fan.active (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (hx : x ∈ outside S H \ {e}) : h (p x) ≠ 0 := by
  intro zero
  have eq : p x = 0 := d.inj (Near.member (fan.in_drop hx))
    (Submodule.zero_mem (whole (drop S e p) Q)) (zero.trans (map_zero _).symm)
  rw [fan.pivot.shifts x hx.1] at eq
  exact hx.2 ((eq_neg_of_add_eq_zero_left eq).trans (minus_eq _))

theorem blockCross : BlockCross := by
  intro K _ _ _ M V _ _ S Q H e p t h pub tr fan d a b c cross
  let W := window S H p a b
  have sketch : Sketch W Q t h := d.restrict (fan.window_sub cross)
  have hx : a+b ∈ whole W Q := Submodule.mem_sup_right (fan.only_window cross)
  rcases fourPaths W Q t h sketch _ hx cross.four with bad|⟨g,inner⟩
  · exact bad
  have miss := avoidFour W Q t h sketch _ hx cross.four g inner
  have ends := fan.supports cross d
  have sub : internal W h g ⊆ S ∩ (H : Set K) := by
    intro y hy
    rcases hy.1 with stay|eq|eq
    · exact stay
    · subst y
      exact (miss _ hy (fan.active d cross.on.1) (by rw [ends]; exact Set.subset_union_left)).elim
    change y = p b at eq
    subst y
    exact (miss _ hy (fan.active d cross.on.2.1) (by rw [ends]; exact Set.subset_union_right)).elim
  have line : IsLine S H (a+b) := by
    obtain ⟨ha,hb,_⟩ := cross.on
    exact ⟨{a} ∪ {b},Set.union_subset (Set.singleton_subset_iff.mpr ha.1.1)
      (Set.singleton_subset_iff.mpr hb.1.1),
      RimTrace.two ha.1.2 hb.1.2 (fan.pivot.toHyper.cross hb.1 ha.1)⟩
  exact (obstruct W Q t h sketch pub _ hx g inner
    (traceLine S _ Q H t _ tr (sub.trans Set.inter_subset_left)
      (Submodule.span_le.mpr (sub.trans Set.inter_subset_right)) fan.pivot.public_le line)).elim

end GroupOptimization.GeneralDeltaIP.Terminal
