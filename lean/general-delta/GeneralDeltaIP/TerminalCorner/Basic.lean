import GeneralDeltaChallenges.TerminalCorner
import GeneralDeltaIP.TerminalBlock.Results
import GeneralDeltaIP.TerminalPivot.Results

/-! # The projected spokes and the hyperplane columns -/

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

omit [Fintype K] in
theorem Crossing.on {W : Type} {f : K →ₗ[ZMod 2] Bits W}
    (cross : Crossing S H e f a b c) :
    a ∈ outside S H \ {e} ∧ b ∈ outside S H \ {e} ∧ c ∈ outside S H \ {e} := by
  rw [cross.triple]
  simp

theorem Fan.in_drop (_fan : Fan S Q H e p) (hx : x ∈ outside S H \ {e}) :
    p x ∈ drop S e p := ⟨x,⟨hx.1.1,hx.2⟩,rfl⟩

theorem Fan.inside (fan : Fan S Q H e p) (hx : x ∈ S) (mem : x ∈ H) :
    x ∈ drop S e p := by
  have ne : x ≠ e := fun eq ↦ fan.pivot.mem.2 (eq ▸ mem)
  exact ⟨x,⟨hx,ne⟩,fan.pivot.fixes _ mem⟩

theorem Fan.window_sub (fan : Fan S Q H e p) (cross : Crossing S H e h a b c) :
    window S H p a b ⊆ drop S e p := by
  rintro x (⟨hx,mem⟩|eq|eq)
  · exact fan.inside hx mem
  · exact eq.symm ▸ fan.in_drop cross.on.1
  exact eq.symm ▸ fan.in_drop cross.on.2.1

theorem Fan.all_drop (fan : Fan S Q H e p) (cross : Crossing S H e h a b c) :
    drop S e p = insert (p c) (window S H p a b) := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset (fan.in_drop cross.on.2.2)
    (fan.window_sub cross))
  rintro _ ⟨x,hx,rfl⟩
  by_cases mem : x ∈ H
  · rw [fan.pivot.fixes _ mem]
    exact .inr (.inl ⟨hx.1,mem⟩)
  have hit : x ∈ outside S H \ {e} := ⟨⟨hx.1,mem⟩,hx.2⟩
  rw [cross.triple] at hit
  rcases hit with hx|hx|hx <;> simp [window,show x = _ from hx]

theorem Fan.add (fan : Fan S Q H e p) (hx : x ∈ outside S H) (hy : y ∈ outside S H) :
    p x + p y = x + y := by
  rw [← map_add,fan.pivot.fixes _ (fan.pivot.toHyper.cross hy hx)]

theorem Fan.only_window (fan : Fan S Q H e p) (cross : Crossing S H e h a b c) :
    a+b ∈ lin (window S H p a b) := by
  rw [← fan.add cross.on.1.1 cross.on.2.1.1]
  exact Submodule.add_mem _ (Submodule.subset_span (.inr (.inl rfl)))
    (Submodule.subset_span (.inr (.inr rfl)))

variable [Fintype M] [Fintype V]

theorem Fan.supports (fan : Fan S Q H e p) (cross : Crossing S H e h a b c)
    (d : Sketch (drop S e p) Q t h) :
    support (h (a+b)) = support (h (p a)) ∪ support (h (p b)) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rw [← fan.add cross.on.1.1 cross.on.2.1.1,map_add]
    exact Function.support_add _ _
  have lo : (support (h (a+b))).ncard = 4 := cross.four
  have l : (support (h (p a))).ncard ≤ 2 := (d.edges _ (fan.in_drop cross.on.1)).light
  have r : (support (h (p b))).ncard ≤ 2 := (d.edges _ (fan.in_drop cross.on.2.1)).light
  exact (Set.ncard_union_le _ _).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Terminal
