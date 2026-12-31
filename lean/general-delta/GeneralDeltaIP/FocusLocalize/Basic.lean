import GeneralDeltaChallenges.FocusChecks
import GeneralDeltaIP.FocusCombine.Results
import GeneralDeltaIP.TerminalLoad.Basic

/-! # Lifting each block of a pasted word independently -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Function Block
open scoped Classical

theorem localize : Localize := by
  intro E M C _ _ _ U Z p q f _
  let paste : (C → U) →ₗ[ZMod 2] Bits E := {
    toFun := fun y i ↦ (y (p i)).val i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  obtain ⟨lift,right⟩ :=
    paste.rangeRestrict.exists_rightInverse_of_surjective paste.range_rangeRestrict
  obtain ⟨extn,agrees⟩ := lift.exists_extend
  let r : Bits E →ₗ[ZMod 2] (C → Bits M) := {
    toFun := fun x c ↦ f (extn x c).val
    map_add' := by intro x y; funext c; simp
    map_smul' := by intro a x; funext c; simp }
  refine ⟨LinearMap.range paste,r,fun x hx ↦ ⟨fun _ ↦ ⟨x,hx⟩,rfl⟩,?_,?_⟩
  · rintro S _ ⟨y,rfl⟩
    refine ⟨S.indicator y,?_⟩
    funext i
    change (S.indicator y (p i)).val i = _
    by_cases hi : p i ∈ S
    · rw [Set.indicator_of_mem hi,Set.indicator_of_mem (show i ∈ p ⁻¹' S from hi)]
      rfl
    rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem (show i ∉ p ⁻¹' S from hi)]
    rfl
  intro x hx c
  have back : paste (extn x) = x := by
    have eq : extn x = lift ⟨x,hx⟩ := DFunLike.congr_fun agrees ⟨x,hx⟩
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun right ⟨x,hx⟩)
  refine ⟨_,(extn x c).property,?_,rfl⟩
  intro i hi
  have same : (extn x (p i)).val i = x i := congrFun back i
  rwa [show p i = c from hi] at same

namespace Local

variable {E M C : Type} {U A : Space E} {Z : Space M} {p : E → C} {q : C → Set M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {r : Bits E →ₗ[ZMod 2] (C → Bits M)}

def Lifts (A U : Space E) (p : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
    (r : Bits E →ₗ[ZMod 2] (C → Bits M)) :=
  ∀ x ∈ A, ∀ c, ∃ y ∈ U, Set.EqOn y x (fiber p c) ∧ r x c = f y

theorem recover [Fintype C] (view : View U Z p q f) (lift : Lifts A U p f r)
    {x : Bits E} (hx : x ∈ A) {z : Bits M} (hz : z ∈ Z)
    (agree : ∀ c, Set.EqOn (r x c) z (q c)) : x ∈ U := by
  obtain ⟨w,hw,rfl⟩ := view.lift hz
  have each (c : C) : (fiber p c).indicator (x-w) ∈ U := by
    obtain ⟨y,hy,eq,read⟩ := lift x hx c
    have same : (fiber p c).indicator (x-w) = (fiber p c).indicator (y-w) :=
      Set.indicator_congr fun i hi ↦ by rw [Pi.sub_apply,Pi.sub_apply,eq hi]
    rw [same]
    apply ((view.remove (y-w) (U.sub_mem hy hw) c).mp ?_).1
    rw [map_sub,← read]
    exact fun i hi ↦ sub_eq_zero.mpr (agree c hi)
  have diff : x-w ∈ U := by
    rw [← Terminal.sum_pieces p (x-w)]
    exact U.sum_mem fun c _ ↦ each c
  simpa using U.add_mem diff hw

end Local

end GroupOptimization.GeneralDeltaIP.Focus
