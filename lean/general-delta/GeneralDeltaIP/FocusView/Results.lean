import GeneralDeltaChallenges.FocusView

/-! # Vanishing on a collection of center readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem View.zero (h : View U Z p q f) (hx : x ∈ U) (off : f x = 0) (c : C) :
    (fiber p c).indicator x ∈ U ⊓ LinearMap.ker f :=
  (h.remove x hx c).mp fun _ _ ↦ congrFun off _

theorem View.off (h : View U Z p q f) (hx : x ∈ U) (c : C)
    (off : Set.EqOn x 0 (fiber p c)) : Set.EqOn (f x) 0 (q c) := by
  apply (h.remove x hx c).mpr
  have eq : (fiber p c).indicator x = 0 := by
    funext i
    by_cases hi : i ∈ fiber p c
    · rw [Set.indicator_of_mem hi,off hi]
    exact Set.indicator_of_notMem hi _
  rw [eq]
  exact Submodule.zero_mem _

theorem wholeView : WholeView := by
  intro E M C _ _ _ U Z p q f h x hx A
  constructor
  · intro off
    let B := univ.filter fun c ↦ c ∈ A
    have parts (c : C) (hc : c ∈ B) :
        (fiber p c).indicator x ∈ U ⊓ LinearMap.ker f :=
      (h.remove x hx c).mp (fun i hi ↦ off ⟨c,(mem_filter.mp hc).2,hi⟩)
    have split : (p ⁻¹' A).indicator x = ∑ c ∈ B, (fiber p c).indicator x := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : p i ∈ A
      · rw [sum_eq_single_of_mem (p i) (by simp [B,hi])]
        · rw [Set.indicator_of_mem (show i ∈ p ⁻¹' A from hi),
            Set.indicator_of_mem (show i ∈ fiber p (p i) from rfl)]
        exact fun c _ ne ↦ Set.indicator_of_notMem (show i ∉ fiber p c from Ne.symm ne) x
      rw [Set.indicator_of_notMem (show i ∉ p ⁻¹' A from hi) x]
      refine (sum_eq_zero fun c hc ↦ Set.indicator_of_notMem ?_ x).symm
      exact fun eq ↦ hi ((show p i = c from eq).symm ▸ (mem_filter.mp hc).2)
    rw [split]
    exact Submodule.sum_mem _ parts
  intro small i hi
  obtain ⟨c,hc,hit⟩ := hi
  apply (h.remove x hx c).mpr _ hit
  have eq : (fiber p c).indicator x = (fiber p c).indicator ((p ⁻¹' A).indicator x) := by
    funext e
    by_cases he : p e = c <;> simp [fiber,he,hc]
  rw [eq]
  exact h.zero small.1 (LinearMap.mem_ker.mp small.2) c

end GroupOptimization.GeneralDeltaIP.Focus
