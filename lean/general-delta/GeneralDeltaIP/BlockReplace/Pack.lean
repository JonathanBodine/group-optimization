import GeneralDeltaIP.BlockReplace.Support

/-! # Products of spaces on the fibers of a partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block.Replacement

open Binary Module Finset
open scoped Classical

variable {ι C : Type} (p : ι → C) (T : Finset C) (M : ∀ c, Space (fiber p c))

def pack : Space ι := T.sup fun c ↦ pad (fiber p c) (M c)

theorem pack_on : On (pack p T M) (region p T) := by
  have le : pack p T M ≤ LinearMap.ker (restrictCoords (ZMod 2) (region p T)ᶜ) := by
    apply Finset.sup_le
    intro c hc x hx
    refine LinearMap.mem_ker.mpr (funext fun i ↦ (mem_pad.mp hx).2 _ fun hi ↦ ?_)
    exact i.property (show p i.val ∈ T from (show p i.val = c from hi).symm ▸ hc)
  exact fun _ hx i hi ↦ congrFun (LinearMap.mem_ker.mp (le hx)) ⟨i,hi⟩

theorem pack_read {x : ι → ZMod 2} (hx : x ∈ pack p T M) (c : C) :
    restrictCoords (ZMod 2) (fiber p c) x ∈ M c := by
  have le : pack p T M ≤ (M c).comap (restrictCoords (ZMod 2) (fiber p c)) := by
    apply Finset.sup_le
    intro d _ y hy
    rw [Submodule.mem_comap]
    by_cases he : d = c
    · subst d
      exact (mem_pad.mp hy).1
    have zero : restrictCoords (ZMod 2) (fiber p c) y = 0 := by
      funext i
      exact (mem_pad.mp hy).2 _ (fun hi ↦ he ((show p i.val = d from hi).symm.trans i.property))
    rw [zero]
    exact (M c).zero_mem
  exact le hx

theorem pack_indicator {x : ι → ZMod 2}
    (h : ∀ c ∈ T, restrictCoords (ZMod 2) (fiber p c) x ∈ M c) :
    (region p T).indicator x ∈ pack p T M := by
  have eq : (region p T).indicator x = ∑ c ∈ T, (fiber p c).indicator x := by
    funext i
    simp only [Finset.sum_apply]
    by_cases hi : p i ∈ T
    · rw [sum_eq_single_of_mem (p i) hi (fun c _ ne ↦
        Set.indicator_of_notMem (show i ∉ fiber p c from Ne.symm ne) x)]
      exact (Set.indicator_of_mem (show i ∈ region p T from hi) x).trans
        (Set.indicator_of_mem (show i ∈ fiber p (p i) from rfl) x).symm
    rw [sum_eq_zero (fun c hc ↦ Set.indicator_of_notMem
      (show i ∉ fiber p c from fun he ↦ hi ((show p i = c from he).symm ▸ hc)) x)]
    exact Set.indicator_of_notMem (show i ∉ region p T from hi) x
  rw [eq]
  refine (pack p T M).sum_mem fun c hc ↦ ?_
  have le : pad (fiber p c) (M c) ≤ pack p T M :=
    Finset.le_sup (f := fun i ↦ pad (fiber p i) (M i)) hc
  apply le
  refine mem_pad.mpr ⟨?_,fun _ hn ↦ Set.indicator_of_notMem hn x⟩
  have same : restrictCoords (ZMod 2) (fiber p c) ((fiber p c).indicator x) =
      restrictCoords (ZMod 2) (fiber p c) x := funext fun i ↦ Set.indicator_of_mem i.property x
  rw [same]
  exact h c hc

theorem pack_sections_le (B : Space ι) :
    pack p T (fun c ↦ sectionSpace B (fiber p c)) ≤ B :=
  Finset.sup_le fun c _ ↦ on_section B (fiber p c)

private theorem dis_insert {c} (hc : c ∉ T) : Disjoint (fiber p c) (region p T) := by
  exact Set.disjoint_left.mpr fun i hi ht ↦ hc ((show p i = c from hi) ▸ (show p i ∈ T from ht))

variable [Fintype ι]

theorem pack_rank : finrank (ZMod 2) (pack p T M) = ∑ c ∈ T, finrank (ZMod 2) (M c) := by
  induction T using Finset.induction_on with
  | empty => rw [pack,Finset.sup_empty,finrank_bot,sum_empty]
  | @insert c T hc ih =>
    rw [pack,Finset.sup_insert,sum_insert hc]
    change finrank (ZMod 2) ↥(pad (fiber p c) (M c) ⊔ pack p T M) = _
    rw [(pad_on _ _).rank (pack_on p T M) (dis_insert p T hc),pad_rank,ih]

theorem pack_regular (reg : ∀ c ∈ T, Regular (M c)) : Regular (pack p T M) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [pack,Finset.sup_empty]
    exact regular_bot
  | @insert c T hc ih =>
    rw [pack,Finset.sup_insert]
    exact (pad_on _ _).regular (pack_on p T M) (dis_insert p T hc)
      ((reg c (mem_insert_self _ _)).cutSum regular_bot)
      (ih fun d hd ↦ reg d (mem_insert_of_mem hd))

end GroupOptimization.GeneralDeltaIP.Block.Replacement
