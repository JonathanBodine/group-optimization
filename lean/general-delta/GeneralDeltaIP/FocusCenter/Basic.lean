import GeneralDeltaChallenges.FocusView
import GeneralDeltaIP.WingCost.Basic

/-! # Projecting away the private coordinates of a partition -/

namespace GroupOptimization.GeneralDeltaIP.Focus.Clearing

open Binary Relations Block Function
open scoped Classical

variable {E C : Type} {U : Space E} {p : E → C} {D S : Set E}

theorem localMap (priv : Private U S D) :
    ∃ f : Bits E →ₗ[ZMod 2] Bits E, ∀ x, f x ∈ U ∧ support (f x) ⊆ S ∧
      ∀ i ∈ S ∩ D, f x i = x i := by
  choose f spec using fun x ↦ (priv x).exists
  have outside (x : Bits E) (i) (hi : i ∉ S) : f x i = 0 :=
    by_contra fun nz ↦ hi ((spec x).2.1 nz)
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },spec⟩
  · intro x y
    refine (priv _).unique (spec _) ⟨U.add_mem (spec x).1 (spec y).1,?_,?_⟩
    · intro i nz
      by_contra out
      exact nz (by simp [outside _ i out])
    intro i hi
    rw [Pi.add_apply,(spec x).2.2 i hi,(spec y).2.2 i hi,Pi.add_apply]
  intro a x
  rw [RingHom.id_apply]
  refine (priv _).unique (spec _) ⟨U.smul_mem a (spec x).1,?_,?_⟩
  · intro i nz
    by_contra out
    exact nz (by simp [outside _ i out])
  intro i hi
  rw [Pi.smul_apply,(spec x).2.2 i hi,Pi.smul_apply]

theorem projection [Fintype C] (hp : Pivots U p D) :
    ∃ g : Bits E →ₗ[ZMod 2] Bits E,
      (∀ x ∈ U, g x ∈ center U D) ∧
      (∀ x ∈ center U D, g x = x) ∧
      (∀ x c, Set.EqOn (g x) 0 (fiber p c) ↔ (fiber p c).indicator x ∈ U) ∧
      (∀ c, ∀ z ∈ U, support z ⊆ fiber p c → g z = 0) := by
  choose f spec using fun c ↦ localMap (hp c)
  let g := LinearMap.id - ∑ c, f c
  have value (x : Bits E) (i : E) (c : C) (hi : i ∈ fiber p c) :
      g x i = x i - f c x i := by
    simp only [g,LinearMap.sub_apply,LinearMap.id_apply,Pi.sub_apply,LinearMap.sum_apply,
      Finset.sum_apply]
    rw [Fintype.sum_eq_single c]
    exact fun d ne ↦ by_contra fun nz ↦ ne
      ((show p i = d from (spec d x).2.1 nz).symm.trans hi)
  have block (x : Bits E) (c : C) :
      Set.EqOn (g x) 0 (fiber p c) ↔ (fiber p c).indicator x ∈ U := by
    constructor
    · intro hz
      have eq : (fiber p c).indicator x = f c x := by
        funext i
        by_cases hi : i ∈ fiber p c
        · rw [Set.indicator_of_mem hi]
          exact sub_eq_zero.mp ((value x i c hi).symm.trans (hz hi))
        rw [Set.indicator_of_notMem hi]
        exact Eq.symm (by_contra fun nz ↦ hi ((spec c x).2.1 nz))
      rw [eq]
      exact (spec c x).1
    intro mem
    have eq := (hp c x).unique (spec c x) ⟨mem,Set.support_indicator_subset,
      fun _ hi ↦ Set.indicator_of_mem hi.1 x⟩
    intro i hi
    rw [value x i c hi,eq,Set.indicator_of_mem hi,sub_self]
    rfl
  refine ⟨g,?_,?_,block,?_⟩
  · intro x hx
    refine Wing.mem_center_iff.mpr ⟨U.sub_mem hx ?_,?_⟩
    · rw [LinearMap.sum_apply]
      exact U.sum_mem fun c _ ↦ (spec c x).1
    intro i hi
    rw [value x i (p i) rfl,(spec (p i) x).2.2 i ⟨rfl,hi⟩,sub_self]
  · intro x hx
    have zero (c) : f c x = 0 :=
      (hp c x).unique (spec c x) ⟨U.zero_mem,by simp,
        fun i hi ↦ ((Wing.mem_center_iff.mp hx).2 i hi.2).symm⟩
    simp [g,LinearMap.sum_apply,zero]
  intro c z hz sub
  funext i
  apply (block z (p i)).mpr _ (show i ∈ fiber p (p i) from rfl)
  by_cases eq : p i = c
  · have same : (fiber p (p i)).indicator z = z := by
      funext j
      by_cases hj : j ∈ fiber p (p i)
      · exact Set.indicator_of_mem hj z
      rw [Set.indicator_of_notMem hj]
      exact Eq.symm (by_contra fun nz ↦ hj (eq.symm ▸ sub nz))
    rwa [same]
  have zero : (fiber p (p i)).indicator z = 0 := by
    funext j
    by_cases hj : j ∈ fiber p (p i)
    · rw [Set.indicator_of_mem hj]
      exact by_contra fun nz ↦ eq ((show p j = p i from hj).symm.trans (sub nz))
    exact Set.indicator_of_notMem hj z
  rw [zero]
  exact U.zero_mem

end GroupOptimization.GeneralDeltaIP.Focus.Clearing
