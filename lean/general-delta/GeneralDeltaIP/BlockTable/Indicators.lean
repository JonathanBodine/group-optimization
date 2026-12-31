import GeneralDeltaChallenges.BlockTable
import GeneralDeltaIP.BlockChoose.Results

/-! # Removing all the bits that vanish on local words -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}

theorem Bit.indicator {g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)}
    (h : Bit U D g) {x : ι → ZMod 2} (hx : x ∈ U) (hz : g x = 0) :
    D.indicator x ∈ U := by
  obtain ⟨y,hy,ho,he⟩ := mem_sectionSpace.mp ((h x hx).mp hz)
  have : D.indicator x = y := by
    funext i
    by_cases hi : i ∈ D
    · rw [Set.indicator_of_mem hi]
      exact (congrFun he ⟨i,hi⟩).symm
    rw [Set.indicator_of_notMem hi]
    exact (congrFun ho ⟨i,hi⟩).symm
  exact this.symm ▸ hy

theorem Bit.of_local_zero {g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)}
    (h : Bit U D g) {x : ι → ZMod 2} (hx : x ∈ U) (hz : ∀ i ∈ D, x i = 0) :
    g x = 0 :=
  (h x hx).mpr (by rw [show restrictCoords (ZMod 2) D x = 0 from
    funext fun i ↦ hz i i.property]; exact Submodule.zero_mem _)

namespace Table

theorem on_union {x : ι → ZMod 2}
    (h : ∀ c : ↥T, (fiber p c.val).indicator x ∈ U) :
    (region p T).indicator x ∈ U := by
  have he : (region p T).indicator x = ∑ c : ↥T, (fiber p c.val).indicator x := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : p i ∈ T
    · rw [Set.indicator_of_mem (show i ∈ region p T from hi),sum_eq_single ⟨p i,hi⟩]
      · exact (Set.indicator_of_mem (show i ∈ fiber p (p i) from rfl) x).symm
      · exact fun c _ hn ↦ Set.indicator_of_notMem (fun he ↦ hn (Subtype.ext (Eq.symm he))) x
      exact fun hn ↦ (hn (mem_univ _)).elim
    rw [Set.indicator_of_notMem (show i ∉ region p T from hi)]
    refine (sum_eq_zero fun c _ ↦ Set.indicator_of_notMem ?_ x).symm
    exact fun he ↦ hi ((show p i = c.val from he).symm ▸ c.property)
  rw [he]
  exact U.sum_mem fun c _ ↦ h c

theorem external_zero
    (hi : I ⊆ (region p T)ᶜ) (hp : Private U (region p T)ᶜ I)
    (h : ∀ c : ↥T, Bit U (fiber p c.val) (f c)) {x : ι → ZMod 2}
    (hx : x ∈ center U I) (hz : readBits f x = 0) :
    restrictCoords (ZMod 2) (outside p T I) x = 0 := by
  have hy : (region p T).indicator x ∈ U :=
    on_union fun c ↦ (h c).indicator hx.1 (congrFun hz c)
  have he : x - (region p T).indicator x = 0 := by
    refine (hp 0).unique ⟨U.sub_mem hx.1 hy,?_,?_⟩
      ⟨U.zero_mem,by simp,fun _ _ ↦ rfl⟩
    · intro i hn hi'
      exact hn (sub_eq_zero.mpr (Set.indicator_of_mem hi' x).symm)
    intro i his
    have hxi : x i = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,his.2⟩
    simp [Set.indicator_of_notMem (hi his.2),hxi]
  exact funext fun i ↦ (congrFun (sub_eq_zero.mp he) i).trans
    (Set.indicator_of_notMem i.property.1 x)

theorem restore
    (h : ∀ c : ↥T, Bit U (fiber p c.val) (f c))
    (hi : I ⊆ (region p T)ᶜ) (c : ↥T)
    {x z : ι → ZMod 2} (hx : x ∈ U) (hz : z ∈ center U I)
    (hb : ∀ d : ↥T, f d z = if d = c then f d x else 0) :
    ∃ y ∈ center U I, ∀ i ∈ region p T, y i = if p i = c.val then x i else 0 := by
  let t := (fiber p c.val).indicator x
  have hsub : (region p T).indicator (z - t) ∈ U := by
    apply on_union
    intro d
    by_cases he : d = c
    · subst d
      have h' := (h c).indicator (U.sub_mem hz.1 hx)
        (by rw [map_sub,hb,ite_eq_left rfl,sub_self])
      have eq : (fiber p c.val).indicator (z - t) =
          (fiber p c.val).indicator (z - x) :=
        Set.indicator_congr fun i hi ↦ by simp [t,hi]
      rwa [eq]
    have h' := (h d).indicator hz.1 (by rw [hb,ite_eq_right he])
    have eq : (fiber p d.val).indicator (z - t) = (fiber p d.val).indicator z := by
      apply Set.indicator_congr
      intro i hi
      have hn : i ∉ fiber p c.val := fun h' ↦ he (Subtype.ext ((Eq.symm hi).trans h'))
      simp [t,hn]
    rwa [eq]
  refine ⟨z - (region p T).indicator (z - t),⟨U.sub_mem hz.1 hsub,?_⟩,?_⟩
  · refine LinearMap.mem_ker.mpr (funext fun i ↦ ?_)
    have he : z i = 0 := congrFun (LinearMap.mem_ker.mp hz.2) i
    simp [Set.indicator_of_notMem (hi i.property),he]
  intro i hmem
  rw [Pi.sub_apply,Set.indicator_of_mem hmem,Pi.sub_apply,sub_sub_cancel]
  simp [t,Set.indicator,fiber]

end Table

end GroupOptimization.GeneralDeltaIP.Block
