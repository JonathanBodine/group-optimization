import GeneralDeltaChallenges.Pair

/-! # Restricting a pair map to supported words

The domain keeps the original label type. Thus a smaller support inside
a restricted domain can be tested directly in the original space.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

open Function Binary

variable {ι V : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {S : Set ι}

/-- Keep words supported on a shore without dropping any coordinates. -/
def onSet (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  U ⊓ LinearMap.ker (restrictCoords (ZMod 2) Sᶜ)

theorem mem_onSet {x : ι → ZMod 2} :
    x ∈ onSet U S ↔ x ∈ U ∧ support x ⊆ S := by
  rw [onSet, Submodule.mem_inf, LinearMap.mem_ker]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    by_contra hn
    exact hi (congrFun h ⟨i, hn⟩)
  · intro h
    funext i
    exact by_contra fun hn ↦ i.property (h hn)

theorem supported_onSet (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :
    Supported (onSet U S) S :=
  fun _ hx ↦ (mem_onSet.mp hx).2

theorem elementary_of_onSet {x : ι → ZMod 2} (hx : Elementary (onSet U S) x) :
    Elementary U x := by
  obtain ⟨hm, hn, hmin⟩ := hx
  obtain ⟨hu, hs⟩ := mem_onSet.mp hm
  exact ⟨hu, hn, fun y hy hy0 hsub ↦
    hmin y (mem_onSet.mpr ⟨hy, hsub.trans hs⟩) hy0 hsub⟩

variable [Fintype V] {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

theorem Mapping.onSet (hm : Mapping U f) (S : Set ι) : Mapping (Pair.onSet U S) f :=
  ⟨fun x hx ↦ hm.1 x (mem_onSet.mp hx).1, fun x hx ↦ hm.2 x (elementary_of_onSet hx)⟩

omit [Fintype V] in
private theorem binary_sum_zero (x y : V → ZMod 2) : x + y = 0 ↔ x = y := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, h]

/-- A pair map gives a join whenever the cut indicator preserves its
domain. The complementary word is obtained by subtraction in the domain. -/
theorem Mapping.join (hm : Mapping U f) (S : Set ι)
    (h : ∀ x ∈ U, S.indicator x ∈ U) : Join (U ⊓ LinearMap.ker f) S := by
  refine ⟨V, inferInstance, Pair.onSet U S, Pair.onSet U Sᶜ, f, f,
    supported_onSet _ _, supported_onSet _ _, hm.onSet _, hm.onSet _, ?_⟩
  intro z
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hz, hz0⟩
    let x := S.indicator z
    have hx : x ∈ U := h z hz
    have he : z = x + (z - x) := (add_sub_cancel x z).symm
    refine ⟨x, mem_onSet.mpr ⟨hx, ?_⟩, z - x, mem_onSet.mpr ⟨U.sub_mem hz hx, ?_⟩,
      he, (binary_sum_zero _ _).mp ?_⟩
    · intro i hi
      by_contra hn
      exact hi (Set.indicator_of_notMem hn _)
    · intro i hi hiS
      exact hi (sub_eq_zero.mpr (Set.indicator_of_mem hiS z).symm)
    · rw [← map_add, ← he, hz0]
  · rintro ⟨x, hx, y, hy, rfl, he⟩
    exact ⟨U.add_mem (mem_onSet.mp hx).1 (mem_onSet.mp hy).1,
      (map_add f x y).trans ((binary_sum_zero _ _).mpr he)⟩

end GroupOptimization.GeneralDeltaIP.Pair
