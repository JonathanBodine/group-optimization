import GeneralDeltaChallenges.StarCode
import GeneralDeltaIP.Binary.Projection

/-! # Realizing a twin class by a potential on the opposite endpoints -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Binary Subdivision
open scoped Classical

theorem groups : Groups := by
  intro E V _ a z v W e
  let S := StarRepair.star a z v
  let tip (i : S) := if a i = v then z i else a i
  have value (p : V → ZMod 2) (i : S) :
      diff (ZMod 2) a z p i = p (tip i) - p v := by
    change p (z i) - p (a i) = _
    unfold tip
    split
    next h => rw [h]
    next h =>
      rw [i.property.2.resolve_left h,← neg_sub,CharTwo.neg_eq]
  let flat (p : V → ZMod 2) := ∀ i ∉ S, p (a i) = p (z i)
  have off (p : V → ZMod 2) (h : flat p) :
      restrictCoords (ZMod 2) Sᶜ (diff (ZMod 2) a z p) = 0 := by
    funext i
    exact sub_eq_zero.mpr (h i i.property).symm
  let same (w : V) := ∀ p, flat p → p (tip e) = p w
  have equiv (i : S) : same (tip i) ↔ twin W e i := by
    constructor
    · intro h x hx
      obtain ⟨_,⟨p,rfl⟩,zero,rfl⟩ := mem_sectionSpace.mp hx
      have hp : flat p := by
        intro j hj
        exact (sub_eq_zero.mp (show p (z j) - p (a j) = 0 from congrFun zero ⟨j,hj⟩)).symm
      change diff (ZMod 2) a z p e = diff (ZMod 2) a z p i
      rw [value,value,h p hp]
    intro h p hp
    have eq := h _ (mem_sectionSpace.mpr ⟨diff (ZMod 2) a z p,⟨p,rfl⟩,off p hp,rfl⟩)
    change diff (ZMod 2) a z p e = diff (ZMod 2) a z p i at eq
    rwa [value,value,sub_left_inj] at eq
  have notBase : ¬ same v := by
    intro h
    have hv : flat (Pi.single v 1) := by
      intro i hi
      by_cases loop : a i = z i
      · rw [loop]
      have left : a i ≠ v := fun he ↦ hi ⟨loop,Or.inl he⟩
      have right : z i ≠ v := fun he ↦ hi ⟨loop,Or.inr he⟩
      simp [left,right]
    have ne : tip e ≠ v := by
      unfold tip
      split
      next he => exact fun hz ↦ e.property.1 (he.trans hz.symm)
      next he => exact he
    simpa [ne] using h _ hv
  let p (w : V) : ZMod 2 := if same w then 1 else 0
  have hp : flat p := by
    intro i hi
    have eq : same (a i) ↔ same (z i) :=
      ⟨fun h q hq ↦ (h q hq).trans (hq i hi),fun h q hq ↦ (h q hq).trans (hq i hi).symm⟩
    simp [p,eq]
  refine mem_sectionSpace.mpr ⟨diff (ZMod 2) a z p,⟨p,rfl⟩,off p hp,?_⟩
  funext i
  change diff (ZMod 2) a z p i = if twin W e i then 1 else 0
  rw [value]
  simp [p,notBase,equiv]

end GroupOptimization.GeneralDeltaIP.StarCode
