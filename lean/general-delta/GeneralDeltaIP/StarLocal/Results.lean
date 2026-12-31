import GeneralDeltaChallenges.StarLists
import GeneralDeltaIP.SignLiftUnit.Results
import GeneralDeltaIP.Binary.Projection

/-! # Lifting individual stars through their clean sections -/

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Binary Saturation Subdivision
open scoped Classical

private theorem star_diff {E V : Type} (a z : E → V) (v : V) (e : E) :
    diff (ZMod 2) a z (Pi.single v 1) e ≠ 0 ↔ e ∈ star a z v := by
  change (Pi.single v 1 : V → ZMod 2) (z e) - (Pi.single v 1 : V → ZMod 2) (a e) ≠ 0 ↔
    a e ≠ z e ∧ (a e = v ∨ z e = v)
  by_cases loop : a e = z e
  · simp [loop]
  by_cases left : a e = v
  · have right : z e ≠ v := fun h ↦ loop (left.trans h.symm)
    simp [left,right,Ne.symm right]
  by_cases right : z e = v <;> simp [left,right]

theorem stars : Stars := by
  intro E V _ a z L S pass
  have lift (v : V) : ∃ x ∈ L, ∀ e, if v ∉ S ∧ e ∈ star a z v then
      x e = 1 ∨ x e = -1 else x e = 0 := by
    by_cases hv : v ∈ S
    · exact ⟨0,L.zero_mem,fun e ↦ by simp [hv]⟩
    obtain ⟨cap,same⟩ := pass v hv
    let y := diff (ZMod 2) a z (Pi.single v 1)
    have mem : restrictCoords (ZMod 2) (star a z v) y ∈ modTwo (sectionSpace L (star a z v)) := by
      rw [same,mem_sectionSpace]
      refine ⟨y,⟨_,rfl⟩,?_,rfl⟩
      funext e
      exact not_not.mp (fun h ↦ e.property ((star_diff a z v e.val).mp h))
    obtain ⟨w,hw,unit⟩ := SignLift.unitLift _ cap.le _ mem
    obtain ⟨x,hx,off,onStar⟩ := mem_sectionSpace.mp hw
    refine ⟨x,hx,fun e ↦ ?_⟩
    by_cases he : e ∈ star a z v
    · have ne : restrictCoords (ZMod 2) (star a z v) y ⟨e,he⟩ ≠ 0 :=
        (star_diff a z v e).mpr he
      rw [ite_eq_left ⟨hv,he⟩]
      have hit := unit ⟨e,he⟩
      rw [ite_eq_right ne,← onStar] at hit
      exact hit
    rw [ite_eq_right (fun h ↦ he h.2)]
    exact congrFun off ⟨e,he⟩
  choose M mem values using lift
  refine ⟨M,values,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨v,rfl⟩
  exact mem v

end GroupOptimization.GeneralDeltaIP.StarRepair
