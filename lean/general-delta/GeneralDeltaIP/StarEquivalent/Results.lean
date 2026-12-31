import GeneralDeltaChallenges.StarTrial
import GeneralDeltaIP.Binary.Projection

/-! # The original label tests select the same sign as the local section -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Binary

theorem sameSign : SameSign := by
  intro N r H Y S U W e
  have check (f : U) (b : Bool) : test H (Y \ S) e.val.val f.val.val b ↔
      ∀ y ∈ W, y e = if b then -y f else y f := by
    constructor
    · intro h y hy
      obtain ⟨z,hz,off,rfl⟩ := mem_sectionSpace.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
      exact h x ⟨hx,fun i hi ↦ congrFun off ⟨⟨i,hi.1⟩,hi.2⟩⟩
    intro h x hx
    have off : restrictCoords ℚ Uᶜ (restrictCoords ℚ Y x) = 0 :=
      funext fun i ↦ hx.2 i.val.val ⟨i.val.property,i.property⟩
    exact h _ (mem_sectionSpace.mpr ⟨_,mem_project.mpr ⟨x,hx.1,rfl⟩,off,rfl⟩)
  have plus (f : U) : test H (Y \ S) e.val.val f.val.val false ↔ agree W e f :=
    check f false
  have link (f : U) : partner H Y S e.val.val f.val.val ↔ related W e f := by
    have minus : test H (Y \ S) e.val.val f.val.val true ↔ opposite W e f := check f true
    rw [partner,plus,minus]
    exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨f.val.property,f.property,h⟩⟩
  have eq : positive H Y S e.val.val ↔ ∃ f, first W e f ∧ agree W e f := by
    constructor
    · rintro ⟨i,hi,least,good⟩
      let f : U := ⟨⟨i,hi.1⟩,hi.2.1⟩
      exact ⟨f,⟨(link f).mp hi,fun j hj ↦ least _ ((link j).mpr hj)⟩,(plus f).mp good⟩
    rintro ⟨f,⟨hf,least⟩,good⟩
    refine ⟨f.val.val,(link f).mpr hf,?_,(plus f).mpr good⟩
    intro i hi
    let j : U := ⟨⟨i,hi.1⟩,hi.2.1⟩
    exact least j ((link j).mp hi)
  rw [trial,ite_eq_left (show e.val.val ∈ S from e.property),sign]
  split_ifs with h g g
  · rfl
  · exact (g (eq.mp h)).elim
  · exact (h (eq.mpr g)).elim
  rfl

end GroupOptimization.GeneralDeltaIP.StarCode
