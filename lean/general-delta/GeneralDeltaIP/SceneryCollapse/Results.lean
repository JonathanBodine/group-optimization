import GeneralDeltaChallenges.SceneryContract

/-! # Representatives for vertices with equal values under the contractions -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations
open scoped Classical

theorem collapseExists : CollapseExists := by
  intro E V G P
  let X := {x : Bits V // ∀ e ∈ P, x (G.a e) = x (G.b e)}
  let sig (v : V) : Bits X := fun x ↦ x.val v
  let key (v : V) : Set.range sig := ⟨sig v,v,rfl⟩
  have repr (s : Set.range sig) : ∃ v, sig v = s.val := s.property
  choose r hr using repr
  refine ⟨r ∘ key, ?_, ?_⟩
  · intro e he
    exact congrArg r (show key (G.a e) = key (G.b e) from
      Subtype.ext (funext fun x : X ↦ x.property e he))
  · intro x hx
    funext v
    exact congrFun (hr (key v)) ⟨x,hx⟩

theorem collapseFix : CollapseFix := by
  intro E V G P c h
  have preserve {I : Type} (f : V → I) (eq : ∀ e ∈ P, f (G.a e) = f (G.b e)) :
      f ∘ c = f := by
    funext v
    let test : Bits I := Pi.single (f v) 1
    have read := congrFun (h.preserve (test ∘ f) (fun e he ↦ congrArg test (eq e he))) v
    change test (f (c v)) = test (f v) at read
    by_contra ne
    change f (c v) ≠ f v at ne
    simp [test,Pi.single_eq_of_ne ne] at read
  refine ⟨preserve,?_,fun x ↦ congrFun (preserve c h.constant) x⟩
  intro x off
  let y : Bits V := Pi.single x 1
  have eq (e) (he : e ∈ P) : y (G.a e) = y (G.b e) := by
    have left : G.a e ≠ x := fun hx ↦ off (.inl ⟨e,he,hx⟩)
    have right : G.b e ≠ x := fun hx ↦ off (.inr ⟨e,he,hx⟩)
    simp [y,Pi.single_eq_of_ne left,Pi.single_eq_of_ne right]
  have read : y (c x) = y x := congrFun (h.preserve y eq) x
  by_contra ne
  simp [y,Pi.single_eq_of_ne ne] at read

end GroupOptimization.GeneralDeltaIP.Scenery
