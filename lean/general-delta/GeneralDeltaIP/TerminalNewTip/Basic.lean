import GeneralDeltaIP.TerminalNewTip.Vertices

/-! # Restoring a single column at a terminal after rank induction -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open NewTip Relations
open scoped Classical

theorem tipDraw_of_project (project : TipProject) : TipDraw := by
  intro K _ _ _ M _ S Q t c m χ pub tr strong tip ih
  let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight c
  let D := S \ {c}
  let B := Q.map p
  have val (x) : p x = x + χ x • c := rfl
  obtain ⟨rank,connected,u,publicU,traces,acts⟩ := project S Q t c m χ pub tr strong tip
  have le : rk (whole D B) ≤ rk (whole S Q) - 1 := by
    change rk (whole D B) + 1 = _ at rank
    omega
  obtain ⟨V,inst,h,injH,publicH,simple⟩ := ih D B u le publicU traces connected
  have zero : p c = 0 := by rw [val,tip.2.2.1,one_smul,twice]
  have stay (x) (hx : x ∈ D) : p x = x := by
    rw [val,tip.2.2.2 x hx,zero_smul,add_zero]
  have image : whole S Q ≤ (whole D B).comap p := by
    apply sup_le
    · exact fun x hx ↦ Submodule.mem_sup_left (show p x ∈ B from ⟨x,hx,rfl⟩)
    apply Submodule.span_le.mpr
    intro x hx
    change p x ∈ whole D B
    by_cases eq : x = c
    · rw [eq,zero]
      exact Submodule.zero_mem _
    have hit : x ∈ D := ⟨hx,eq⟩
    rw [stay x hit]
    exact Submodule.mem_sup_right (Submodule.subset_span hit)
  let f := (collapse (move m)).comp (h.comp p) + χ.smulRight (edge (V := V) m)
  have read (x) : f x = collapse (move m) (h (p x)) + χ x • edge m := rfl
  refine ⟨V ⊕ Unit,inferInstance,f,?_,?_,?_⟩
  · intro x hx y hy eq
    rw [read,read] at eq
    have same := congrFun eq (.inl m)
    rw [recover,recover] at same
    rw [same] at eq
    have px : p x = p y := injH (image hx) (image hy)
      (rename_inj (NewTip.inj m) (add_right_cancel eq))
    rw [val,val,same] at px
    exact add_right_cancel px
  · intro x hx
    rw [read,publicH _ ⟨x,hx,rfl⟩,acts x hx,tip.2.1 x hx,restore]
  intro x hx
  by_cases eq : x = c
  · rw [eq,read,zero,map_zero,map_zero,zero_add,tip.2.2.1,one_smul]
    exact .inr ⟨_,_,rfl⟩
  have hit : x ∈ D := ⟨hx,eq⟩
  rw [read,stay x hit,tip.2.2.2 x hit,zero_smul,add_zero]
  exact (simple _ hit).rename _

end GroupOptimization.GeneralDeltaIP.Terminal
