import GeneralDeltaIP.TerminalGlue.Vertices

/-! # Combining two drawings at the common terminal subspace

The left drawing has no vector supported exclusively on its public vertices
except for the boundary words. Thus its intersection with the right drawing
after renaming is exactly the common image of the boundary.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Gluing

theorem glue_of_align (align : Align) (amalgamate : Amalgamate) : Glue := by
  rintro K _ _ _ M N _ _ S X Y Q B t v cut pub ⟨W,inst,l,injL,actsL,edgesL⟩ V _ h sk cond
  have draw : Sketch X B v l := ⟨injL,actsL,edgesL⟩
  have sub : B ≤ whole Y Q := cut.meet.le.trans inf_le_right
  have left_eq : whole X B = lin X := sup_eq_right.mpr (cut.meet.le.trans inf_le_left)
  obtain ⟨f,inj,agree⟩ := align B v h pub (sk.inj.mono sub) cond
  let L := (collapse (left f)).comp l
  let R := (collapse (right (W := W))).comp h
  have il : Set.InjOn L (whole X B : Set K) :=
    fun _ hx _ hy eq ↦ injL hx hy (rename_inj (left_inj inj) eq)
  have ir : Set.InjOn R (whole Y Q : Set K) :=
    fun _ hx _ hy eq ↦ sk.inj hx hy (rename_inj right_inj eq)
  have common (x) (hx : x ∈ whole X B) (hy : x ∈ whole Y Q) : L x = R x := by
    rw [left_eq] at hx
    have hb : x ∈ B := cut.meet.ge ⟨hx,hy⟩
    rw [show L x = collapse (left f) (l x) from rfl,actsL x hb,left_terminal,agree _ hb]
    rfl
  have overlap (x) (hx : x ∈ whole X B) (y) (_ : y ∈ whole Y Q) (eq : L x = R y) :
      x ∈ whole Y Q :=
    sub ((draw.roots_iff pub hx).mp (shared inj (y := h y) eq))
  obtain ⟨g,ig,onL,onR⟩ := amalgamate _ _ _ _ il ir common overlap
  have cover (x) (hx : x ∈ S) : x ∈ X ∨ x ∈ Y := by
    by_cases hit : x ∈ X
    · exact .inl hit
    exact .inr (cut.rest.symm ▸ (show x ∈ S \ X from ⟨hx,hit⟩))
  have total : whole S Q ≤ whole X B ⊔ whole Y Q := by
    refine sup_le (le_sup_left.trans le_sup_right) (Submodule.span_le.mpr ?_)
    intro x hx
    rcases cover x hx with hit|hit
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span hit))
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span hit))
  refine ⟨V ⊕ W,inferInstance,g,ig.mono total,?_,?_⟩
  · intro x hx
    rw [onR x (Submodule.mem_sup_left hx)]
    exact (congrArg (collapse right) (sk.acts _ hx)).trans (right_terminal _)
  intro x hx
  rcases cover x hx with hit|hit
  · rw [onL x (Submodule.mem_sup_right (Submodule.subset_span hit))]
    exact (edgesL x hit).rename (left f)
  rw [onR x (Submodule.mem_sup_right (Submodule.subset_span hit))]
  exact (sk.edges x hit).rename right

end GroupOptimization.GeneralDeltaIP.Terminal
