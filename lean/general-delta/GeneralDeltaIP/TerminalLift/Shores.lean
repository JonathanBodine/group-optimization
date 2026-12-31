import GeneralDeltaChallenges.TerminalLift
import GeneralDeltaIP.TerminalPivot.Results

/-! # Lifting the two shores of a projected cut

Take the full preimage of the first shore among the undeleted
columns. The second shore gets the pivot itself, which contributes
nothing to the projected span.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Lifting

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S X Y U V : Set K} {Q H W : Submodule (ZMod 2) K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem shores (pv : Pivot S Q H e p) (fail : Fails (drop S e p) Q U V) :
    ∃ X Y, X ⊆ S ∧ Y = S \ X ∧ e ∈ Y ∧
      (lin X).map p = lin U ∧ (whole Y Q).map p = whole V Q := by
  let X := (S \ {e}) ∩ p ⁻¹' U
  let Y := S \ X
  have xs : X ⊆ S := fun _ h ↦ h.1.1
  have ey : e ∈ Y := ⟨pv.mem.1,fun h ↦ h.1.2 rfl⟩
  have image : p '' X = U := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    intro y hy
    obtain ⟨x,hx,rfl⟩ := fail.sub hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have right : lin (p '' Y) = lin V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      by_cases eq : x = e
      · rw [eq,pv.zero]
        exact Submodule.zero_mem _
      have rem : x ∈ S \ {e} := ⟨hx.1,eq⟩
      apply Submodule.subset_span
      rw [fail.rest]
      exact ⟨⟨x,rem,rfl⟩,fun hu ↦ hx.2 ⟨rem,hu⟩⟩
    apply Submodule.span_mono
    rw [fail.rest]
    rintro _ ⟨⟨x,hx,rfl⟩,out⟩
    exact ⟨x,⟨hx.1,fun hit ↦ out hit.2⟩,rfl⟩
  refine ⟨X,Y,xs,rfl,ey,?_,?_⟩
  · rw [lin,Submodule.map_span,image]
  rw [whole,Submodule.map_sup,pv.fixed,lin,Submodule.map_span]
  exact congrArg (Q ⊔ ·) right

theorem outside_image (pv : Pivot S Q H e p) (sub : W ≤ whole S Q)
    (mem : e ∈ W) : p '' outside S W = outside (drop S e p) (W.map p) := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,out⟩,rfl⟩
    have ne : x ≠ e := fun eq ↦ out (eq.symm ▸ mem)
    refine ⟨⟨x,⟨hx,ne⟩,rfl⟩,?_⟩
    exact mt (pv.saturate sub mem (Near.member hx)).mp out
  rintro ⟨⟨x,hx,rfl⟩,out⟩
  exact ⟨x,⟨hx.1,fun h ↦ out ⟨x,h,rfl⟩⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Terminal.Lifting
