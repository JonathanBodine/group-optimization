import GeneralDeltaIP.TerminalWeak.Basic

/-! # Preservation of weak connectivity under triangle replacement -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

namespace TriangleWeak

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S U V X Y : Set K} {Q H : Submodule (ZMod 2) K}

/-- Both bounds on the restored ranks must be tight. Weakness then
determines the ranks on the old side of the cut. -/
theorem restore (tr : Triple S Q H) (weak : Weak S Q)
    (fail : Fails (replaceThree S H) Q U V) (sub : X ⊆ S) (rest : Y = S \ X)
    (cost : rk (lin X) + rk (whole Y Q) ≤ rk (lin U) + rk (whole V Q) + 1)
    (small : rk (whole Y Q) ≤ rk H) :
    rk (whole Y Q) = rk H ∧ ProperTriple S Q X Y ∧ rk (boundary U V Q) = 2 := by
  have old := Deletion.cut Q sub rest
  have new := Deletion.cut Q fail.sub fail.rest
  rw [total tr] at new
  have low := fail.low
  have hyper := tr.hyper
  have proper : whole Y Q ≠ whole S Q := fun eq ↦
    (show rk (whole Y Q) < rk (whole S Q) by omega).ne (congrArg rk eq)
  have h := weak X Y ⟨sub, rest, proper, by omega⟩
  have order := h.1
  have dim := h.2.1
  exact ⟨by omega, h, by omega⟩

theorem impossible (tr : Triple S Q H) (weak : Weak S Q)
    (fail : Fails (replaceThree S H) Q U V) (left : rim S H ≤ lin U) : False := by
  let X := S \ V
  let Y := S \ X
  have lx : lin X ≤ lin (outside S H) ⊔ lin U := by
    apply Submodule.span_le.mpr
    intro x hx
    by_cases hh : x ∈ H
    · have hu : x ∈ U := by
        by_contra h
        apply hx.2
        rw [fail.rest]
        exact ⟨.inl ⟨hx.1, hh⟩, h⟩
      exact Submodule.mem_sup_right (Submodule.subset_span hu)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨hx.1, hh⟩)
  have sy : Y ⊆ V := fun _ h ↦ by_contra fun hv ↦ h.2 ⟨h.1,hv⟩
  have ry : whole Y Q ≤ whole V Q := sup_le_sup le_rfl (Submodule.span_mono sy)
  have a := (mono lx).trans (extra tr left)
  have b := mono ry
  have c := (gap tr fail).2
  have res := restore tr weak fail (show X ⊆ S from Set.sdiff_subset)
    (show Y = S \ X from rfl) (by omega) (by omega)
  exact (b.trans_lt c).ne res.1

theorem terminal_side (tr : Triple S Q H) (weak : Weak S Q)
    (fail : Fails (replaceThree S H) Q U V) (right : rim S H ≤ whole V Q) :
    ProperTriple (replaceThree S H) Q U V := by
  let X := (S ∩ (H : Set K)) \ (whole V Q : Set K)
  let Y := S \ X
  have sub : X ⊆ S := fun _ hx ↦ hx.1.1
  have xu : X ⊆ U := by
    intro x hx
    by_contra hu
    have hv : x ∈ V := by rw [fail.rest]; exact ⟨.inl hx.1, hu⟩
    exact hx.2 (Submodule.mem_sup_right (Submodule.subset_span hv))
  have ry : whole Y Q ≤ lin (outside S H) ⊔ whole V Q := by
    refine sup_le (le_sup_left.trans le_sup_right) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases hh : x ∈ H
    · exact Submodule.mem_sup_right (by_contra fun hv ↦ hx.2 ⟨⟨hx.1,hh⟩,hv⟩)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨hx.1,hh⟩)
  have a := mono (show lin X ≤ lin U from Submodule.span_mono xu)
  have b := (mono ry).trans (extra tr right)
  obtain ⟨incl, dim⟩ := gap tr fail
  obtain ⟨_, old, order⟩ := restore tr weak fail sub (show Y = S \ X from rfl)
    (by omega) (by omega)
  have outside_old : outside S (whole Y Q) = X := by
    ext x
    constructor
    · rintro ⟨hs, h⟩
      by_contra hx
      have hy : x ∈ Y := ⟨hs,hx⟩
      exact h (Submodule.mem_sup_right (Submodule.subset_span hy))
    exact fun hx ↦ ⟨sub hx, fun h ↦ hx.2 (restrict right incl hx.1.2 (ry h))⟩
  have outside_new : outside (replaceThree S H) (whole V Q) = X := by
    ext x
    constructor
    · rintro ⟨h, hv⟩
      exact ⟨h.resolve_right (fun hr ↦ hv (right hr)), hv⟩
    exact fun hx ↦ ⟨.inl hx.1, hx.2⟩
  have old_dim := old.2.1
  have new := Deletion.cut Q fail.sub fail.rest
  rw [total tr] at new
  refine ⟨order, by omega, ?_⟩
  rw [outside_new, ← outside_old]
  exact old.2.2

end TriangleWeak

theorem triangleWeak : TriangleWeak := by
  intro K _ _ _ S Q H tr weak U V fail
  rcases TriangleWeak.side fail with left | right
  · exact (TriangleWeak.impossible tr weak fail left).elim
  exact TriangleWeak.terminal_side tr weak fail right

end GroupOptimization.GeneralDeltaIP.Terminal
