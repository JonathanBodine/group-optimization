import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ElementaryEstimates

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Claim B.K (Small sides). For each shore of order at most b, assume α bounds the
distance to regularity of its projection and section whenever the respective layer number
is below k. In Theorem 6.10(1) this follows by induction since both are minors of V in 𝒦ₐ.
Above the stated threshold, exactly one shore of each such cut has regular projection and
section. These small shores include ∅ and singletons, no three cover E, and subsets and
binary unions are small whenever their order is at most b. -/
theorem smallSides [Fintype E] (V : BinarySpace E) (k a α b : ℕ) (_hk : 1 ≤ k)
    (_class : InternalBound V a) (count : layers V = k)
    (shoreBound : ∀ X : Set E, conn V X ≤ b →
      (layers (proj V X) < k → dreg (proj V X) ≤ α) ∧
      (layers (sect V X) < k → dreg (sect V X) ≤ α))
    (_hb : 1 ≤ b) (far : max (2 * α + b) (3 * b) < dreg V) :
    Designation V b (Small V) ∧ Small V ∅ ∧
    (∀ X Y, conn V X ≤ b → Small V X → Y ⊆ X → conn V Y ≤ b → Small V Y) ∧
    (∀ X Y, conn V X ≤ b → conn V Y ≤ b → Small V X → Small V Y →
      conn V (X ∪ Y) ≤ b → Small V (X ∪ Y)) := by
  subst k
  simp only [conn_eq, layers_eq, proj_eq, sect_eq, dreg_eq] at shoreBound
  rw [dreg_eq] at far
  have h : Flag.Tangle V b (Flag.Small V) := by
    refine ⟨?_, ?_, fun i ↦ ⟨Flag.regular_singleton i _, Flag.regular_singleton i _⟩⟩
    · intro X hx
      obtain ⟨_, _, _, _, hs, hp⟩ := (elementaryEstimates V V X).2.2.1
      simp only [conn_eq, dreg_eq, proj_eq, sect_eq] at hs hp
      constructor
      · intro l r
        rw [l.1.zero, r.1.zero] at hp
        omega
      intro other
      have left := shoreBound X hx
      have right := shoreBound Xᶜ (by rwa [Binary.cutOrder_compl])
      have full {p q u v : ℕ} (bound : Binary.regularDistance V ≤ Binary.cutOrder V X + u + v)
          (lo : p < Flag.nonregularity V → u ≤ α) (hi : q < Flag.nonregularity V → v ≤ α) :
          Flag.nonregularity V ≤ p ∨ Flag.nonregularity V ≤ q := by
        by_contra! lt
        have := lo lt.1
        have := hi lt.2
        omega
      have concat (S : Set E) := (basicProperties V V V S).2.2.2.2.2.2
      have opposite := concat Xᶜ
      rw [compl_compl] at opposite
      rcases Flag.align (concat X) opposite
        (full hp left.1 right.1) (full hs left.2 right.2) with zero | zero
      · exact ⟨(Flag.vanishing _).mp zero.1, (Flag.vanishing _).mp zero.2⟩
      exact (other ⟨(Flag.vanishing _).mp zero.1, (Flag.vanishing _).mp zero.2⟩).elim
    intro X Y Z hx hy _ hX hY hZ cover
    have := Flag.cover_cost hX.1 hY.1 hZ.1 cover
    omega
  simp only [conn_eq]
  refine ⟨⟨?_, ?_, h.single⟩, h.empty,
    fun _ _ hX pX sub hY ↦ h.subset hX pX sub hY,
    fun _ _ hX hY pX pY hXY ↦ h.union hX hY pX pY hXY⟩
  · simp only [conn_eq]
    exact h.orient
  simp only [conn_eq]
  exact h.avoid

end GroupOptimization.DeltaModularIP.Reduction
end
