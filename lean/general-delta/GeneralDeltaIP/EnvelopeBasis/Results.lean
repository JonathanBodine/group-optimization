import GeneralDeltaChallenges.Envelope
import GeneralDeltaIP.EnvelopeError.Results

/-! # A padded basis consisting entirely of guessed discrepancies -/

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Function Module BinaryCode

private theorem guess_zero {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    guess A 0 := by
  refine ⟨fun _ ↦ 0,by simp [nz],?_⟩
  funext j
  simp [majority]

theorem learnedBasis : LearnedBasis := by
  classical
  intro r n b A W bound
  let D := {v | v ∈ miss A W ∧ guess A v}
  let x : D → Fin n → ZMod 2 := Subtype.val
  obtain ⟨K,g,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) x
  let _ : Finite K := Finite.of_injective g inj
  let _ := Fintype.ofFinite K
  have eq : Set.range x = D := Subtype.range_coe
  have sub : Submodule.span (ZMod 2) D ≤ miss A W :=
    Submodule.span_le.mpr fun _ hv ↦ hv.1
  obtain ⟨p⟩ : Nonempty (K ↪ Fin b) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← finrank_span_eq_card ind,span,eq]
    refine (Submodule.finrank_mono sub).trans ?_
    rw [(errorSpace A W).2.2.1]
    exact (Nat.le_add_left _ _).trans bound
  let y := extend p (x ∘ g) (0 : Fin b → Fin n → ZMod 2)
  have good (i) : y i ∈ D := by
    by_cases hit : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hit
      rw [show y (p j) = x (g j) from p.injective.extend_apply _ _ _]
      exact (g j).property
    rw [show y i = 0 from extend_apply' _ _ _ hit]
    exact ⟨Submodule.zero_mem _,guess_zero A⟩
  refine ⟨Matrix.of y,fun i ↦ (good i).2,?_⟩
  change Submodule.span (ZMod 2) (Set.range y) = Submodule.span (ZMod 2) D
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_subset_iff.mpr good)
  rw [← eq,← span]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨p i,p.injective.extend_apply _ _ _⟩

end GroupOptimization.GeneralDeltaIP.Envelope
