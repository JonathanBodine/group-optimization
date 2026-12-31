import GeneralDeltaChallenges.CliquePoles
import GeneralDeltaIP.CliqueFoldFocus.Connections
import GeneralDeltaIP.CliqueSeamRelation.Words
import GeneralDeltaIP.CliqueSpokes.Results

/-! # Localizing traces to components and the interior -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

/-- Only the interior public coordinates and the hub coordinates contribute
to readings of interior words. -/
theorem Visible.transfer (vis : Visible X t f g R Y)
    (inside : ∀ i ∈ I, sees X t f R i ⊆ D) {x : Bits E} {p q : Bits M} {u : Bits (Fin k)}
    (hy : Set.EqOn p q Y) (hd : Set.EqOn p q (D ∩ R))
    (tr : Traced (center X (t ⁻¹' I)ᶜ) f g x p u) :
    Traced (center X (t ⁻¹' I)ᶜ) f g x q u := by
  intro z hz
  rw [tr _ hz]
  apply congrArg (· + g z ⬝ᵥ u)
  refine Pasting.dot_eq (I := support (f z)) Set.Subset.rfl ?_
  intro v hv
  rcases vis.live z hz.1 hv with vr | vy
  · obtain ⟨e,he,hit⟩ := vis.pieces.1.boundary_witness hz.1 (show f z v ≠ 0 from hv)
    exact hd ⟨inside _ ((Pair.mem_onSet.mp hz).2 he) ⟨hit,vr⟩,vr⟩
  exact hy vy

namespace ExternalRead

omit [Fintype E] [Fintype M] in
theorem localize (ind : Independent X t) {z : Bits E}
    (elem : Pair.Elementary (center X (t ⁻¹' I)) z) :
    ∃ i ∉ I, Pair.Elementary (privateSpace X t i) z := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have out : t e ∉ I := fun h ↦ he (congrFun (LinearMap.mem_ker.mp elem.1.2) ⟨e,h⟩)
  have whole : Pair.Elementary X z := by
    rw [← compl_compl (t ⁻¹' I)] at elem
    exact Pair.elementary_of_onSet (S := (t ⁻¹' I)ᶜ) elem
  let D := t ⁻¹' {t e}
  have nz : D.indicator z ≠ 0 :=
    fun eq ↦ he ((Set.indicator_of_mem (show e ∈ D from rfl) z).symm.trans (congrFun eq e))
  have sub : support (D.indicator z) ⊆ support z := by
    intro a ha
    have ad : a ∈ D := Set.support_indicator_subset ha
    exact fun zero ↦ ha ((Set.indicator_of_mem ad z).trans zero)
  have le := whole.2.2 _ (ind {t e} z whole.1) nz sub
  exact ⟨_,out,Pair.mem_onSet.mpr ⟨whole.1,le.trans Set.support_indicator_subset⟩,
    whole.2.1,fun y hy ↦ whole.2.2 y hy.1⟩

theorem of_elementary {x : Bits E} {p : Bits M} {u : Bits (Fin k)}
    (test : ∀ y, Pair.Elementary X y → y ⬝ᵥ x = f y ⬝ᵥ p + g y ⬝ᵥ u) :
    Traced X f g x p u := by
  let h : Bits E →ₗ[ZMod 2] ZMod 2 := dotProductBilin (ZMod 2) (ZMod 2) x -
    ((dotProductBilin (ZMod 2) (ZMod 2) p).comp f + (dotProductBilin (ZMod 2) (ZMod 2) u).comp g)
  have iff (z : Bits E) : z ∈ LinearMap.ker h ↔ z ⬝ᵥ x = f z ⬝ᵥ p + g z ⬝ᵥ u := by
    change x ⬝ᵥ z - (p ⬝ᵥ f z + u ⬝ᵥ g z) = 0 ↔ _
    rw [sub_eq_zero,dotProduct_comm x,dotProduct_comm p,dotProduct_comm u]
  have le := (span_elementary X).trans (Submodule.span_le.mpr fun z hz ↦ (iff z).mpr (test z hz))
  exact fun z hz ↦ (iff z).mp (le hz)

end ExternalRead

end GroupOptimization.GeneralDeltaIP.Clique
