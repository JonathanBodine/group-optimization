-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.OpenDisc
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Small discs on the outside of a closed disc

Let `D` be a closed disc in a surface and let `L` be a short line of its boundary. In this file we
find a closed disc `T` outside `D` that meets `D` exactly in `L` (`exists_cap`). So the boundary of
`D` is flat near `L`, and `D ∪ T` is a closed disc that has the middle of `L` in its inside. This
is the tool for collars of cuffs in `Collar.lean`.

The reason is the Schoenflies theorem. A thin strip of `D` along `L` is a closed disc in a plane chart,
so a homeomorphism of the plane turns it into a rectangle, with `L` on the top side. The rectangle
straight above `L` is the wanted disc, when it is thin enough.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric Filter

universe u

/-- A compact convex subset of the plane with interior is a closed disc, and its boundary as a disc is
its frontier. -/
theorem isClosedDisc_of_convex {K : Set ℂ} (hc : Convex ℝ K) (hne : (interior K).Nonempty)
    (hb : Bornology.IsBounded K) (hcl : IsClosed K) :
    IsClosedDisc K ∧ discBd K = frontier K := by
  obtain ⟨Ψ, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hcl.closure_eq] at h2
  have hK : K = Ψ.symm '' closedBall 0 1 := by
    rw [← h2, image_image]
    simp
  have hF : frontier K = Ψ.symm '' sphere 0 1 := by
    rw [← h3, image_image]
    simp
  obtain ⟨h4, h5⟩ := isClosedDisc_closedBall.1.image (f := Ψ.symm) (f' := Ψ)
    Ψ.symm.continuous.continuousOn Ψ.continuous.continuousOn fun z _ => Ψ.apply_symm_apply z
  rw [isClosedDisc_closedBall.2] at h5
  rw [hK, hF] at *
  exact ⟨h4, h5⟩

/-- A rectangle in the plane. -/
theorem isClosedDisc_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsClosedDisc (Icc a b ×ℂ Icc c d) ∧ discBd (Icc a b ×ℂ Icc c d) = frontier (Icc a b ×ℂ Icc c d) := by
  have hconv : Convex ℝ (Icc a b ×ℂ Icc c d) :=
    ((convex_Icc a b).is_linear_preimage (f := Complex.reLm) Complex.reLm.isLinear).inter
      ((convex_Icc c d).is_linear_preimage (f := Complex.imLm) Complex.imLm.isLinear)
  refine isClosedDisc_of_convex hconv ?_ (isCompact_Icc.reProdIm isCompact_Icc).isBounded
    (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  have hopen : IsOpen (Ioo a b ×ℂ Ioo c d) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  refine ⟨⟨(a + b) / 2, (c + d) / 2⟩, mem_interior.mpr ⟨Ioo a b ×ℂ Ioo c d, ?_, hopen, ?_⟩⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.mp hz
    exact Complex.mem_reProdIm.mpr ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  · exact Complex.mem_reProdIm.mpr ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- The Schoenflies theorem between two `O`-arcs of the plane. -/
theorem exists_plane_homeomorph {F₀ F : Set ℂ} (hF₀ : Nonempty (Circle ≃ₜ F₀))
    (hF : Nonempty (Circle ≃ₜ F)) {f f' : ℂ → ℂ} (m : BdMatch F₀ F f f') :
    ∃ Ψ : ℂ ≃ₜ ℂ, EqOn Ψ f F₀ ∧ Ψ '' closedInner F₀ = closedInner F := by
  obtain ⟨φ⟩ := id hF₀
  obtain ⟨o⟩ := oArc_sphere
  obtain ⟨h₁, k₁, m₁, -⟩ := exists_bdMatch (o.symm.trans φ)
  obtain ⟨G₁, hG₁⟩ := exists_homeomorph_of_bdMatch hF₀ m₁
  have hm₂ := m₁.trans m
  obtain ⟨G₂, hG₂⟩ := exists_homeomorph_of_bdMatch hF hm₂
  have hG₁im : G₁ '' sphere 0 1 = F₀ := by
    rw [image_congr hG₁]
    exact m₁.image_eq
  have hG₂im : G₂ '' sphere 0 1 = F := by
    rw [image_congr hG₂]
    exact hm₂.image_eq
  refine ⟨G₁.symm.trans G₂, fun z hz => ?_, ?_⟩
  · have h1 := m₁.2.1 hz
    have h2 : G₁ (k₁ z) = z := by
      rw [hG₁ h1]
      exact m₁.2.2.2.1 hz
    show G₂ (G₁.symm z) = f z
    rw [← h2, G₁.symm_apply_apply, hG₂ h1]
    have h3 : h₁ (k₁ z) = z := m₁.2.2.2.1 hz
    show f (h₁ (k₁ z)) = f (G₁ (k₁ z))
    rw [h3, h2]
  · rw [← image_closedBall_of_homeomorph G₁ hF₀ hG₁im, ← image_closedBall_of_homeomorph G₂ hF hG₂im,
      image_image]
    exact image_congr fun z _ => by simp


end GraphMinor.Surface
