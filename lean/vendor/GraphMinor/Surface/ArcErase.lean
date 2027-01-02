-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import Mathlib.Topology.MetricSpace.Thickening
public import GraphMinor.Surface.CrossCut

/-!
# Making an arc meet a finite graph in finitely many pieces

Two arcs of a surface can meet in a wild way. Here we replace an arc `a` by a nearby arc with the same
ends that meets a given finite union of arcs `G` in a tame way: the part of the new arc off `G` is
a finite union of connected sets (`FinConn`). This is the tool that replaces general position, and
it needs no straightening of arcs.

The step (`exists_arc_step`) is loop erasure. Let `g` be one arc of `G`, and let `x` and `y` be the
first and the last point of `a` on `g`. Replace the part of `a` from `x` to `y` by the part of `g`
from `x` to `y`. The new arc meets `g` in one connected piece. Doing this for all arcs of `G` gives
`exists_erase`. If the arcs of `G` are first cut into small pieces, then the new arc stays near the
old one, and two arcs with the same ends can be treated at the same time (`exists_tame_pair`).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

local notation "𝕀" => unitInterval

universe u

variable {X : Type u} [TopologicalSpace X]

/-- `B` is a finite union of connected sets. -/
def FinConn (B : Set X) : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ (∀ J ∈ F, IsPreconnected J) ∧ ⋃₀ F = B

theorem finConn_of_isPreconnected {B : Set X} (h : IsPreconnected B) : FinConn B :=
  ⟨{B}, finite_singleton _, by simpa using h, by simp⟩

theorem FinConn.union {B C : Set X} (hB : FinConn B) (hC : FinConn C) : FinConn (B ∪ C) := by
  obtain ⟨F, h1, h2, rfl⟩ := hB
  obtain ⟨F', h1', h2', rfl⟩ := hC
  refine ⟨F ∪ F', h1.union h1', ?_, sUnion_union F F'⟩
  rintro J (hJ | hJ)
  · exact h2 J hJ
  · exact h2' J hJ

/-- A convex combination of two points of the unit interval. -/
noncomputable def lerpI (s t r : 𝕀) : 𝕀 :=
  ⟨(1 - r.1) * s.1 + r.1 * t.1, by
    have h1 := s.2
    have h2 := t.2
    have h3 := r.2
    constructor
    · have := mul_nonneg (sub_nonneg.mpr h3.2) h1.1
      have := mul_nonneg h3.1 h2.1
      linarith
    · have := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr h3.2)
      have := mul_le_mul_of_nonneg_left h2.2 h3.1
      linarith⟩

theorem continuous_lerpI (s t : 𝕀) : Continuous (lerpI s t) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem lerpI_zero (s t : 𝕀) : lerpI s t 0 = s := Subtype.ext (by simp [lerpI])

theorem lerpI_one (s t : 𝕀) : lerpI s t 1 = t := Subtype.ext (by simp [lerpI])

theorem lerpI_injective {s t : 𝕀} (h : s ≠ t) : Function.Injective (lerpI s t) := by
  intro r r' he
  have h1 : (1 - r.1) * s.1 + r.1 * t.1 = (1 - r'.1) * s.1 + r'.1 * t.1 := congrArg Subtype.val he
  have h2 : (r.1 - r'.1) * (t.1 - s.1) = 0 := by linarith
  have h3 : t.1 - s.1 ≠ 0 := fun h0 => h (Subtype.ext (by linarith))
  have h4 : r.1 - r'.1 = 0 := (mul_eq_zero.mp h2).resolve_right h3
  exact Subtype.ext (by linarith)

theorem range_lerpI {s t : 𝕀} (h : s ≤ t) : range (lerpI s t) = Icc s t := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    have h1 : s.1 ≤ t.1 := h
    constructor
    · show s.1 ≤ (1 - r.1) * s.1 + r.1 * t.1
      nlinarith [r.2.1]
    · show (1 - r.1) * s.1 + r.1 * t.1 ≤ t.1
      nlinarith [r.2.2]
  · rintro ⟨h1, h2⟩
    have h1' : s.1 ≤ x.1 := h1
    have h2' : x.1 ≤ t.1 := h2
    by_cases hst : s = t
    · refine ⟨0, ?_⟩
      rw [lerpI_zero]
      exact le_antisymm h1 (hst ▸ h2)
    · have hlt : 0 < t.1 - s.1 := by
        have : s.1 ≠ t.1 := fun h0 => hst (Subtype.ext h0)
        have h3 : s.1 ≤ t.1 := h
        exact sub_pos.mpr (lt_of_le_of_ne h3 this)
      refine ⟨⟨(x.1 - s.1) / (t.1 - s.1), div_nonneg (by linarith) hlt.le, ?_⟩, ?_⟩
      · rw [div_le_one hlt]
        linarith
      · apply Subtype.ext
        show (1 - (x.1 - s.1) / (t.1 - s.1)) * s.1 + (x.1 - s.1) / (t.1 - s.1) * t.1 = x.1
        field_simp
        ring

/-- The part of an arc between two parameters. -/
noncomputable def subArc (a : 𝕀 → X) (s t : 𝕀) : 𝕀 → X := a ∘ lerpI s t

omit [TopologicalSpace X] in
theorem subArc_zero (a : 𝕀 → X) (s t : 𝕀) : subArc a s t 0 = a s := by
  simp [subArc, lerpI_zero]

omit [TopologicalSpace X] in
theorem subArc_one (a : 𝕀 → X) (s t : 𝕀) : subArc a s t 1 = a t := by
  simp [subArc, lerpI_one]

theorem IsArcMap.sub {a : 𝕀 → X} (ha : IsArcMap a) {s t : 𝕀} (h : s ≠ t) :
    IsArcMap (subArc a s t) :=
  ⟨ha.1.comp (continuous_lerpI s t), ha.2.comp (lerpI_injective h)⟩

omit [TopologicalSpace X] in
theorem range_subArc (a : 𝕀 → X) {s t : 𝕀} (h : s ≤ t) :
    range (subArc a s t) = a '' Icc s t := by
  rw [subArc, range_comp, range_lerpI h]

/-- A connected part of an arc stays connected when cut by an interval. -/
theorem IsArcMap.isPreconnected_inter [T2Space X] {a : 𝕀 → X} (ha : IsArcMap a) {J : Set X}
    (hJ : IsPreconnected J) (hsub : J ⊆ range a) {I : Set 𝕀} (hI : I.OrdConnected) :
    IsPreconnected (J ∩ a '' I) := by
  have hemb : IsInducing a := (ha.1.isClosedEmbedding ha.2).isInducing
  have h1 : a '' (a ⁻¹' J) = J := image_preimage_eq_of_subset hsub
  have h2 : IsPreconnected (a ⁻¹' J) := by
    rw [← hemb.isPreconnected_image, h1]
    exact hJ
  have h3 : (a ⁻¹' J ∩ I).OrdConnected := h2.ordConnected.inter hI
  have h4 := h3.isPreconnected.image a ha.1.continuousOn
  have h5 : a '' (a ⁻¹' J ∩ I) = J ∩ a '' I := by
    rw [image_inter ha.2, image_preimage_eq_of_subset hsub]
  rwa [h5] at h4

theorem FinConn.inter_arc [T2Space X] {a : 𝕀 → X} (ha : IsArcMap a) {B : Set X} (hB : FinConn B)
    (hsub : B ⊆ range a) {I : Set 𝕀} (hI : I.OrdConnected) : FinConn (B ∩ a '' I) := by
  obtain ⟨F, h1, h2, rfl⟩ := hB
  refine ⟨(· ∩ a '' I) '' F, h1.image _, ?_, ?_⟩
  · rintro _ ⟨J, hJ, rfl⟩
    exact ha.isPreconnected_inter (h2 J hJ) ((subset_sUnion_of_mem hJ).trans hsub) hI
  · ext x
    simp only [sUnion_image, mem_iUnion, mem_inter_iff, mem_sUnion, exists_prop]
    constructor
    · rintro ⟨J, hJ, hx, hx'⟩
      exact ⟨⟨J, hJ, hx⟩, hx'⟩
    · rintro ⟨⟨J, hJ, hx⟩, hx'⟩
      exact ⟨J, hJ, hx, hx'⟩

end GraphMinor.Surface
