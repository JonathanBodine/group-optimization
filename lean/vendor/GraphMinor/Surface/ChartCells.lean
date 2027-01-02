-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.SurfaceGraph

/-!
# Cutting a chart disc along a graph

Let `G` be a graph in a surface that stays connected when a point is removed, and let `B` be a closed disc whose
boundary lies in `G`. Starting from `B` we add the edges of `G` inside `B` along arcs with two different ends on what we
have so far (`exists_ear`). Each such arc cuts one closed disc in two (`IsCells.split`). So `B` is cut into closed discs
whose interiors miss `G` (`exists_cells`).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology

universe u

local notation "𝕀" => unitInterval

variable {X : Type u} [TopologicalSpace X]

theorem IsLineWithEnds.diff_eq [T2Space X] {L : Set X} {u v : X} {a : 𝕀 → X} (ha : IsArcMap a) (hr : range a = L)
    (h0 : a 0 = u) (h1 : a 1 = v) : L \ {u, v} = extI a '' Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨t, rfl⟩ := hr.symm.subset hx
    have ht0 : (t : ℝ) ≠ 0 := fun he => hne (.inl (by rw [← h0]; exact congrArg a (Subtype.ext he)))
    have ht1 : (t : ℝ) ≠ 1 := fun he => hne (.inr (by rw [← h1]; exact congrArg a (Subtype.ext he)))
    exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, extI_coe a t⟩
  · rintro ⟨t, ht, rfl⟩
    have hm : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [extI_of_mem a hm]
    refine ⟨hr ▸ ⟨_, rfl⟩, ?_⟩
    rintro (he | he)
    · have := congrArg Subtype.val (ha.2 (he.trans h0.symm))
      exact ht.1.ne' this
    · have := congrArg Subtype.val (ha.2 (he.trans h1.symm))
      exact ht.2.ne this

theorem IsLineWithEnds.isPreconnected_diff [T2Space X] {L : Set X} {u v : X} (h : IsLineWithEnds L u v) :
    IsPreconnected (L \ {u, v}) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := h.exists_arc
  rw [IsLineWithEnds.diff_eq ha hr h0 h1]
  exact isPreconnected_Ioo.image _ (continuous_extI ha.1).continuousOn

theorem IsLineWithEnds.subset_closure_diff [T2Space X] {L : Set X} {u v : X} (h : IsLineWithEnds L u v) :
    L ⊆ closure (L \ {u, v}) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := h.exists_arc
  rw [IsLineWithEnds.diff_eq ha hr h0 h1]
  refine subset_trans ?_ (image_closure_subset_closure_image (continuous_extI ha.1))
  rw [closure_Ioo (zero_ne_one' ℝ), ← hr]
  rintro _ ⟨t, rfl⟩
  exact ⟨t, t.2, extI_coe a t⟩




end GraphMinor.Surface
