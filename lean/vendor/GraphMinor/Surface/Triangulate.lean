-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Fan
public import Mathlib.Topology.Separation.Connected

/-!
# Triangulating a closed surface

A dissection can be refined to one in which each face has three vertices and no two edges have the same ends (`exists_triang`), without changing the number `|V| - |E| + |F|`. We cut each edge in two, and then put a cone on each face by `exists_cone`. These refinements are the triangulations named in the proof of Graph Minors XIX, (6.5) (page 341).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

local notation "𝕀" => unitInterval

variable {X : Type} [TopologicalSpace X]

variable [T2Space X]

theorem isOArc_infinite {F : Set X} (hF : IsOArc F) : F.Infinite := by
  obtain ⟨φ⟩ := hF
  have h1 : F = range (fun z => (φ z : X)) := by
    ext x
    exact ⟨fun hx => ⟨φ.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ z).2⟩
  have h2 : IsPreconnected F := by
    rw [h1]
    exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)
  refine IsPreconnected.infinite_of_nontrivial h2 ⟨φ 1, (φ 1).2, φ (Circle.exp Real.pi), (φ _).2, fun h3 => ?_⟩
  have h4 : (1 : Circle) = Circle.exp Real.pi := φ.injective (Subtype.ext h3)
  have h5 : ((1 : Circle) : ℂ) = (Circle.exp Real.pi : ℂ) := congrArg _ h4
  rw [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h5
  norm_num at h5

end GraphMinor.Surface
