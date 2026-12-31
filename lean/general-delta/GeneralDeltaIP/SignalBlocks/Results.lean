import GeneralDeltaIP.SignalBlocks.Maps

/-! # Pair generation for the preimage of block sums

The section lifts light generators. The difference between a single
coordinate and its lifted block sum is a light kernel word. Summing
these differences recovers every remaining correction.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Function
open scoped Classical

namespace BlockSums

variable {M J : Type} {U : Space M} {V : Space J}

theorem mapped (f : Bits M →ₗ[ZMod 2] Bits J) (weight : ∀ x, wt (f x) ≤ wt x)
    (gen : Generated U) (into : U ≤ V.comap f) {z : Bits M} (hz : z ∈ U) :
    f z ∈ Submodule.span (ZMod 2) (light V) := by
  have sub : U ≤ (Submodule.span (ZMod 2) (light V)).comap f :=
    gen.trans (Submodule.span_le.mpr fun x hx ↦
      Submodule.subset_span ⟨into hx.1,(weight x).trans hx.2⟩)
  exact sub hz

theorem preimage [Fintype M] (f : Bits M →ₗ[ZMod 2] Bits J)
    (g : Bits J →ₗ[ZMod 2] Bits M) (right : ∀ z, f (g z) = z)
    (down : ∀ x, wt (f x) ≤ wt x) (up : ∀ z, wt (g z) ≤ wt z)
    (gen : Generated V) : Generated (V.comap f) := by
  let W := Submodule.span (ZMod 2) (light (V.comap f))
  have correct (x : Bits M) (small : wt x ≤ 1) : x - g (f x) ∈ W := by
    refine Submodule.subset_span ⟨?_,?_⟩
    · change f (x - g (f x)) ∈ V
      rw [map_sub,right,sub_self]
      exact V.zero_mem
    have bound := (up (f x)).trans ((down x).trans small)
    exact (Set.ncard_le_ncard (support_sub x (g (f x)))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add small bound))
  intro z hz
  have lifted : g (f z) ∈ W :=
    mapped g up gen (show V ≤ (V.comap f).comap g from fun x hx ↦
      show f (g x) ∈ V from (right x).symm ▸ hx) hz
  have correction : z - g (f z) ∈ W := by
    have dec : z = ∑ a, Pi.single a (z a) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [dec,map_sum,map_sum,← sum_sub_distrib]
    refine Submodule.sum_mem W fun a _ ↦ correct _ ?_
    have sub : support (Pi.single a (z a) : Bits M) ⊆ {a} := by
      intro i hi
      exact by_contra fun ne ↦ hi (Pi.single_eq_of_ne ne _)
    exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)
  exact sub_add_cancel z (g (f z)) ▸ W.add_mem correction lifted

end BlockSums

theorem blockSums : BlockSums := by
  intro M J _ _ P blocks
  obtain ⟨g,right,up⟩ := blocks.section_map
  refine ⟨fun z ↦ ⟨_,right z⟩,fun U ↦ ⟨?_,BlockSums.preimage _ g right blocks.weight up⟩⟩
  intro gen z hz
  have mem : g z ∈ U.comap (sums P) := show sums P (g z) ∈ U from (right z).symm ▸ hz
  have h := BlockSums.mapped (sums P) blocks.weight gen (V := U) le_rfl mem
  rwa [right] at h

end GroupOptimization.GeneralDeltaIP.Relations
