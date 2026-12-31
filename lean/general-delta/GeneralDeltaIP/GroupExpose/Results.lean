import GeneralDeltaChallenges.RelationCut
import GeneralDeltaIP.GroupLiteral.Basic
import GeneralDeltaIP.GroupFresh.Extension

/-! # Exposing a nonzero residual on a one-dimensional extension

Minimize the exterior support among pinned lifts with nonzero residual.
Every word supported inside that exterior respects the same pins there.
If its residual vanishes, subtracting it preserves the original residual
and strictly reduces the support.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Wing
open scoped Classical

private theorem smaller {J : Type} {x z : Bits J} (nz : z ≠ 0)
    (sub : support z ⊆ support x) : support (x-z) ⊂ support x := by
  constructor
  · intro j h
    by_contra n
    have hx : x j = 0 := not_ne_iff.mp n
    have hz : z j = 0 := not_ne_iff.mp fun ne ↦ n (sub ne)
    exact h (sub_eq_zero.mpr (hx.trans hz.symm))
  intro le
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  have hit : x j ≠ 0 := sub hj
  exact le hit (sub_eq_zero.mpr ((nz_one hit).trans (nz_one hj).symm))

theorem exposeResidual : ExposeResidual := by
  intro E M _ _ T L sec _ D sub d F read start
  let ext := (live L)ᶜ
  let candidates := {x | x ∈ pinned T D ∧ residual d F x ≠ 0}
  obtain ⟨y,⟨hy,ny⟩,least⟩ := Set.exists_min_image candidates
    (fun x ↦ (support (ext.indicator x)).ncard) (Set.toFinite _) start
  obtain ⟨mem,pins⟩ := mem_center_iff.mp hy
  refine ⟨y,hy,exterior_step sec mem ?_,nz_one ny⟩
  refine ⟨mem_keep_iff.mpr ⟨y,mem,rfl⟩,?_,?_⟩
  · intro hz
    exact ny (reads_iff.mp read _ ((in_section sec mem).mpr hz))
  intro z hz nz inside
  obtain ⟨u,hu,rfl⟩ := mem_keep_iff.mp hz
  have pin : u ∈ pinned T D := by
    refine mem_center_iff.mpr ⟨hu,?_⟩
    rintro _ ⟨e,he,rfl⟩
    have off : Sum.inl e ∈ ext := by
      rintro ⟨x,hx,hit⟩
      exact hit (sub he x hx)
    by_contra hit
    have h : Sum.inl e ∈ support (ext.indicator u) := by
      rw [mem_support,Set.indicator_of_mem off]
      exact hit
    exact inside h ((Set.indicator_of_mem off _).trans (pins _ ⟨e,he,rfl⟩))
  by_cases zero : residual d F u = 0
  · have cand : y-u ∈ candidates := by
      refine ⟨(pinned T D).sub_mem hy pin,?_⟩
      rwa [map_sub,zero,sub_zero]
    have le := least _ cand
    have eq : ext.indicator (y-u) = ext.indicator y - ext.indicator u := by
      funext i
      by_cases h : i ∈ ext <;> simp [h]
    rw [eq] at le
    exact ((Set.ncard_lt_ncard (smaller nz inside)).not_ge le).elim
  by_contra strict
  exact (Set.ncard_lt_ncard (show support (ext.indicator u) ⊂ support (ext.indicator y)
    from ⟨inside,strict⟩)).not_ge (least u ⟨pin,zero⟩)

end GroupOptimization.GeneralDeltaIP.Relations
