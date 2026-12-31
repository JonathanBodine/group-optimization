import GeneralDeltaIP.GridGrowth.Pair
import GeneralDeltaIP.GridBasis.Results

/-! # An excluded grid forces a point gain in each spanning layer -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem layerGrowth : LayerGrowth := by
  intro E _ n U P Q excluded layer big
  obtain ⟨J,sub,_,same,add⟩ := rank_extend U ∅ (Q \ P)
  rw [Set.empty_union,Set.empty_union,layer.span] at same
  rw [Set.empty_union,rank_empty,zero_add] at add
  by_contra! small
  apply excluded.1
  refine gridBasis n U J add (big.trans (same.symm.trans add).le) ?_
  intro i hi j hj ne
  let V := center U {i}
  have old := Growth.all_old layer.low layer.sub (sub hi).2 (small i (sub hi))
  have hit := singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne)
  rw [old] at hit
  obtain ⟨R,point,eq⟩ := hit
  obtain ⟨e,he,live,_⟩ := point_generator point
  have inside : R ⊆ P := point.2.2.trans (show hull U P = P from layer.low).subset
  have ht : e ∉ hull V ∅ := fun h ↦ live
    ((layer.low.mem_project (sub hi).2 (Set.empty_subset P) (inside he)).mp h)
  have image : hull V {e} = hull V {j} :=
    point_eq_hull (singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne))
      (eq ▸ sub_hull V R he) ht
  exact ⟨e,Growth.lift_sum layer.low (sub hi).2 (sub hj).2 (inside he)
    (Growth.same_column image.symm)⟩

end GroupOptimization.GeneralDeltaIP.Grid
