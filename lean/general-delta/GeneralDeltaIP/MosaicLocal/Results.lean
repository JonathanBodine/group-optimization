import GeneralDeltaChallenges.MosaicEdges
import GeneralDeltaIP.CellGraph.Results
import GeneralDeltaIP.CellLocal.Results
import GeneralDeltaIP.GroupActive.Basic

/-! # Incidence from the codimensions of the cell projections

Use the private test and public columns of `Pair.localEdges` on the
projected domains. The sum of the public outputs and the list of private
tests are assembled by `Pair.CellGraph.combine`.
-/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Binary Function Module Relations Block Pair.CellGraph
open Relations.Prune (pad pad_mem pad_out)
open scoped Classical

private theorem restore {E : Type} (D : Set E) (x : Bits E) :
    pad D (restrictCoords (ZMod 2) D x) = D.indicator x := by
  funext i
  by_cases hi : i ∈ D
  · rw [Set.indicator_of_mem hi]
    exact pad_mem _ ⟨i,hi⟩
  rw [Set.indicator_of_notMem hi,pad_out _ hi]

theorem localGraph : LocalGraph := by
  rintro E C _ _ _ p ⟨V,_,A,f,rfl,cells⟩ bound
  let q := fun c ↦ restrictCoords (ZMod 2) (fiber p c)
  have inside (c) (y) (hy : y ∈ project A (fiber p c)) :
      pad (fiber p c) y ∈ A ∧ support (pad (fiber p c) y) ⊆ fiber p c := by
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [restore]
    exact ⟨cells.1 {c} _ hx,Set.support_indicator_subset⟩
  choose W size cover using cells.2.2
  have num (c) : Fintype.card (fiber p c) ≤ 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (bound c).1
  have codim (c) : Fintype.card (fiber p c) ≤ finrank (ZMod 2) (project A (fiber p c)) + 1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (bound c).2.trans (Nat.add_le_add_right
      (Submodule.finrank_mono (project_mono inf_le_left _)) _)
  choose r g ker read edge using fun c ↦
    Pair.localEdges (project A (fiber p c)) (f.comp (pad (fiber p c))) (W c)
      (num c) (codim c) (size c)
      (fun y hy ↦ cells.2.1 _ (inside c y hy).1)
      (fun y hy ↦ cover c _ (inside c y hy).1 (inside c y hy).2)
  let u := fun c ↦ (r c).comp (q c)
  let v := fun c ↦ (g c).comp (q c)
  refine ⟨V ⊕ C,inferInstance,combine u v,fun i ↦ ?_,?_⟩
  · apply (combine_card u v (p i) (Pi.single i 1) ?_).trans
    · let _ : DecidableEq ↥(fiber p (p i)) := fun a b ↦ Classical.propDecidable (a = b)
      let j : fiber p (p i) := ⟨i,rfl⟩
      have hit : q (p i) (Pi.single i 1) = Pi.single j 1 := by
        funext t
        simp [q,Pi.single_apply,Subtype.ext_iff,j]
      simp only [u,v,LinearMap.comp_apply,hit]
      exact edge _ j
    intro c ne
    have off : q c (Pi.single i 1) = 0 := by
      funext j
      have diff : j.val ≠ i := fun eq ↦ ne ((show p j.val = c from j.property).symm.trans
        (congrArg p eq))
      simp [q,diff]
    simp [u,v,off]
  ext x
  have privateTests : (∀ c, u c x = 0) ↔ x ∈ A := by
    simp only [u,LinearMap.comp_apply,← LinearMap.mem_ker,← ker]
    constructor
    · intro h
      rw [← splitCells p x]
      apply A.sum_mem
      intro c _
      rw [← restore]
      exact (inside c _ (h c)).1
    exact fun hx c ↦ mem_project.mpr ⟨x,hx,rfl⟩
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,combine_zero,privateTests]
  apply and_congr_right
  intro hx
  have out (c) : v c x = f ((p ⁻¹' {c}).indicator x) := by
    change g c (q c x) = _
    rw [read c _ (mem_project.mpr ⟨x,hx,rfl⟩),LinearMap.comp_apply]
    exact congrArg f (restore _ _)
  simp_rw [out]
  rw [← map_sum,splitCells]

end GroupOptimization.GeneralDeltaIP.Mosaic
