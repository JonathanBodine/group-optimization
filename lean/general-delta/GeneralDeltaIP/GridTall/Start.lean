import GeneralDeltaChallenges.GridPrune
import GeneralDeltaIP.GridHeight.Pin

/-! # Initial contraction for a cocircuit

Representatives of the nonloop evaluations in a cocircuit span it.
Extending a basis from there to the ambient flat identifies the pins
in the complementary hyperplane that make the cocircuit spanning.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F C D : Set E}

theorem Cocut.rank_le (h : Cocut U F C) (flat : Flat U F) (rep : Simplifies U D) :
    rk U C ≤ (D ∩ C).ncard := by
  have sub : C ⊆ hull U (D ∩ C) := by
    intro i hi
    have live : ¬ ∀ x ∈ U, x i = 0 := by
      intro zero
      have inside := (mem_hull U (F \ C) i).mpr (fun x hx ↦ zero x hx.1)
      exact (h.flat.contains_hull Set.Subset.rfl inside).2 hi
    obtain ⟨e,he,same⟩ := (rep.cover i).resolve_left live
    have eq := hull_singleton_eq same
    have mem := flat.contains_hull (Set.singleton_subset_iff.mpr (h.sub hi))
      (eq.symm.subset (sub_hull U {e} rfl))
    have ec : e ∈ C := by
      by_contra miss
      have inside := h.flat.contains_hull (Set.singleton_subset_iff.mpr ⟨mem,miss⟩)
        (eq.subset (sub_hull U {i} rfl))
      exact inside.2 hi
    exact hull_mono U (Set.singleton_subset_iff.mpr (show e ∈ D ∩ C from ⟨he,ec⟩))
      (eq.subset (sub_hull U {i} rfl))
  exact (Linking.mono U sub).trans ((rank_hull U _).trans_le (Capacity.card U _))

theorem coStart : CoStart := by
  intro E _ U F C D k flat rep light _
  have cut := light.1
  refine ⟨cut.rank_le flat rep,?_⟩
  obtain ⟨J,sub,_,span,dim⟩ := rank_extend U C (F \ C)
  rw [Set.union_sdiff_cancel cut.sub] at span
  have ind := Capacity.subadd U C J
  have card := Capacity.card U J
  have high := Height.pinned_rank U (sub.trans Set.sdiff_subset)
  have low := Height.pinned_rank U sub
  have rank := cut.rank
  refine ⟨J,sub,⟨Height.pinned_flat cut.flat sub, Height.pinned_flat flat
    (sub.trans Set.sdiff_subset), Set.sdiff_subset, by omega, ?_⟩, by omega⟩
  have diff : F \ (F \ C) = C := by
    ext i
    have := @cut.sub i
    simp only [Set.mem_sdiff]
    tauto
  rw [diff]
  have := Outside.pin_rank U J C
  omega

end GroupOptimization.GeneralDeltaIP.Grid
