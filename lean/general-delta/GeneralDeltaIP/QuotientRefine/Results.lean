import GeneralDeltaChallenges.QuotientPieces
import GeneralDeltaIP.FocusPieces.Results

/-! # Refining the blocks to connected components without changing the sections -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Focus
open scoped Classical

theorem refinement : Refine := by
  intro E C _ U t
  obtain ⟨p,ind,comp⟩ := Clique.splitComponents (dual (pieces U t))
  have old := independent_dual (pieces_independent U t)
  have ref : Clique.Refines p t := by
    intro i j same
    let S := p ⁻¹' {p j}
    let T := t ⁻¹' {t j}
    have closed : Clique.ClosedOn (dual (pieces U t)) (S ∩ T) := by
      intro x hx
      have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
        funext e
        by_cases he : e ∈ S <;> simp [Set.indicator,he]
      rw [eq]
      exact ind _ _ (old _ x hx)
    have eq := (comp j).2.2 _ Set.inter_subset_left ⟨j,rfl,rfl⟩ closed
    exact (eq.symm.subset (show i ∈ S from same)).2
  have eq : pieces U p = pieces U t := by
    apply le_antisymm
    · intro x hx A
      have pre : t ⁻¹' A = p ⁻¹' (p '' (t ⁻¹' A)) := by
        refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
        rintro i ⟨j,hj,same⟩
        change t i ∈ A
        rw [← ref j i same]
        exact hj
      rw [pre]
      exact hx _
    have both := independent_dual ind
    rw [dual_dual] at both
    exact fun x hx A ↦ pieces_le U t (both A x hx)
  refine ⟨p,ref,eq,?_⟩
  rw [Clean,eq]
  exact comp

end GroupOptimization.GeneralDeltaIP.QuotientDevice
