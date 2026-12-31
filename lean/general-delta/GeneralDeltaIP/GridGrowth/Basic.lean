import GeneralDeltaChallenges.GridLayers
import GeneralDeltaIP.GridPoints.Results
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridGoodFlat.Results

/-! # Contracting one label outside a flat preserves all its points -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth

theorem restrict_hull (hp : Flat U P) (sub : P ⊆ S) (hs : Flat U S) (off : i ∉ S) :
    hull (center U {i}) P ∩ S = P := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (sub_hull _ _) sub)
  intro j hj
  exact (show hull U P = P from hp).subset ((hs.mem_project off sub hj.2).mp hj.1)

theorem all_old (hp : Flat U P) (sub : P ⊆ Q) (off : i ∉ P)
    (small : pts (center U {i}) Q ≤ pts U P) :
    Points (center U {i}) Q = hull (center U {i}) '' Points U P := by
  have inside {R : Set E} (h : R ∈ Points U P) : R ⊆ P :=
    h.2.2.trans (show hull U P = P from hp).subset
  have inj : Set.InjOn (hull (center U {i})) (Points U P) := by
    intro R hr S hs same
    rw [← restrict_hull hr.1 (inside hr) hp off,same,restrict_hull hs.1 (inside hs) hp off]
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨R,hr,rfl⟩
    refine ⟨flat_hull _ _,?_,hull_mono _ ((inside hr).trans sub)⟩
    rw [rank_hull,hp.rank_project off (inside hr),hr.2.1]
  rw [inj.ncard_image]
  exact small

end Growth

end GroupOptimization.GeneralDeltaIP.Grid
