import GeneralDeltaChallenges.Paper3GridWall
import GeneralDeltaIP.Paper3.RetainResults
import GeneralDeltaIP.WallGeometry.Results
import GeneralDeltaIP.GridMain.Results
import GeneralDeltaIP.Width.Minor
import GeneralDeltaIP.FlagDual.Results

/-!
# From bounded smaller shores to exact one-polarity wall projections
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


theorem binaryGridGrowth : BinaryGridGrowth := by
  intro g mono n large
  obtain ⟨w,bound⟩ := Grid.binaryGrid n (by omega)
  refine ⟨3 * g w + 2,?_⟩
  intro E _ U card shore
  by_contra missing
  obtain ⟨S,low,balanced⟩ := (branchProperties.1 U).2.2.2.2.2.2 (by omega)
  have := (shore S).trans (mono (low.trans (bound U missing)))
  omega

namespace Retain

open Grid Mosaic Prune

private theorem plain : ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → HasMinor U (Grid.gradient n) → GraphicProjection U (Grid.gradient m) := by
  intro k m
  obtain ⟨r,draw⟩ := regularGrids m
  obtain ⟨n,prune⟩ := Retain.grid k r
  refine ⟨n,?_⟩
  intro E _ U length minor
  obtain ⟨S,reg,small⟩ := prune U length minor
  exact inside U _ S ((draw _ reg).1 small)

private theorem apexProjection : ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → HasMinor U (cone n) →
    ∃ S : Set E, HasMinor (project U S) (cone m) ∧ Clique.Graphical (project U S) := by
  intro k m
  obtain ⟨r,draw⟩ := regularGrids (m+2)
  obtain ⟨n,prune⟩ := Retain.apex k r
  refine ⟨n,?_⟩
  intro E _ U length minor
  obtain ⟨S,reg,small⟩ := prune U length minor
  obtain ⟨T,deep,graph⟩ := inside U _ S ((draw _ reg).2 small)
  exact ⟨T,deep.trans (cone_minor (by omega)),graph.resolve_right (forceCone _ _ (by omega) deep)⟩


open BoxGrid Interior

private theorem conePatterns : ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → HasMinor U (Prune.cone n) → Patterns U m := by
  intro k m
  obtain ⟨n,keep⟩ := apexProjection k (m+4)
  refine ⟨n,?_⟩
  intro E _ U count minor
  obtain ⟨S,cone,graph⟩ := keep U count minor
  obtain ⟨P,f,inj,off,read⟩ := (readMinor _ _).mp cone
  exact Patterns.inside (graphicPatterns _ m graph ((readMinor _ _).mpr
    ⟨P,_,inj.comp Sum.inl_injective,fun i ↦ off _,Mosaic.ordinary read⟩))

private theorem eitherPatterns : ∀ k p m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → ¬ HasMinor (dual U) (Clique.gradient p) →
      HasMinor U (Grid.gradient n) → Patterns U m ∨ Patterns (dual U) m := by
  intro k p m
  obtain ⟨q,force⟩ := conePatterns k m
  obtain ⟨d,draw⟩ := chordPatterns p m q
  obtain ⟨n,retain⟩ := plain k (max (m+4) (d+5))
  refine ⟨n,?_⟩
  intro E _ U count no minor
  obtain ⟨S,grid,graph|co⟩ := retain U count minor
  · exact .inl (Patterns.inside (graphicPatterns _ m graph
      (grid.trans (gradient_minor (le_max_left _ _)))))
  have chord := opposite _ d co (grid.trans (gradient_minor (le_max_right _ _)))
  exact (draw U (chordsInside U S d chord) no).imp_right (force _ (by rwa [dual_eq]))


end Retain

theorem wallThreshold : WallThreshold := by
  intro k p r _
  obtain ⟨n,draw⟩ := Retain.eitherPatterns k p (2*r)
  exact ⟨n,fun U len no grid ↦ (draw U len no grid).imp Wall.fromPatterns Wall.fromPatterns⟩

private theorem subsequence {E : ℕ → Type} (U : ∀ n, Space (E n))
    (growth : ∀ r N : ℕ, ∃ m ≥ N, ∃ t ≥ r, Wall.WallOn (U m) t) : GrowingWalls U := by
  choose g ge good using growth
  let f : ℕ → ℕ := Nat.rec (g 0 0) (fun i prev ↦ g (i+1) (prev+1))
  refine ⟨f,strictMono_nat_of_lt_succ (fun i ↦ ge (i+1) (f i + 1)),?_⟩
  rintro (_|i)
  · exact good 0 0
  exact good (i+1) (f i + 1)

theorem commonPolarity : CommonPolarity := by
  intro E _ U k p flags no grids
  by_cases h : ∀ r N : ℕ, ∃ m ≥ N, ∃ t ≥ r, Wall.WallOn (U m) t
  · exact Or.inl (subsequence U h)
  push Not at h
  obtain ⟨r,N,small⟩ := h
  right
  apply subsequence
  intro t M
  let s := max 2 (max r t)
  obtain ⟨n,draw⟩ := wallThreshold k p s (by omega)
  obtain ⟨m,late,hit⟩ := grids n (max M N)
  exact ⟨m,by omega,s,by omega,(draw _ (flags m) (no m) hit).resolve_left
    (small m (by omega) s (by omega))⟩

theorem binaryWall : BinaryWall := ⟨binaryGridGrowth,wallThreshold,commonPolarity⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
