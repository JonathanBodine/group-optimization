import GeneralDeltaChallenges.TerraceMove
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.SceneryCollapse.Results

/-! # Preserving levels and connected rows through a strip move -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Scenery

theorem moveStrip : MoveStrip := by
  intro E V G S H f n i j c P A B small collapse
  obtain ⟨preserve,fix,_⟩ := collapseFix collapse
  have low (e : E) (he : e ∈ A ∩ P) : f (G.a e) < n ∧ f (G.b e) < n := by
    have same : f (G.a e) = f (G.b e) := he.1.2.2
    rcases he.1.1.2 with left | right
    · rw [← same]
      exact ⟨lt_of_le_of_lt left.2 small,lt_of_le_of_lt left.2 small⟩
    rw [same]
    exact ⟨lt_of_le_of_lt right.2 small,lt_of_le_of_lt right.2 small⟩
  refine ⟨fun x ↦ congrFun (preserve f (fun _ he ↦ he.1.2.2)) x,?_,?_,?_⟩
  · intro x hx
    apply fix
    rintro (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact (Nat.not_lt_of_ge hx) (low e he).1
    exact (Nat.not_lt_of_ge hx) (low e he).2
  · rintro e (he | he)
    · exact Or.inl (low e he).1
    exact he.1.1.2.imp (fun ha ↦ lt_of_le_of_lt ha.2 small)
      (fun hb ↦ lt_of_le_of_lt hb.2 small)
  rintro e he same (hit | hit)
  · exact collapse.constant e hit
  exact (hit.1.2 ⟨he,same⟩).elim

theorem Move.slice_image {E V : Type} {G : Scene E V} {H Z : Set E}
    {f : V → ℕ} {n : ℕ} {c : V → V} (move : Move G H f n c Z)
    (U : Set V) (i : ℕ) : slice (c '' U) f i = c '' slice U f i := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,level⟩
    exact ⟨y,⟨hy,(move.level y).symm.trans level⟩,rfl⟩
  rintro ⟨y,⟨hy,level⟩,rfl⟩
  exact ⟨Set.mem_image_of_mem c hy,(move.level y).trans level⟩

theorem moveRows : MoveRows := by
  intro E V G H U f n c Z move route rows
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨a,b⟩ := route.live e he.1
    exact ⟨Set.mem_image_of_mem c a,Set.mem_image_of_mem c b⟩
  · intro e he
    simpa only [Step,Function.comp_apply,move.level] using route.step e he.1
  intro i pos bound
  obtain ⟨live,tied⟩ := rows i pos bound
  rw [move.slice_image U i]
  refine ⟨live.image c,?_⟩
  have localRow := lift G.a G.b H (slice U f i) (slice U f i) Set.Subset.rfl tied
  apply push G.a G.b _ (H \ Z) _ c localRow
  intro e he
  by_cases hz : e ∈ Z
  · exact Or.inr (move.same e he.1 (he.2.1.2.trans he.2.2.2.symm) hz)
  exact Or.inl ⟨he.1,hz⟩

end GroupOptimization.GeneralDeltaIP.Terrace
