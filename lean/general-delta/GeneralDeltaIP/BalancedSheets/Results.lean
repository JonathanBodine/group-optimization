import GeneralDeltaIP.Mirror.Basic

/-! # Two coherent sheets on a balanced mirror

Choose a member of each unordered pair consisting of a reachable
component and its reverse. This choice is constant along walks. A
component chosen in both orientations can only contain fixed points.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Mirror

variable {V : Type} {G : Mirror V} {S X : Finset V}

private def reachable (G : Mirror V) (S : Finset V) (u : V) : Set V :=
  {v | ∃ k, G.Walk S k u v}

private theorem same_reach {u v : V} {n : ℕ} (p : G.Walk S n u v) :
    reachable G S u = reachable G S v := by
  ext w
  constructor
  · rintro ⟨k, q⟩
    exact ⟨_, p.symm.trans q⟩
  rintro ⟨k, q⟩
  exact ⟨_, p.trans q⟩

private def chosen (G : Mirror V) (S : Finset V) (v : V) : Set V :=
  Classical.epsilon (fun C ↦ C ∈ ({reachable G S v, reachable G S (G.rev v)} : Set (Set V)))

private theorem chosen_rev (G : Mirror V) (S : Finset V) (v : V) :
    chosen G S (G.rev v) = chosen G S v := by
  unfold chosen
  rw [G.inv v, Set.pair_comm]

private def Closed (G : Mirror V) (S X : Finset V) : Prop :=
  ∀ v ∈ X, ∀ {n w}, G.Walk S n v w → w ∈ X

private theorem coherent (hs : G.Stable S) (sub : X ⊆ S) (closed : Closed G S X)
    (one : ∀ v ∈ X, G.rev v ≠ v → G.rev v ∉ X) : G.Coherent X := by
  refine ⟨one, ?_⟩
  intro v hv w edge hw
  have mem : w ∈ S := G.inv w ▸ hs _ (sub hw)
  exact one w (closed v hv (.step (sub hv) edge (.here mem))) (G.free (G.symm edge)) hw

private theorem orient (hs : G.Stable S) (hb : ¬ G.Bad S) :
    ∃ X : Finset V, X ⊆ S ∧ G.Coherent X ∧
      (∀ v ∈ S, v ∈ X ∨ G.rev v ∈ X) ∧ Closed G S X := by
  let X := S.filter fun v ↦ chosen G S v = reachable G S v
  have sub : X ⊆ S := filter_subset _ _
  have closed : Closed G S X := by
    intro v hv n w p
    refine mem_filter.mpr ⟨p.right, ?_⟩
    have eq := (mem_filter.mp hv).2
    unfold chosen at eq ⊢
    rwa [← same_reach p, ← same_reach (p.flip hs)]
  refine ⟨X, sub, coherent hs sub closed ?_, ?_, closed⟩
  · intro v hv ne hw
    have eq := (mem_filter.mp hw).2
    rw [chosen_rev, (mem_filter.mp hv).2] at eq
    have reach : G.rev v ∈ reachable G S v := by
      rw [eq]
      exact ⟨0, .here (sub hw)⟩
    obtain ⟨k, p⟩ := reach
    exact hb ⟨k, v, ne, k, le_rfl, p⟩
  intro v hv
  have pick : chosen G S v ∈ ({reachable G S v, reachable G S (G.rev v)} : Set (Set V)) :=
    Classical.epsilon_spec ⟨reachable G S v, Set.mem_insert _ _⟩
  rcases Set.mem_insert_iff.mp pick with left | right
  · exact Or.inl (mem_filter.mpr ⟨hv, left⟩)
  exact Or.inr (mem_filter.mpr ⟨hs v hv, (chosen_rev G S v).trans (Set.mem_singleton_iff.mp right)⟩)

private theorem ball_subset {v : V} (r : ℕ) (closed : Closed G S X) (hv : v ∈ X) :
    G.ball S r v ⊆ X := by
  intro w hw
  obtain ⟨_, _, p⟩ := mem_ball.mp hw
  exact closed v hv p

theorem padded_of_balanced (hs : G.Stable S) (hb : ¬ G.Bad S) (r : ℕ) : G.Padded S r 2 := by
  obtain ⟨X, sub, ok, cover, closed⟩ := orient hs hb
  let Y := S.filter fun v ↦ G.rev v ∈ X
  have subY : Y ⊆ S := filter_subset _ _
  have closedY : Closed G S Y := by
    intro v hv n w p
    exact mem_filter.mpr ⟨p.right, closed _ (mem_filter.mp hv).2 (p.flip hs)⟩
  have okY : G.Coherent Y := by
    apply coherent hs subY closedY
    intro v hv ne hw
    have mem : v ∈ X := by simpa using (mem_filter.mp hw).2
    exact ok.1 v mem ne (mem_filter.mp hv).2
  refine ⟨{X, Y}, ?_, ?_, ?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · intro Z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨sub, ok⟩
    exact ⟨subY, okY⟩
  intro v hv
  rcases cover v hv with h | h
  · exact ⟨X, by simp, ball_subset r closed h⟩
  exact ⟨Y, by simp, ball_subset r closedY (mem_filter.mpr ⟨hv, h⟩)⟩

end Mirror

theorem balancedSheets : BalancedSheets := by
  intro V G S hs hb
  obtain ⟨X, sub, ok, cover, closed⟩ := Mirror.orient hs hb
  exact ⟨X, sub, ok, cover, fun v hv w hw edge ↦ closed v hv (.step (sub hv) edge (.here hw))⟩

end GroupOptimization.GeneralDeltaIP.Gain
