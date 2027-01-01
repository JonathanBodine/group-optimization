import GeneralDeltaIP.Paper3.SubwallBuild
import GeneralDeltaIP.Paper3.SubwallOrientation

/-!
# The two alternatives reach a certified orientation for every tie policy
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall.Search

open Binary Relations Function Saturation Cap Replication WallGraph Subdivision Wall
open Module (finrank)
open scoped Classical

variable {E V I : Type} {a b : E → V} {L : Submodule ℚ (E → ℚ)} {m n r t d B k : ℕ}


variable [Fintype E]

theorem monotonicity {W : Space E} (S : Set E) :
    cost (project L S) (project W S) ≤ cost L W := by
  have := gain L S
  have := codim_le (modTwo L) W S
  have := codimSum_triangle (modTwo (project L S)) (project (modTwo L) S) (project W S)
  unfold cost
  omega

def childCost (L : Submodule ℚ (E → ℚ)) (C : Crop a b m) :=
  cost (project L C.labels) (project (WallGraph.graph a b) C.labels)

theorem fork_budget (P : Pair a b m) (short : modTwo L ≤ WallGraph.graph a b)
    (bound : cost L (WallGraph.graph a b) ≤ k+1+2) :
    childCost L P.left ≤ k+2 ∨ childCost L P.right ≤ k+2 := by
  by_cases bad : modTwo L ≠ WallGraph.graph a b ∨ 1 < rho L
  · have ind : Independent (WallGraph.graph a b) P.left.labels P.right.labels :=
      ⟨P.disjoint,P.free⟩
    rcases ind.decrease short bad with less|less
    · exact .inl (show childCost L P.left ≤ k+2 from by unfold childCost; omega)
    exact .inr (show childCost L P.right ≤ k+2 from by unfold childCost; omega)
  push Not at bad
  left
  refine (monotonicity _).trans ?_
  unfold cost
  rw [bad.1,codimSum_of_le (le_refl _),Nat.sub_self]
  omega

theorem leaf [Fintype V] (bound : cost L (WallGraph.graph a b) ≤ 2)
    (M : Mapping a b Set.univ (lo t) (hi t)) : (attempt L M).isSome = true := by
  have low := rho_pos L
  have near := distance_le_codimSum (modTwo L) (WallGraph.graph a b)
  unfold cost at bound
  have eq := (distance_eq_zero_iff (modTwo L) (WallGraph.graph a b)).mp (by omega)
  have h := orientationTest (paths ℚ (lo t) (hi t) M.d) (copies L M.steps)
    (finish (by omega) eq M)
  unfold attempt
  dsimp only
  split
  · rfl
  rename_i miss
  exact (miss h).elim

theorem reach [Fintype V] (ops : Choices) (ht : 2 ≤ t)
    (G : Square a b (stage t k)) (bound : cost L (WallGraph.graph a b) ≤ k+2) :
    (run ops t ht k L G).answer.isSome = true := by
  induction k generalizing E with
  | zero =>
    rw [run]
    exact leaf bound _
  | succ k ih =>
    have cont (C : Crop a b (stage t k)) (small : childCost L C ≤ k+2) :
        (run ops t ht k (project L C.labels) C.grid).answer.isSome = true := by
      unfold childCost at small
      rw [Diamond.graph_project] at small
      exact ih C.grid small
    have fork (P : Pair a b (stage t k)) (short : modTwo L ≤ WallGraph.graph a b) :
        (run ops t ht k (project L P.left.labels) P.left.grid).answer.isSome = true ∨
        (run ops t ht k (project L P.right.labels) P.right.grid).answer.isSome = true :=
      (fork_budget P short bound).imp (cont _) (cont _)
    have kill (z : Bits E) (yes : z ∈ modTwo L ∧ z ∉ WallGraph.graph a b)
        (C : Crop a b (stage t k)) (match' : ∃ y ∈ WallGraph.graph a b, Set.EqOn y z C.labels) :
        (run ops t ht k (project L C.labels) C.grid).answer.isSome = true := by
      have lower := decreases (L := L) (.inr (smaller yes.1 yes.2 match'))
      exact cont C (by unfold childCost; omega)
    rw [run]
    split
    · rename_i short
      simp only [Option.isSome_or,Option.isSome_map,Bool.or_eq_true]
      exact fork _ short
    rename_i outside
    simp only [Option.isSome_map]
    let z := ops.outside _ _ outside
    have pos : 0 < stage t k := by unfold stage; positivity
    let H : Square a b (18 * stage t k) := (show stage t (k+1) = _ from shift t k) ▸ G
    exact kill z.val z.property _ (ops.balance pos H z.val).property

end Subwall.Search

end GroupOptimization.GeneralDeltaIP.Paper.S3
