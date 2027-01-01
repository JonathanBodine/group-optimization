import GeneralDeltaIP.Paper3.SubwallOut
import GeneralDeltaIP.GridOpp.Results

/-!
# Linear order for exact rational subwall extraction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

open Wall Subdivision

theorem trim [Fintype E] [Fintype V] (hm : 0 < m)
    (minor : HasMinor (graph a b) (Grid.gradient (18*m)))
    (bad : modTwo L ≠ graph a b ∨ 1 < rho L) :
    ∃ S : Set E, HasMinor (project (graph a b) S) (Grid.gradient m) ∧
      cost (project L S) (project (graph a b) S) < cost L (graph a b) := by
  by_cases sub : modTwo L ≤ graph a b
  · obtain ⟨S,T,free,s,t⟩ := pair (m := m) (minor.trans (gradient_minor (by omega)))
    rcases free.decrease sub bad with less|less
    · exact ⟨S,s,less⟩
    exact ⟨T,t,less⟩
  obtain ⟨z,hz,no⟩ := Set.not_subset.mp sub
  have thin := Diamond.balance (m := m) (n := 8*m+1) (by omega)
  obtain ⟨S,agree,grid⟩ := Prune.thinMinor _ _ _ (minor.trans (gradient_minor (by omega))) thin z
  exact ⟨S,grid,decreases (.inr (smaller hz no agree))⟩

def size (t k : ℕ) := 18^k * (4*t)

theorem large {t : ℕ} (ht : 2 ≤ t) (k : ℕ) : 2*t + 4 ≤ size t k := by
  have pow : 0 < 18^k := by positivity
  exact (show 2*t + 4 ≤ 4*t by omega).trans (Nat.le_mul_of_pos_left _ pow)

theorem shift (t k : ℕ) : size t (k+1) = 18*size t k := by
  unfold size
  rw [pow_succ]
  ring

theorem linear [Fintype E] [Fintype V] {k t : ℕ} (ht : 2 ≤ t)
    (cost_le : cost L (graph a b) ≤ k)
    (minor : HasMinor (graph a b) (Grid.gradient (size t k))) : Extracts a b L t := by
  induction k generalizing E with
  | zero =>
    have := rho_pos L
    unfold cost at cost_le
    omega
  | succ k ih =>
    by_cases bad : modTwo L ≠ graph a b ∨ 1 < rho L
    · rw [shift] at minor
      have := large ht k
      obtain ⟨S,sub,less⟩ := trim (by omega) minor bad
      rw [Diamond.graph_project] at less sub
      apply lift (S := S)
      exact ih (by change cost (project L S) (LinearMap.range (Clique.cuts _ _)) ≤ k; omega) sub
    push Not at bad
    obtain ⟨M⟩ := mapping (minor.trans (gradient_minor (large ht _)))
    exact ⟨M,finish bad.2 bad.1 M⟩

theorem from_minor [Fintype E] [Fintype V] {t d B : ℕ} (ht : 2 ≤ t)
    (minor : HasMinor (graph a b) (Grid.gradient (size t (2*d+2*B)))) :
    FromGraph a b d B t := by
  intro I _ L f cap inj near
  exact linear ht (read_cost cap inj near) minor

theorem linearOrder : LinearOrder := by
  intro d B
  refine ⟨18^(2*d+2*B)*4+3,by omega,?_⟩
  intro r t ht fit
  have room : size t (2*d+2*B) + 3 ≤ r := by
    rw [Nat.add_mul,Nat.mul_assoc] at fit
    unfold size
    omega
  refine ⟨?_,?_,?_⟩
  · intro D
    exact from_minor ht ((subdivision_minor _ _ D).trans (plain_grid room))
  · intro D
    exact from_minor ht ((subdivision_minor _ _ D).trans
      (by rw [← Diamond.grid_eq_graph]; exact gradient_minor (by omega)))
  apply from_minor ht
  rw [← Diamond.grid_eq_graph]
  exact gradient_minor (by omega)

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
