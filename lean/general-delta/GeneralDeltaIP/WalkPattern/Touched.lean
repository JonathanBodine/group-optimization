import GeneralDeltaChallenges.WalkPattern
import GeneralDeltaIP.WalkUnit.Results
import GeneralDeltaIP.OddWalks.Basic

/-! # The projected walk has odd length on the touched set -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {z : V}
    {D : Finset (Node V × Node V)} {u v : Node V}

theorem mem_touched {x : V} :
    x ∈ touched D ↔ ∃ a b, (a,b) ∈ D ∧ (a.1 = x ∨ b.1 = x) := by
  simp only [touched, mem_filter, mem_univ, true_and]

private theorem touched_end (path : CanReach D u v) : u = v ∨ v.1 ∈ touched D := by
  cases path with
  | refl => exact .inl rfl
  | tail _ edge => exact .inr (mem_touched.mpr ⟨_, _, edge, .inr rfl⟩)

private theorem projected (ok : ∀ a b, (a,b) ∈ D → arc G A a b)
    (hz : z ∈ touched D) (path : CanReach D (z,false) v) :
    ∃ n, Walk G (touched D) 0 z v.1 v.2 n := by
  induction path with
  | refl => exact ⟨_, .nil hz⟩
  | @tail a b _ edge ih =>
    obtain ⟨_, walk⟩ := ih
    obtain ⟨_, _, adj, dif⟩ := ok a b edge
    have mem : b.1 ∈ touched D := mem_touched.mpr ⟨_, _, edge, .inr rfl⟩
    have par : (a.2 ^^ true) = b.2 := by
      cases ha : a.2 <;> cases hb : b.2 <;> first | rfl | simp [ha,hb] at dif
    exact ⟨_, par ▸ walk.append (.edge 0 walk.finish mem adj)⟩

theorem touchedOdd : TouchedOdd := by
  intro V _ G A z D thin ok
  constructor
  · intro x hx
    obtain ⟨u, v, e, hu | hv⟩ := mem_touched.mp hx
    · exact hu ▸ (ok u v e).1
    · exact hv ▸ (ok u v e).2.1
  have mem : z ∈ touched D := (touched_end thin.1).resolve_left (by simp)
  exact ⟨z, projected ok mem thin.1⟩

theorem dropCount : DropCount := by
  intro V _ D S
  suffices eq : ((dropSet D S).card : ℤ) = misses (pulse D) S by
    exact ⟨by rw [← eq, Int.toNat_natCast], eq⟩
  have count : ((dropSet D S).card : ℤ) =
      ∑ e : Node V × Node V, if e ∈ dropSet D S then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp
  rw [count, Fintype.sum_prod_type, misses]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hit : u.1 ∉ S ∧ v.1 ∉ S <;> simp [dropSet, pulse, hit]

end GroupOptimization.GeneralDeltaIP.Stable
