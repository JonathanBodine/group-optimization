import GeneralDeltaChallenges.PolynomialDeck
import GeneralDeltaIP.Flips.Results
import GeneralDeltaIP.CubeDegree.Results

/-! # Polynomial labels on closed subsets of a feasible flip -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical
open private gain_le from GeneralDeltaIP.Flips.Results

variable {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H]
  {d t : ℕ} {G : Graph V} {A Y : Finset V} {w : V → ℤ} {l : Finset V → H}

/-- Each output bit is either the input bit or its complement. -/
theorem flip_degree (degree : PolyHit.Degree d l) (Y : Finset V) :
    PolyHit.Degree d (fun U ↦ l (flip Y U)) := by
  apply PolyHit.substitution (u := flip Y) degree
  intro i
  refine ⟨{i}, by simp, ?_⟩
  intro U W same
  simp only [flip, mem_union, mem_sdiff, same i (mem_singleton_self i)]

/-- Equal labels imply a valid comparison with the optimum. Applying the
transversal bound to the flipped label controls every profitable closed
subset of the current feasible flip. -/
theorem flipRules (hit : PolyHit.HitAt H d t) (degree : PolyHit.Degree d l)
    (best : wins G A w l Y) : (market G A w Y).Rules (t+1) (budget w) := by
  refine ⟨?_, fun h k ↦ closed.union h k, fun h k ↦ closed.inter h k,
    fun h ↦ closed_of_flip h.1 h.2, fun _ ↦ gain_le .., ?_⟩
  · simp [market, closed]
  intro D real
  let L := univ.filter fun U ↦ U ⊆ D ∧ closed G A Y U
  let F := fun U ↦ ((market G A w Y).gain U : ℚ)
  have mem (U) : U ∈ L ↔ U ⊆ D ∧ closed G A Y U := by simp [L]
  have law : PolyHit.Reward L F := by
    refine ⟨(mem _).mpr (by simp [closed]), ?_, ?_, by simp [F, Market.gain], ?_⟩
    · intro U W hu hw
      obtain ⟨u, cu⟩ := (mem U).mp hu
      obtain ⟨v, cv⟩ := (mem W).mp hw
      exact (mem _).mpr ⟨union_subset u v, cu.union cv⟩
    · intro U W hu hw
      obtain ⟨u, cu⟩ := (mem U).mp hu
      exact (mem _).mpr ⟨inter_subset_left.trans u, cu.inter ((mem W).mp hw).2⟩
    · intro U W _ _
      simp only [F, Market.gain, ← Int.cast_add]
      rw [add_comm (∑ i ∈ U ∩ W, (market G A w Y).g i), sum_union_inter]
  have nonpos : ∀ U ∈ L, l (flip Y U) = l (flip Y ∅) → F U ≤ 0 := by
    intro U hu same
    obtain ⟨sub, cl⟩ := (mem _).mp hu
    have eq : l (flip Y U) = l Y := by simpa [flip] using same
    have bound := best.2.2 _ (flip_subset best.1 cl.1)
      (cl.independent sub best.2.1 real.2) eq
    exact Int.cast_nonpos.mpr ((flip_gain Y U w).symm.trans_le (sub_nonpos.mpr bound))
  obtain ⟨P, size, pins⟩ := hit law (flip_degree degree Y) nonpos
  exact ⟨P, size.trans (Nat.le_succ _), fun U sub cl disj ↦
    Int.cast_nonpos.mp (pins U ((mem U).mpr ⟨sub, cl⟩) disj)⟩

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
