import GeneralDeltaChallenges.WalkLoss
import GeneralDeltaIP.WalkDual.Results

/-! # Expressing the weight deficit by the flow on uncovered arcs -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset WalkLP
open scoped Classical

variable {V : Type}

/-- The total signed capacity is the sum of the endpoint signs over all traffic. -/
private theorem weighted_capacity [Fintype V] (c : V → ℤ) (f : V → Node V → Node V → ℤ) :
    ∑ x, c x * Capacity f x =
      ∑ z, ∑ u, ∑ v, (c u.1 + c v.1) * f z u v := by
  simp only [Capacity, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [incident_sum (fun u : Node V ↦ c u.1) (f z), Fintype.sum_prod_type]
  simp only [mul_sum]

private noncomputable def signAt (A S : Finset V) (x : V) : ℤ :=
  (if x ∈ A then 1 else 0) - 2 * (if x ∈ S then 1 else 0)

private theorem signed_sum [Fintype V] (A S : Finset V) (w : V → ℤ) (q : ℤ) :
    ∑ x, signAt A S x * (q * w x) = q * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) := by
  simp only [signAt, sub_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
  ring

private theorem arc_loss (G : Graph V) (A S : Finset V) (ind : Independent G S)
    (Z : Solution V) (z : V) (u v : Node V) :
    (signAt A S u.1 + signAt A S v.1) * traffic G A Z z u v =
      2 * (if u.1 ∉ S ∧ v.1 ∉ S then traffic G A Z z u v else 0) := by
  by_cases edge : arc G A u v
  · obtain ⟨hu, hv, adj, _⟩ := edge
    by_cases su : u.1 ∈ S
    · have sv : v.1 ∉ S := fun h ↦ ind su h adj
      norm_num [signAt, hu, hv, su, sv]
    by_cases sv : v.1 ∈ S <;> norm_num [signAt, hu, hv, su, sv]
  simp [traffic, edge]

theorem missedArcs : MissedArcs := by
  intro V _ G A w Z cert S ind
  have cap := (routed G A w Z cert).2.1
  rw [← signed_sum]
  simp_rw [← cap]
  rw [weighted_capacity]
  simp only [misses, mul_sum]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun u _ ↦
    sum_congr rfl fun v _ ↦ arc_loss G A S ind Z z u v

end GroupOptimization.GeneralDeltaIP.Stable
