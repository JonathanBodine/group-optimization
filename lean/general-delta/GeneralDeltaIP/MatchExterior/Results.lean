import GeneralDeltaIP.MatchExterior.Paths
import GeneralDeltaIP.BalancePorts.Results

/-! # Exterior port matching from two symmetric requests

Request enough terminals on both sides to absorb the entire defect
budget on either side. The regular paths then give disjoint physical
sets connecting a matched pair of ports each.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset MatchExterior
open scoped Classical

theorem matchExterior : MatchExterior := by
  intro p n
  obtain ⟨q, balanced⟩ := balancePorts p (n + 2*p)
  refine ⟨q, ?_⟩
  intro V I _ f pack w W τ sep D showD ext switches
  obtain ⟨dis, sheet⟩ := pools sep
  obtain ⟨S, sub, left, right, m, P, cost, reg, apart⟩ :=
    balanced f D showD pack _ _ dis sheet (switches false) (switches true)
  obtain ⟨M, mem, ends⟩ := labels reg apart sub
  refine ⟨m, M, ?_, fun i ↦ used (P i), ?_, ?_, ?_⟩
  · intro d
    exact MatchExterior.count sep M mem cost d (by cases d; exact left; exact right)
  · exact fun _ _ ne ↦ Finset.disjoint_coe.mpr (apart ne)
  · intro i
    obtain ⟨ne, start, finish⟩ := ends i
    rw [start, finish]
    exact path_connect showD (reg i).1 ne
  intro i v hv hw
  obtain ⟨ne, start, finish⟩ := ends i
  rcases ends_only sep ext (reg i).1 ne hv hw with h | h
  · exact ⟨false, h.trans (congrArg Prod.fst start.symm)⟩
  refine ⟨true, ?_⟩
  rw [← finish] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Flow
