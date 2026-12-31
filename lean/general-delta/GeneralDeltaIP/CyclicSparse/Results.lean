import GeneralDeltaChallenges.CyclicRead
import GeneralDeltaIP.InterpolationWitness.Results

/-! # Retaining sparse obstructions under cyclic restriction -/

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Relations PairRepair Interpolation Function
open scoped Classical

/-- Extend correction vectors by zero outside the read columns.
The errors on the tested set come from errors of the smaller table. -/
theorem pullCost : PullCost := by
  rintro I J L _ _ _ f D g p k inj sub read ⟨V,rank,fit⟩
  let extend : Bits L →ₗ[ZMod 2] Bits I := LinearMap.pi (fun i ↦
    if h : i ∈ Set.range p then LinearMap.proj h.choose else 0)
  have back (x : Bits L) (a : L) : extend x (p a) = x a := by
    have ha := Set.mem_range_self (f := p) a
    simp only [extend,LinearMap.pi_apply,dite_eq_left ha,LinearMap.proj_apply]
    exact congrArg x (inj ha.choose_spec)
  refine ⟨V.map extend,(Submodule.finrank_map_le _ _).trans rank,?_⟩
  intro j hj
  obtain ⟨x,hx,small⟩ := fit j hj
  refine ⟨_,Submodule.mem_map_of_mem (f := extend) hx,?_⟩
  have bound : support (f j - extend x) ∩ D ⊆ p '' support (g j - x) := by
    rintro i ⟨hit,hi⟩
    obtain ⟨a,rfl⟩ := sub hi
    refine ⟨a,?_,rfl⟩
    simpa only [mem_support,Pi.sub_apply,back,read j a hi] using hit
  exact (Set.ncard_le_ncard bound).trans (le_trans Set.ncard_image_le small)

/-- A witness for failure of sparse approximation only needs its columns
and their cyclic predecessors to preserve all tested differences. -/
theorem sparseWitness_of_order (cr : CyclicReading) (adj : KeepAdjacent) : SparseWitness := by
  intro J _ n f k fail
  obtain ⟨R,sub,_,D,few,bad⟩ := smallWitness (derivative n ∘ f) Set.univ k fail
  let prev := (Equiv.ofBijective (after n) (cr n).1).symm
  have next (i) : after n (prev i) = i :=
    (Equiv.ofBijective (after n) (cr n).1).apply_symm_apply i
  refine ⟨D ∪ prev '' D,?_,?_⟩
  · rw [two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add few (le_trans Set.ncard_image_le few))
  intro m p keep cheap
  apply bad
  refine (pullCost (derivative n ∘ f) D (derivative m ∘ select f p) p k
    p.injective (Set.subset_union_left.trans keep) ?_ cheap).restrict sub
  intro j i hi
  obtain ⟨a,ha⟩ := keep (Or.inr (Set.mem_image_of_mem prev hi))
  have step : after n (p a) = p i := ha ▸ next (p i)
  have step' := adj p a i step
  have small := (cr m).2.2 (select f p j) a
  have big := (cr n).2.2 (f j) (p a)
  rw [step'] at small
  rw [step] at big
  exact small.trans big.symm

end GroupOptimization.GeneralDeltaIP.CyclicTest
