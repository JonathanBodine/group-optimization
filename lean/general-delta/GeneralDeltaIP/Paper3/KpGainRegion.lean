import GeneralDeltaIP.Paper3.KpGainRecursion

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical


/-- Simultaneous vector-gain version of the signed clique alternative.
The selected subspace has bounded rank. After deleting a bounded set of
ordinary contacts, every offered coordinate balances on a common region. -/
theorem chooseRegion : ChooseRegion := by
  intro k t
  obtain ⟨m,z,_,run⟩ := stage k t (k+1)
  obtain ⟨a,init⟩ := start k m
  refine ⟨3*z,?_⟩
  intro s _
  refine ⟨s + 4*z + 2 + a,by omega,?_⟩
  intro d M C _ _ T R good proj offers L small sub supply full no
  choose h valid using supply.live
  obtain ⟨p,D,rich⟩ := init T L h (by omega) full
  obtain ⟨Γ,rank,X,cost,B,inside,closed,balanced,many⟩ := run supply full no
    (Γ := ⊥) (by omega) valid rich
  obtain ⟨Y,size,trim⟩ := dropCenters T X B small inside closed
  have bound := size.trans (Nat.mul_le_mul_left 3 cost)
  have removed : (retained (C := C) Y)ᶜ.ncard ≤ 3*z := by
    rw [retained,compl_compl]
    exact le_trans Set.ncard_image_le bound
  have enough : s + (retained (C := C) Y)ᶜ.ncard ≤ {i | (L i ∩ B).Nonempty}.ncard :=
    by omega
  obtain ⟨a,safe,model⟩ := keepBranches _ L _ B full trim enough
  have larger : retained (C := C) Y ⊆ retained (Y ∩ R) :=
    fun _ hx ⟨v,hv,eq⟩ ↦ hx ⟨v,hv.1,eq⟩
  refine ⟨Γ,Y ∩ R,B ∩ retained Y,a,rank,Set.inter_subset_right,
    (Set.ncard_le_ncard Set.inter_subset_left).trans bound,Set.inter_subset_right.trans larger,
    ?_,?_,fun i ↦ (safe i).trans larger,model⟩
  · intro x hx y hy b S path keep
    exact trim x hx y hy b S path (RegionSelection.restore sub path hx.2 keep)
  intro β
  obtain ⟨p,bal⟩ := balanced β
  exact ⟨p,fun u hu v hv ↦ bal u hu.1 v hv.1⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
