import GeneralDeltaIP.CliqueRepairSample.Basic
import GeneralDeltaIP.CliqueStart.Graph

/-! # Repair on the sampled terminals and pullback of the repaired relation -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Module Binary Replication
open scoped Classical

namespace Sampling

variable {E M : Type} [Fintype E] [Fintype M] {b : ℕ}

theorem copies_rank (p : M → M) :
    finrank (ZMod 2) (copies (⊤ : Space M) p) ≤ (Set.range p).ncard := by
  let r : M → Set.range p := fun i ↦ ⟨p i,i,rfl⟩
  have sub : copies (⊤ : Space M) p ≤ LinearMap.range (read (ZMod 2) r) := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x ∘ Subtype.val,rfl⟩
  have bound := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le _)
  rwa [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound

theorem representatives {L H : Relations.Rel E M}
    (full : L.map (marks E M) = ⊤) (big : b+4 ≤ Fintype.card M)
    (sub : H ≤ L) (cost : finrank (ZMod 2) L ≤ finrank (ZMod 2) H + b)
    (const : Sum.elim (0 : Bits E) (1 : Bits M) ∈ H) (gen : PairGen (dual H)) :
    ∃ p : M → M, H.map (marks E M) = copies ⊤ p ∧ 4 ≤ (Set.range p).ncard := by
  have light : Generated (dual (H.map (marks E M))) := by
    rw [only_marks]
    exact gen _
  obtain ⟨p,eq⟩ := freeVertices _ (show 1 ∈ H.map (marks E M) from ⟨_,const,rfl⟩) light
  have loss := distance_map_le H L (marks E M)
  rw [distance_of_le (Submodule.map_mono sub),distance_of_le sub,full,eq,
    finrank_top,finrank_pi] at loss
  have rank := copies_rank p
  exact ⟨p,eq,by omega⟩

/-- Pull back the repaired space and retain the entire kernel of sampling. -/
theorem pull (B : Relations.Rel E M) (a : Set M) (K : Relations.Rel E a)
    (sub : K ≤ B.map (trim E a))
    (cost : finrank (ZMod 2) (B.map (trim E a)) ≤ finrank (ZMod 2) K + b)
    (const : Sum.elim (0 : Bits E) (1 : Bits M) ∈ B)
    (kept : Sum.elim (0 : Bits E) (1 : Bits a) ∈ K) :
    ∃ H ≤ B, finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ H ∧ H.map (trim E a) = K := by
  let t := trim E a
  let H := B ⊓ K.comap t
  have eq : H.map t = K := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    intro y hy
    obtain ⟨x,hx,rfl⟩ := sub hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have ker : H ⊓ LinearMap.ker t = B ⊓ LinearMap.ker t := by
    apply le_antisymm (inf_le_inf inf_le_left le_rfl)
    intro x hx
    refine ⟨⟨hx.1,Submodule.mem_comap.mpr ?_⟩,hx.2⟩
    rw [LinearMap.mem_ker.mp hx.2]
    exact K.zero_mem
  refine ⟨H,inf_le_left,?_,⟨const,Submodule.mem_comap.mpr ?_⟩,eq⟩
  · have rank := finrank_map_add_finrank_inf_ker H t
    rw [eq,ker] at rank
    rw [← rank,← finrank_map_add_finrank_inf_ker B t,add_right_comm _ _ b]
    exact Nat.add_le_add_right cost _
  change trim E a _ ∈ K
  rwa [trim_constant]

end Sampling

theorem repairSample : RepairSample := by
  rintro D b repair E M _ _ U B q ⟨L,cap,rfl⟩ pot big
  obtain ⟨a,full,rank,det⟩ := Sampling.basis B
  rw [rank,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at big
  have : Nonempty a := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨q',pot'⟩ := Sampling.potentials pot a
  rw [← Sampling.trimmed_marks] at full
  obtain ⟨K,sub,cost,const,gen⟩ := repair L _ q' cap pot' full
  obtain ⟨p,marksEq,many⟩ := Sampling.representatives full big sub cost const gen
  obtain ⟨H,le,bound,keep,eq⟩ := Sampling.pull B a K sub cost pot.constant const
  have determines : ∀ x ∈ H, sample E a x = 0 → marks E M x = 0 :=
    fun x hx ↦ det x (le hx)
  refine ⟨H,le,bound,keep,a,p,⟨?_,determines,many⟩,Sampling.pairs determines ?_⟩
  · rwa [← Sampling.trimmed_marks,eq]
  rw [eq]
  exact (readPair K const gen).1

end GroupOptimization.GeneralDeltaIP.Clique
