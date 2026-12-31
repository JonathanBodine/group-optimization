import GeneralDeltaChallenges.CliqueBasis
import GeneralDeltaIP.Flags.Bounds
import GeneralDeltaIP.Replication.Read

/-! # Bounding the support sizes in a spanning clique

Single out a center in the support of a nonzero column. The clique
supplies unit and pair columns for all remaining support coordinates,
so the two-star bound applies to their number.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Function Cap Saturation
open scoped Classical

namespace Spanning

variable {M ι : Type} [Fintype M] [DecidableEq M] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : Matrix M ι (ZMod 2)}

theorem star (showing : Shows U A) (full : Complete A) (x : ι)
    (T : Finset M) (eq : (T : Set M) = support (A.col x)) {c : M} (hc : c ∈ T) :
    ∃ a r q, StarChart (m := (T.erase c).card) U a x r q := by
  let R := T.erase c
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥R = R.card by simp)).symm
  let leaf (i) := (f i).val
  have ne (i) : c ≠ leaf i := (mem_erase.mp (f i).property).1.symm
  obtain ⟨a,ha⟩ := full.units c
  choose r hr using fun i ↦ full.units (leaf i)
  choose q hq using fun i ↦ full.pairs c (leaf i) (ne i)
  refine ⟨a,r,q,?_,?_,1,?_⟩
  · intro u v
    let w := fun j ↦ if h : j ∈ R then v (f.symm ⟨j,h⟩) else u
    refine ⟨fun j ↦ w ⬝ᵥ A.col j,(showing _).mpr ⟨w,fun _ ↦ rfl⟩,?_,?_⟩
    · simp [ha,w,R]
    intro i
    change w ⬝ᵥ A.col (r i) = v i
    rw [hr,dotProduct_single,mul_one]
    have h : leaf i ∈ R := (f i).property
    exact (dite_eq_left h).trans (congrArg v (f.symm_apply_apply i))
  · intro z hz i
    obtain ⟨w,hw⟩ := (showing z).mp hz
    rw [hw,hw,hw,hq,ha,hr,dotProduct_add]
  intro z hz
  obtain ⟨w,hw⟩ := (showing z).mp hz
  have sum : w ⬝ᵥ A.col x = ∑ j ∈ T, w j := by
    have ht : T = univ.filter (fun j ↦ A.col x j ≠ 0) := by
      ext j
      rw [← mem_coe,eq,mem_support,mem_filter]
      simp
    rw [ht,sum_filter,dotProduct]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : A.col x j = 0
    · rw [ite_eq_right (not_not.mpr hj),hj,mul_zero]
    have one : A.col x j = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hj
    rw [ite_eq_left hj,one,mul_one]
  have tail : (∑ i, z (r i)) = ∑ j ∈ R, w j := by
    simp only [hw,hr,dotProduct_single,mul_one]
    exact (f.sum_comp (fun j ↦ w j.val)).trans (sum_attach R w)
  rw [tail,hw,hw,sum,ha,dotProduct_single,mul_one,one_mul,← insert_erase hc,
    sum_insert (notMem_erase _ _)]
end Spanning

theorem spanning_of_greedy (two : TwoStar) (greedy : Greedy) : Spanning := by
  intro D hd
  obtain ⟨h,_,bound⟩ := two D hd
  refine ⟨(2*D-2)*(h+1),?_⟩
  intro M ι _ _ _ L A cap showing full
  have flags := cappedFlags D L (rho_le_iff.mp cap)
  apply greedy _ _ _ _ showing full (flags.1.trans flags.2)
  intro x
  let T := (support (A.col x)).toFinset
  have eq : (T : Set M) = support (A.col x) := Set.coe_toFinset _
  rw [← eq,Set.ncard_coe_finset]
  rcases T.eq_empty_or_nonempty with empty|⟨c,hc⟩
  · simp [empty]
  have minor : HasMinor (modTwo L) (modTwo L) :=
    ⟨ι,modTwo L,.refl,Equiv.refl _,Replication.copies_id _⟩
  obtain ⟨a,r,q,star⟩ := Spanning.star showing full x T eq hc
  have := bound L cap _ minor a x r q star
  rw [← card_erase_add_one hc]
  omega

end GroupOptimization.GeneralDeltaIP.Clique
